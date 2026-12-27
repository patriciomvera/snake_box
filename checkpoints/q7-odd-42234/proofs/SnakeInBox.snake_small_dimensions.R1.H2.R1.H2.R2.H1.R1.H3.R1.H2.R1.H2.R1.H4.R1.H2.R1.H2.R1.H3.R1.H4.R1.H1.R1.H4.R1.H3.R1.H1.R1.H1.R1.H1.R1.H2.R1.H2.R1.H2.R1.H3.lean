import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2398580 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17114816731) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 14362386518) (lf 55528894341157) (lf 55528894341157)) (lf 140200551833775) (lf 105785658228184424664121374)) (node (node (lf 1433735) (lf 3293453) (lf 1433735) (lf 1433735)) (node (lf 15771984035) (lf 15033573472) (lf 15771984035) (lf 15771984035)) (lf 14027382921) (lf 15504007363)) (node (node (lf 7895918115861830975622) (lf 3309887) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12148170915) (lf 128655746220096) (lf 12148170915) (lf 12148170915)) (lf 6107619411) (lf 13355938164705535475754)) (node (node (lf 4228112411) (lf 3391851) (lf 4228112411) (lf 4228112411)) (lf 101717107974313) (lf 16711950553) (lf 132507192058031))) (node (node (node (lf 1089541) (lf 1720444884026638398) (lf 1089541) (lf 1089541)) (node (lf 56628003282983) (lf 17046741118) (lf 56628003282983) (lf 56628003282983)) (lf 17248559289) (lf 140202699579551)) (node (node (lf 1543675923) (lf 3424537) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 105563317338136) (lf 3288719403) (lf 3288719403)) (lf 129207314800843) (lf 15369789605)) (node (node (lf 84628054252200188107210760) (lf 3227975) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1387139475112755220) (lf 131956025983066) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 6241853509) (lf 62129722712165)) (node (node (lf 1318945) (lf 3391859) (lf 1318945) (lf 1318945)) (lf 136902151184537) (lf 121510733439131) (lf 1657386792662171728))) (node (node (node (lf 1368199) (lf 141304358772929) (lf 1368199) (lf 1368199)) (node (lf 8486285992611741450374) (lf 14362402902) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13624729795) (lf 12986944728738600452128)) (node (node (lf 29138736029715) (lf 3211559) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452263) (lf 125355600674856) (lf 16040452263) (lf 16040452263)) (lf 5436465227) (lf 16040911075)) (node (node (lf 50029859676187) (lf 3490133) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015777091735) (lf 136354877866086) (lf 105015777091735) (lf 105015777091735)) (lf 12617996333166656897094) (lf 110016382146554406048989228)) (node (node (lf 123708011454617) (lf 3391869) (lf 123708011454617) (lf 123708011454617)) (lf 1581237) (lf 761947) (lf 2056437))) (node (node (node (lf 1417361) (lf 3293443) (lf 1417361) (lf 1417361)) (node (lf 10920724719606218129416) (lf 17046757502) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 56630687948871) (lf 9445746397715736690848)) (node (node (lf 30238650343447) (lf 3277107) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607919) (lf 139650057355316) (lf 132504104607919) (lf 132504104607919)) (lf 16040714439) (lf 1892521)) (node (node (lf 10478164982626875818004) (lf 3408225) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 35737953558553) (lf 6510288983) (lf 69826572574799)) (node (node (lf 11208532131) (lf 1106053) (lf 11208532131) (lf 11208532131)) (lf 11732417495893667069982) (lf 53332690034767) (lf 25233924184)))) (node (node (node (node (lf 548899) (lf 2056411) (lf 548899) (lf 548899)) (node (lf 99517145063587) (lf 15033475168) (lf 99517145063587) (lf 99517145063587)) (lf 35738356228145) (lf 123710025195679)) (node (node (lf 1695919) (lf 3244303) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 15436226662) (lf 3020251173) (lf 3020251173)) (lf 1613961) (lf 8634112179769926238370)) (node (node (lf 18143619768341) (lf 3440961) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282388627) (lf 119861129461846) (lf 12282388627) (lf 12282388627)) (lf 6107586579) (lf 131407546245323)) (node (node (lf 6375858207) (lf 3195245) (lf 6375858207) (lf 6375858207)) (lf 106115288719513) (lf 1117015867454570648) (lf 131407411994831))) (node (node (node (lf 565253) (lf 140204578824415) (lf 565253) (lf 565253)) (node (lf 56628540203047) (lf 1187975) (lf 56628540203047) (lf 56628540203047)) (lf 4765294659) (lf 9371950412022486253726)) (node (node (lf 3422740499) (lf 3195163) (lf 3422740499) (lf 3422740499)) (node (lf 3154468903) (lf 125354526933016) (lf 3154468903) (lf 3154468903)) (lf 128657491869899) (lf 15369543845)) (node (node (lf 88520954929289) (lf 3244363) (lf 88520954929289) (lf 88520954929289)) (node (lf 9002839869819446395028) (lf 126458870415456) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1531274456747098180) (lf 7315742821)) (node (node (lf 53330676293663) (lf 3539315) (lf 53330676293663) (lf 53330676293663)) (lf 9150449853405299277976) (lf 122610245001371) (lf 17248952559))) (node (node (node (lf 9740061023700435124228) (lf 141303419248833) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1384489) (lf 15033491552) (lf 1384489) (lf 1384489)) (lf 15235375299) (lf 123710025212113)) (node (node (lf 29139004497941) (lf 3408169) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416622121) (lf 136350717116456) (lf 35737416622121) (lf 35737416622121)) (lf 5302214727) (lf 15503777959)) (node (node (lf 1270064574955225115) (lf 3424599) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 105015642742935) (lf 139653681234026) (lf 105015642742935) (lf 105015642742935)) (lf 12617996332616565440534) (lf 131957302051044)) (node (node (lf 8265006124671624741008) (lf 3506557) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1482909) (lf 6510321741) (lf 2056419))) (node (node (node (lf 94568470151300) (lf 3449251) (lf 94568470151300) (lf 94568470151300)) (node (lf 6789194545579406164104) (lf 11275477032) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14430036163) (lf 7181475939)) (node (node (lf 47832447049751) (lf 3424565) (lf 47832447049751) (lf 47832447049751)) (node (lf 8855234388183685070992) (lf 123157516910646) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 62128917192783) (lf 2040037)) (node (node (lf 10805813397) (lf 3375461) (lf 10805813397) (lf 10805813397)) (lf 66524279136281) (lf 53332287348761) (lf 61030076833839)) (node (node (lf 12013854883) (lf 1187973) (lf 12013854883) (lf 12013854883)) (lf 12953575599) (lf 69825498701911) (lf 206716306915384)))) (node (node (node (node (lf 1597573) (lf 25502253148) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 15436128358) (lf 125906229469349) (lf 125906229469349)) (lf 1441187619047669808) (lf 140202833862863)) (node (node (lf 270353) (lf 3522835) (lf 270353) (lf 270353)) (node (lf 11611234469) (lf 16107315312) (lf 11611234469) (lf 11611234469)) (lf 58829979623499) (lf 55531981545509)) (node (node (lf 48930482233367) (lf 3547567) (lf 48930482233367) (lf 48930482233367)) (node (lf 31339638579237) (lf 128657222615126) (lf 31339638579237) (lf 31339638579237)) (lf 14698569923) (lf 129207851638955)) (node (node (lf 14966595743) (lf 3285391) (lf 14966595743) (lf 14966595743)) (lf 136901614297241) (lf 12765570287955625001034) (lf 140203773452495))) (node (node (node (lf 1613957) (lf 1153061709118423230) (lf 1613957) (lf 1613957)) (node (lf 100616656707747) (lf 11275395112) (lf 100616656707747) (lf 100616656707747)) (lf 5570617411) (lf 53332690051105)) (node (node (lf 10134659219) (lf 3178785) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 136349643374616) (lf 7449600047) (lf 7449600047)) (lf 7315497035) (lf 61029808365607)) (node (node (lf 101715631349897) (lf 3178833) (lf 101715631349897) (lf 101715631349897)) (node (lf 30239992635415) (lf 139653010145376) (lf 30239992635415) (lf 30239992635415)) (lf 1531274456746983444) (lf 7315742765)) (node (node (lf 87045020344130017658339344) (lf 3424633) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 2056383) (lf 9224371956933029675162) (lf 16175177937))) (node (node (node (lf 368657) (lf 1157561459784024256) (lf 368657) (lf 368657)) (node (lf 31339370061863) (lf 15436144742) (lf 31339370061863) (lf 31339370061863)) (lf 55530505150531) (lf 141302345490641)) (node (node (lf 83417800140907063963435012) (lf 3522857) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62126769446957) (lf 117659824472116) (lf 62126769446957) (lf 62126769446957)) (lf 7449731143) (lf 16711999717)) (node (node (lf 14698143899) (lf 3359067) (lf 14698143899) (lf 14698143899)) (lf 855785096552431766) (lf 118211661586583) (lf 1957999)) (node (node (lf 2885984291) (lf 3408255) (lf 2885984291) (lf 2885984291)) (lf 1564735) (lf 6510321693) (lf 1859763))) (node (node (node (lf 385055) (lf 3383707) (lf 385055) (lf 385055)) (node (lf 1342130966160048171) (lf 12215001142) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 118211393151171) (lf 6913024067)) (node (node (lf 100615582834835) (lf 3359031) (lf 100615582834835) (lf 100615582834835)) (node (lf 3691421747) (lf 131953610063926) (lf 3691421747) (lf 3691421747)) (lf 15101206735) (lf 16712081577)) (node (node (lf 14832345237) (lf 3539301) (lf 14832345237) (lf 14832345237)) (lf 31339638497305) (lf 8120901657) (lf 69826438291503)) (node (node (lf 1351717) (lf 11275378728) (lf 1351717) (lf 1351717)) (lf 140200686117047) (lf 52232909938767) (lf 16712114393)))) (node (node (node (node (lf 1335443) (lf 210015244632158) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855876) (lf 16107217008) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1441187618644951072) (lf 122610245099679)) (node (node (lf 1319057) (lf 3227927) (lf 1319057) (lf 1319057)) (node (lf 1417381) (lf 17046839422) (lf 1417381) (lf 1417381)) (lf 12175328513094859710530) (lf 1603336999258325028)) (node (node (lf 48930482233365) (lf 3227973) (lf 48930482233365) (lf 48930482233365)) (node (lf 1387139475112869924) (lf 123159932829786) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 5973368853) (lf 9224444023324234301610)) (node (node (lf 12819095703) (lf 3441009) (lf 12819095703) (lf 12819095703)) (lf 136901614280873) (lf 122610379350219) (lf 8855513644349823500462))) (node (node (node (lf 319495) (lf 141304358969569) (lf 319495) (lf 319495)) (node (lf 127005338427555) (lf 12214919222) (lf 127005338427555) (lf 127005338427555)) (lf 13356277955) (lf 53332555800657)) (node (node (lf 14161207443) (lf 3178789) (lf 14161207443) (lf 14161207443)) (node (lf 11745452199) (lf 105564391079976) (lf 11745452199) (lf 11745452199)) (lf 6241755205) (lf 13208364209366475784230)) (node (node (lf 7969822186296669536392) (lf 3375445) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11437233557518980268054) (lf 136354743648356) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 52232775720983) (lf 7584194637)) (node (node (lf 123705863954585) (lf 3539321) (lf 123705863954585) (lf 123705863954585)) (lf 12819259563) (lf 1810525) (lf 811091))) (node (node (node (lf 630813) (lf 3219847) (lf 630813) (lf 630813)) (node (lf 10920724719606218145828) (lf 16107233392) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 15369543875) (lf 9445746397716005191888)) (node (node (lf 810733704834072708) (lf 3309867) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 91882494649641645491191824) (lf 126455917625396) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 13893198023) (lf 1974503)) (node (node (lf 1946378261) (lf 3211615) (lf 1946378261) (lf 1946378261)) (lf 31339772813353) (lf 972895731106496662) (lf 62129856929839)) (node (node (lf 3422871587) (lf 3539327) (lf 3422871587) (lf 3422871587)) (lf 69823350956079) (lf 14832844956) (lf 16712114357))) (node (node (node (lf 1302673) (lf 3178765) (lf 1302673) (lf 1302673)) (node (lf 15772000427) (lf 14362484822) (lf 15772000427) (lf 15772000427)) (lf 8486466157489704943750) (lf 15772459235)) (node (node (lf 118209782161559) (lf 3506487) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691405331) (lf 119859653066816) (lf 3691405331) (lf 3691405331)) (lf 712787) (lf 1925227)) (node (node (lf 2214846487) (lf 3457383) (lf 2214846487) (lf 2214846487)) (lf 66524816023593) (lf 123709622509721) (lf 140203907735787)) (node (node (lf 55528894275619) (lf 12214902838) (lf 55528894275619) (lf 55528894275619)) (lf 12819292319) (lf 69825364451359) (lf 17249018041))))) (node (node (node (node (node (lf 548869) (lf 2089211) (lf 548869) (lf 548869)) (node (lf 88253503491431971867082756) (lf 14630469637) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551833759) (lf 123710025195735)) (node (node (lf 1695879) (lf 3326221) (lf 1695879) (lf 1695879)) (node (lf 1053937981860438178) (lf 15301640209) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1777863) (lf 15504007331)) (node (node (lf 7896026205551489900678) (lf 3350935) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12148170899) (lf 131954281152576) (lf 12148170899) (lf 12148170899)) (lf 5839151171) (lf 13355938164705535279146)) (node (node (lf 6375596059) (lf 3441003) (lf 6375596059) (lf 6375596059)) (lf 101717107974297) (lf 15101272217) (lf 140203907735759))) (node (node (node (lf 73733) (lf 141304358887647) (lf 73733) (lf 73733)) (node (lf 56628540153895) (lf 139271) (lf 56628540153895) (lf 56628540153895)) (lf 17248559265) (lf 8265145767599913156766)) (node (node (lf 1812111379) (lf 3473689) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 117657945423896) (lf 3288719399) (lf 3288719399)) (lf 129207314768067) (lf 16443613413)) (node (node (lf 84628054252200188107194376) (lf 3342663) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12148170901) (lf 136354072559706) (lf 12148170901) (lf 12148170901)) (lf 6241853461) (lf 7584194667)) (node (node (lf 35736342749213) (lf 3424627) (lf 35736342749213) (lf 35736342749213)) (lf 136901614182553) (lf 121510733373595) (lf 1657386792662171696))) (node (node (node (lf 1630343) (lf 141303956250849) (lf 1630343) (lf 1630343)) (node (lf 8486322021408760414342) (lf 14630469639) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 14161600707) (lf 12986944728738332016672)) (node (node (lf 1677893651) (lf 3227943) (lf 1677893651) (lf 1677893651)) (node (lf 16040583343) (lf 126455112319016) (lf 16040583343) (lf 16040583343)) (lf 5436465223) (lf 15504007367)) (node (node (lf 50029725442067) (lf 3539285) (lf 50029725442067) (lf 50029725442067)) (node (lf 101717107859607) (lf 139653412798566) (lf 101717107859607) (lf 101717107859607)) (lf 12617996333166656897046) (lf 132507057873125)) (node (node (lf 7084274890716363292816) (lf 3416479) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1581229) (lf 6241869853) (lf 2007267))) (node (node (node (lf 1286277) (lf 3326211) (lf 1286277) (lf 1286277)) (node (lf 11342766245) (lf 10200743953) (lf 11342766245) (lf 11342766245)) (lf 12027664488512300269574) (lf 9445746396616225063072)) (node (node (lf 47830836387863) (lf 3309875) (lf 47830836387863) (lf 47830836387863)) (node (lf 132504104607917) (lf 105565330604086) (lf 132504104607917) (lf 132504104607917)) (lf 16040845519) (lf 16712081637)) (node (node (lf 10805813403) (lf 3440993) (lf 10805813403) (lf 10805813403)) (lf 66524816023607) (lf 8120901719) (lf 69826572574767)) (node (node (lf 11476967587) (lf 139269) (lf 11476967587) (lf 11476967587)) (lf 11732696719620923834398) (lf 69825498701915) (lf 25233924152)))) (node (node (node (node (lf 9518817198302440767492) (lf 25502253148) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 15301640197) (lf 125905424130211) (lf 125905424130211)) (lf 35738356228129) (lf 123710025162959)) (node (node (lf 927837191354318982) (lf 3260687) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703013) (lf 15704342545) (lf 3288703013) (lf 3288703013)) (lf 1777873) (lf 1876069)) (node (node (lf 13745439023113) (lf 3473729) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466531) (lf 123159664394326) (lf 1466531) (lf 1466531)) (lf 14698602707) (lf 130307900137643)) (node (node (lf 10805829787) (lf 3309933) (lf 10805829787) (lf 10805829787)) (lf 136902151184567) (lf 1794139) (lf 131407411994799))) (node (node (node (lf 1122437) (lf 140203773386943) (lf 1122437) (lf 1122437)) (node (lf 88858040197222780681601030) (lf 10200743943) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5033730115) (lf 1843297)) (node (node (lf 5570224147) (lf 3244315) (lf 5570224147) (lf 5570224147)) (node (lf 4228243499) (lf 126454038577176) (lf 4228243499) (lf 4228243499)) (lf 5436448843) (lf 9003074083391570215076)) (node (node (lf 101715631349911) (lf 3260747) (lf 101715631349911) (lf 101715631349911)) (node (lf 1499191) (lf 128657893703776) (lf 1499191) (lf 1499191)) (lf 1531274456747098132) (lf 59930565189709)) (node (node (lf 35736342732825) (lf 3252619) (lf 35736342732825) (lf 35736342732825)) (lf 1564851) (lf 120410684874907) (lf 16175194321))) (node (node (node (lf 11342651529) (lf 1157564758855909568) (lf 11342651529) (lf 11342651529)) (node (lf 26940786663461) (lf 15301640199) (lf 26940786663461) (lf 26940786663461)) (lf 8338874188302428700867) (lf 141302345490653)) (node (node (lf 1946361877) (lf 3424553) (lf 1946361877) (lf 1946361877)) (node (lf 62126769446959) (lf 139649252048936) (lf 62126769446959) (lf 62126769446959)) (lf 6375989323) (lf 131407143297191)) (node (node (lf 120407194837147) (lf 3473751) (lf 120407194837147) (lf 120407194837147)) (node (lf 855785096552530086) (lf 136355548954736) (lf 855785096552530086) (lf 855785096552530086)) (lf 119311441748119) (lf 131957302050988)) (node (node (lf 8265006124671490523280) (lf 3539325) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 12953493677) (lf 794717) (lf 2056403))) (node (node (node (lf 253969) (lf 3482023) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 12080021521) (lf 1400875) (lf 1400875)) (lf 15503777987) (lf 6778806339)) (node (node (lf 84022336846697872777953286) (lf 3473717) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8855301943827497320592) (lf 125356540198966) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 62128917192781) (lf 16711983273)) (node (node (lf 1319069) (lf 3391845) (lf 1319069) (lf 1319069)) (lf 35737953542185) (lf 66526426882073) (lf 69826438324303)) (node (node (lf 15235080355) (lf 10200743941) (lf 15235080355) (lf 15235080355)) (lf 17114341567) (lf 53332690001951) (lf 17249018101)))) (node (node (node (node (lf 1204359) (lf 25502253148) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 15704342533) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1441187619047669792) (lf 140202833862815)) (node (node (lf 401425) (lf 3178773) (lf 401425) (lf 401425)) (node (lf 1417387) (lf 16643981329) (lf 1417387) (lf 1417387)) (lf 58829979639883) (lf 59930162274341)) (node (node (lf 48932092846103) (lf 3490115) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339638579221) (lf 131955757547606) (lf 31339638579221) (lf 31339638579221)) (lf 14698569875) (lf 9224444023324234498250)) (node (node (lf 10671579287) (lf 3309935) (lf 10671579287) (lf 10671579287)) (lf 106115288703145) (lf 12765570287955625000986) (lf 140203773452463))) (node (node (node (lf 1105927) (lf 1153061708313116862) (lf 1105927) (lf 1105927)) (node (lf 100617059377319) (lf 12080021511) (lf 100617059377319) (lf 100617059377319)) (lf 6644359235) (lf 53332690018385)) (node (node (lf 14161191059) (lf 3211553) (lf 14161191059) (lf 14161191059)) (node (lf 11879702695) (lf 139648178307096) (lf 11879702695) (lf 11879702695)) (lf 5436448837) (lf 61029808136231)) (node (node (lf 6789122479188201341064) (lf 3211601) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638307581975) (lf 126459138850916) (lf 34638307581975) (lf 34638307581975)) (lf 1761367) (lf 7584194661)) (node (node (lf 87046200935750735069642768) (lf 3449251) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1466539) (lf 9224371956933029609626) (lf 17248952529))) (node (node (node (lf 630801) (lf 3162371) (lf 630801) (lf 630801)) (node (lf 26940786663433) (lf 15704342535) (lf 26940786663433) (lf 26940786663433)) (lf 6778560579) (lf 123710025113761)) (node (node (lf 99516071190675) (lf 3162411) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446953) (lf 119858847760436) (lf 62126769446953) (lf 62126769446953)) (lf 7449862223) (lf 1892581)) (node (node (lf 14698111123) (lf 3391835) (lf 14698111123) (lf 14698111123)) (lf 855784546461073558) (lf 122609976533143) (lf 62129856929895)) (node (node (lf 3422855203) (lf 3441023) (lf 3422855203) (lf 3422855203)) (lf 35738356211759) (lf 761933) (lf 1728691))) (node (node (node (lf 647199) (lf 3178761) (lf 647199) (lf 647199)) (node (lf 11745468587) (lf 12885426193) (lf 11745468587) (lf 11745468587)) (lf 127007486173379) (lf 6913024035)) (node (node (lf 118207768879251) (lf 3408183) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557187619) (lf 136351656640566) (lf 3557187619) (lf 3557187619)) (lf 132506252353743) (lf 1974441)) (node (node (lf 1810589) (lf 3359079) (lf 1810589) (lf 1810589)) (lf 66524279119913) (lf 66526963769369) (lf 110620845065368920025317422)) (node (node (lf 29139809902627) (lf 12080021509) (lf 29139809902627) (lf 29139809902627)) (lf 140200686117039) (lf 69825364451415) (lf 16712114361)))) (node (node (node (node (lf 1597587) (lf 210015244632126) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 16643981317) (lf 1368103) (lf 1368103)) (lf 12953575609) (lf 140202699612367)) (node (node (lf 1450129) (lf 3277079) (lf 1450129) (lf 1450129)) (node (lf 15906218149) (lf 92369177608216) (lf 15906218149) (lf 15906218149)) (lf 12175328519692063703115) (lf 1603340847750348836)) (node (node (lf 84626873552489231146975240) (lf 3342661) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1387139475112869908) (lf 125358956118106) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 6241804357) (lf 9224435015574619766954)) (node (node (lf 14966579351) (lf 3457393) (lf 14966579351) (lf 14966579351)) (lf 136901614280857) (lf 138003676373211) (lf 9372026984762097385646))) (node (node (node (lf 581639) (lf 141304358969537) (lf 581639) (lf 581639)) (node (lf 127005875298467) (lf 12885426183) (lf 127005875298467) (lf 127005875298467)) (lf 13624713411) (lf 53332555735073)) (node (node (lf 14161240211) (lf 3227941) (lf 14161240211) (lf 14161240211)) (node (lf 12819226795) (lf 117659019165736) (lf 12819226795) (lf 12819226795)) (lf 7315497029) (lf 1612345298024710182)) (node (node (lf 7969822190145161576584) (lf 3391829) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11437260579666835849238) (lf 139653278580836) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 52232641470535) (lf 7584194605)) (node (node (lf 123708011454623) (lf 3187075) (lf 123708011454623) (lf 123708011454623)) (lf 12819259547) (lf 6510321755) (lf 811059))) (node (node (node (lf 630829) (lf 3227907) (lf 630829) (lf 630829)) (node (lf 10920688686960707141640) (lf 16643981319) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 125357547602052) (lf 8302034753247350751392)) (node (node (lf 1237015) (lf 3211569) (lf 1237015) (lf 1237015)) (node (lf 91882494649641645356941328) (lf 128654940913716) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 14966972619) (lf 16175128745)) (node (node (lf 2214830101) (lf 3318163) (lf 2214830101) (lf 2214830101)) (lf 31339772813337) (lf 999917878962077846) (lf 69826572574823)) (node (node (lf 6644097059) (lf 57349) (lf 6644097059) (lf 6644097059)) (lf 69823350956063) (lf 15034196124) (lf 16443547829))) (node (node (node (lf 1433745) (lf 3195149) (lf 1433745) (lf 1433745)) (node (lf 11745452195) (lf 14630469649) (lf 11745452195) (lf 11745452195)) (lf 1630405) (lf 15369789635)) (node (node (lf 118209782145171) (lf 3522871) (lf 118209782145171) (lf 118209782145171)) (node (lf 11289650596080848748562) (lf 123158187999296) (lf 11289650596080848748562) (lf 11289650596080848748562)) (lf 745555) (lf 61030211084363)) (node (node (lf 4228128799) (lf 3506535) (lf 4228128799) (lf 4228128799)) (lf 66524816023577) (lf 16711885015) (lf 132507192090831)) (node (node (lf 29140078370853) (lf 12885426181) (lf 29140078370853) (lf 29140078370853)) (lf 17114325175) (lf 69825364418639) (lf 16711884985))))) (node (node (node (node (node (lf 286739) (lf 16846250203) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 14630821978) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9371810785588483047582) (lf 123710025195727)) (node (node (lf 1433759) (lf 3162383) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 15302008932) (lf 1417261) (lf 1417261)) (lf 1712325) (lf 15772442819)) (node (node (lf 7896026205551422750854) (lf 3375425) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499315) (lf 136352327729216) (lf 1499315) (lf 1499315)) (lf 5839151123) (lf 13355929156955920744490)) (node (node (lf 4228112407) (lf 3457387) (lf 4228112407) (lf 4228112407)) (lf 136901614297269) (lf 136904298930329) (lf 140203907735727))) (node (node (node (lf 172037) (lf 141304358887615) (lf 172037) (lf 172037)) (node (lf 56628003266595) (lf 1187847) (lf 56628003266595) (lf 56628003266595)) (lf 9445602264933327044768) (lf 9371954918371161129118)) (node (node (lf 3422724115) (lf 3490073) (lf 3422724115) (lf 3422724115)) (node (lf 4228259887) (lf 119856968712216) (lf 4228259887) (lf 4228259887)) (lf 119860593516738) (lf 16443547845)) (node (node (lf 84122774184073) (lf 3162443) (lf 84122774184073) (lf 84122774184073)) (node (lf 16443187381) (lf 139652607492186) (lf 16443187381) (lf 16443187381)) (lf 5973254165) (lf 62129722712141)) (node (node (lf 35736342749209) (lf 3473779) (lf 35736342749209) (lf 35736342749209)) (lf 7084382990303170461848) (lf 122610245066955) (lf 1657386792661942320))) (node (node (node (lf 1122313) (lf 141303956250817) (lf 1122313) (lf 1122313)) (node (lf 8486322024707362447494) (lf 14630838362) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 15235342531) (lf 12986944727638820388896)) (node (node (lf 1946329107) (lf 3309863) (lf 1946329107) (lf 1946329107)) (node (lf 8781505959783715651750) (lf 128654135607336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6376005711) (lf 15504007335)) (node (node (lf 50029859659795) (lf 3359063) (lf 50029859659795) (lf 50029859659795)) (node (lf 105015642841239) (lf 131957099724906) (lf 105015642841239) (lf 105015642841239)) (lf 12617969311018801217558) (lf 132507057873069)) (node (node (lf 8264866511433774596240) (lf 3441021) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1581213) (lf 6241869901) (lf 2007251))) (node (node (node (lf 1417349) (lf 3350935) (lf 1417349) (lf 1417349)) (node (lf 11879653543) (lf 10201735192) (lf 11879653543) (lf 11879653543)) (lf 12027736546106338197510) (lf 1859683)) (node (node (lf 47832447000599) (lf 3375413) (lf 47832447000599) (lf 47832447000599)) (node (lf 132504104607913) (lf 117659958689846) (lf 132504104607913) (lf 132504104607913)) (lf 8781650092566125297862) (lf 1974501)) (node (node (lf 1286299) (lf 3490145) (lf 1286299) (lf 1286299)) (lf 31339772715033) (lf 5973401625) (lf 69826438324327)) (node (node (lf 15235063971) (lf 1187845) (lf 15235063971) (lf 15235063971)) (lf 11732696719070564040734) (lf 53332690034719) (lf 206716306915384)))) (node (node (node (node (lf 1204357) (lf 3113068) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 15301910628) (lf 125905692565667) (lf 125905692565667)) (lf 35738356162593) (lf 140202833862871)) (node (node (lf 1187857) (lf 3293455) (lf 1187857) (lf 1187857)) (node (lf 7315267629) (lf 15704662122) (lf 7315267629) (lf 7315267629)) (lf 972891882010476680) (lf 59930162520133)) (node (node (lf 18143619768329) (lf 3506497) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466515) (lf 125358687682646) (lf 1466515) (lf 1466515)) (lf 14430134467) (lf 131407411962059)) (node (node (lf 10805829783) (lf 3342701) (lf 10805829783) (lf 10805829783)) (lf 101717107875993) (lf 52233044189259) (lf 140203773485263))) (node (node (node (lf 1220741) (lf 1153061709118554334) (lf 1220741) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 10201653272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6644342851) (lf 53332690051161)) (node (node (lf 3422773267) (lf 3277083) (lf 3422773267) (lf 3422773267)) (node (lf 4228243495) (lf 128653061865496) (lf 4228243495) (lf 4228243495)) (lf 5167996997) (lf 1892455)) (node (node (lf 101715094462601) (lf 3293515) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638441930791) (lf 131956428636256) (lf 34638441930791) (lf 34638441930791)) (lf 1531272257321074708) (lf 59930565189677)) (node (node (lf 53330676293661) (lf 3375481) (lf 53330676293661) (lf 53330676293661)) (lf 1564843) (lf 9224371956933029675210) (lf 16175194289))) (node (node (node (lf 6198790635083801870468) (lf 1157564758855778496) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31338833174565) (lf 15301927012) (lf 31338833174565) (lf 31338833174565)) (lf 1613893) (lf 141302345490649)) (node (node (lf 3556974613) (lf 3457321) (lf 3556974613) (lf 3556974613)) (node (lf 35737416605737) (lf 100067638165556) (lf 35737416605737) (lf 35737416605737)) (lf 7449731147) (lf 1071983720075411622)) (node (node (lf 14698127515) (lf 3490135) (lf 14698127515) (lf 14698127515)) (node (lf 855785096552530070) (lf 139654083887216) (lf 855785096552530070) (lf 855785096552530070)) (lf 122610110881943) (lf 130307833233580)) (node (node (lf 1335331) (lf 3359103) (lf 1335331) (lf 1335331)) (lf 12953493661) (lf 6510321693) (lf 2056371))) (node (node (node (lf 385041) (lf 3514795) (lf 385041) (lf 385041)) (node (lf 58827026571307) (lf 12080783412) (lf 58827026571307) (lf 58827026571307)) (lf 14430101703) (lf 6778806307)) (node (node (lf 84023517438318590189256710) (lf 3506485) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8855301943827363070096) (lf 126456051843126) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 12396644407632502292496) (lf 1876137)) (node (node (lf 14832378013) (lf 3424613) (lf 14832378013) (lf 14832378013)) (lf 35737953542169) (lf 8120967257) (lf 69826438324271)) (node (node (lf 15235113123) (lf 10201636888) (lf 15235113123) (lf 15235113123)) (lf 106115691372719) (lf 69825498701903) (lf 141303956283609)))) (node (node (node (node (lf 1335431) (lf 2089087) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 15704563818) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1441187619047604256) (lf 122610245099727)) (node (node (lf 663569) (lf 3227925) (lf 663569) (lf 663569)) (node (lf 15906218155) (lf 16644186232) (lf 15906218155) (lf 15906218155)) (lf 58829979607107) (lf 1603340847750594628)) (node (node (lf 18143619751945) (lf 3178821) (lf 18143619751945) (lf 18143619751945)) (node (lf 29140480991253) (lf 136353804124246) (lf 29140480991253) (lf 29140480991253)) (lf 981902380672499858) (lf 9224444023324234498218)) (node (node (lf 12819095707) (lf 3375473) (lf 12819095707) (lf 12819095707)) (lf 106115288703129) (lf 12765561280206010400794) (lf 9372026984762366017742))) (node (node (node (lf 73735) (lf 1148555359906676926) (lf 73735) (lf 73735)) (node (lf 127005875314855) (lf 12080701492) (lf 127005875314855) (lf 127005875314855)) (lf 6644392003) (lf 53332690018337)) (node (node (lf 10403111059) (lf 3277089) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 98967321215016) (lf 12819243183) (lf 12819243183)) (lf 6241787981) (lf 1612349146651181126)) (node (node (lf 7969714099905612644488) (lf 3244369) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11437260579666835947558) (lf 128658162139236) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 48934106587207) (lf 62129722662989)) (node (node (lf 87046201075363972919820304) (lf 3473785) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1466523) (lf 9224362949183415074970) (lf 17248952497))) (node (node (node (lf 368645) (lf 3187075) (lf 368645) (lf 368645)) (node (lf 26940786647049) (lf 15704580202) (lf 26940786647049) (lf 26940786647049)) (lf 6778626117) (lf 141302345490593)) (node (node (lf 99516339658901) (lf 3195179) (lf 99516339658901) (lf 99516339658901)) (node (lf 91880723694654925561987088) (lf 123157382692916) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 14027448523) (lf 15504023721)) (node (node (lf 981871590655615122) (lf 3490139) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515577) (lf 999917878962176198) (lf 69826572574827)) (node (node (lf 6644080675) (lf 3473791) (lf 6644080675) (lf 6644080675)) (lf 35738356211743) (lf 761885) (lf 1126034062429536434))) (node (node (node (lf 647215) (lf 3211529) (lf 647215) (lf 647215)) (node (lf 11611234467) (lf 12886089792) (lf 11611234467) (lf 11611234467)) (lf 127008023044291) (lf 7181459523)) (node (node (lf 100615985504407) (lf 3424567) (lf 100615985504407) (lf 100615985504407)) (node (lf 3557187603) (lf 139650191573046) (lf 3557187603) (lf 3557187603)) (lf 16175079633) (lf 2039977)) (node (node (lf 1302559) (lf 3408231) (lf 1302559) (lf 1302559)) (lf 66524279119897) (lf 15101272279) (lf 110621361578709332567638062)) (node (node (lf 55528088969251) (lf 12080685108) (lf 55528088969251) (lf 55528088969251)) (lf 140200686117023) (lf 52232909938719) (lf 136905641107641)))) (node (node (node (node (lf 1597603) (lf 210015244501054) (lf 1597603) (lf 1597603)) (node (lf 30239321546787) (lf 16644087928) (lf 30239321546787) (lf 30239321546787)) (lf 17248559295) (lf 140202699612319)) (node (node (lf 1712273) (lf 3375385) (lf 1712273) (lf 1712273)) (node (lf 1941677) (lf 98966247473176) (lf 1941677) (lf 1941677)) (lf 120410416439491) (lf 15906676963)) (node (node (lf 84628054252200188107210772) (lf 3162439) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11363446580124630417428) (lf 126458467762266) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6241804309) (lf 9224444022773874507946)) (node (node (lf 14966841503) (lf 3482023) (lf 14966841503) (lf 14966841503)) (lf 106115288604825) (lf 122610379350171) (lf 1974385))) (node (node (node (lf 1122439) (lf 141304358904033) (lf 1122439) (lf 1122439)) (node (lf 127005875364007) (lf 12886007872) (lf 127005875364007) (lf 127005875364007)) (lf 14161584323) (lf 12986944728738600517712)) (node (node (lf 7748434236364146507923) (lf 3309861) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452267) (lf 119858042454056) (lf 16040452267) (lf 16040452267)) (lf 7315628109) (lf 1612349146650951718)) (node (node (lf 7969822190145161560200) (lf 3424597) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11437260579116744491030) (lf 128658296356966) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 47834326425623) (lf 7315693645)) (node (node (lf 123705863938201) (lf 3219847) (lf 123705863938201) (lf 123705863938201)) (lf 12819194011) (lf 6510321755) (lf 679987))) (node (node (node (lf 9887797121271134814212) (lf 3252619) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10920724715757726105608) (lf 16644104312) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1630279) (lf 9445746397716005191840)) (node (node (lf 30238247673875) (lf 3309873) (lf 30238247673875) (lf 30238247673875)) (node (lf 132503030849709) (lf 131953475846196) (lf 132503030849709) (lf 132503030849709)) (lf 16040714443) (lf 2040039)) (node (node (lf 6241394717) (lf 3342687) (lf 6241394717) (lf 6241394717)) (lf 66524279136309) (lf 999917328870719638) (lf 62129856897103)) (node (node (lf 3422904355) (lf 1105925) (lf 3422904355) (lf 3422904355)) (lf 69823216672815) (lf 1826911) (lf 136355885383860))) (node (node (node (lf 1695889) (lf 3244301) (lf 1695889) (lf 1695889)) (node (lf 129204361715875) (lf 14630920282) (lf 129204361715875) (lf 129204361715875)) (lf 14564335815) (lf 15369789603)) (node (node (lf 118209782210711) (lf 3211583) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282405043) (lf 125357211287616) (lf 12282405043) (lf 12282405043)) (lf 680003) (lf 59930565173323)) (node (node (lf 6375612447) (lf 3539303) (lf 6375612447) (lf 6375612447)) (lf 66524279021593) (lf 14564384921) (lf 132507192090799)) (node (node (lf 55528357437477) (lf 12885991488) (lf 55528357437477) (lf 55528357437477)) (lf 17114325167) (lf 69825364418591) (lf 1153058410180837560))))) (node (node (node (node (node (lf 548883) (lf 2056427) (lf 548883) (lf 548883)) (node (lf 88255274414891845003001860) (lf 15033171973) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1581121) (lf 140202833862875)) (node (node (lf 1695903) (lf 3211535) (lf 1695903) (lf 1695903)) (node (lf 3288703019) (lf 15435874321) (lf 3288703019) (lf 3288703019)) (lf 1777861) (lf 15772442787)) (node (node (lf 1253401) (lf 3408193) (lf 1253401) (lf 1253401)) (node (lf 12282388643) (lf 139650862661696) (lf 12282388643) (lf 12282388643)) (lf 6107586627) (lf 13355938164155175485482)) (node (node (lf 6375596055) (lf 3178861) (lf 6375596055) (lf 6375596055)) (lf 106115288719529) (lf 16711884953) (lf 140203773485287))) (node (node (node (lf 303109) (lf 141304358756543) (lf 303109) (lf 303109)) (node (lf 56628540137507) (lf 1105937) (lf 56628540137507) (lf 56628540137507)) (lf 1597507) (lf 9371954918370892693662)) (node (node (lf 1812127763) (lf 3162395) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 123155503644696) (lf 7449485359) (lf 7449485359)) (lf 128656686538946) (lf 16443547813)) (node (node (lf 119307280507029) (lf 3195211) (lf 119307280507029) (lf 119307280507029)) (node (lf 134702591025317) (lf 125359358771296) (lf 134702591025317) (lf 134702591025317)) (lf 6241689621) (lf 62129722712109)) (node (node (lf 53328528793625) (lf 3506547) (lf 53328528793625) (lf 53328528793625)) (lf 9150449853405433594024) (lf 122610245066907) (lf 1657386792527724592))) (node (node (node (lf 9739988966106397196292) (lf 141303956119745) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 15033171975) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14161633475) (lf 123710025212121)) (node (node (lf 3556941843) (lf 3375401) (lf 3556941843) (lf 3556941843)) (node (lf 1450033) (lf 131952670539816) (lf 1450033) (lf 1450033)) (lf 7449747535) (lf 16040911015)) (node (node (lf 1270031589472165906) (lf 3408215) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 100617327796375) (lf 136355146301546) (lf 100617327796375) (lf 100617327796375)) (lf 12617996333166656798742) (lf 130307900350637)) (node (node (lf 8265006124671624773776) (lf 3473789) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1482925) (lf 6241869853) (lf 2007219))) (node (node (node (lf 1417373) (lf 3416479) (lf 1417373) (lf 1417373)) (node (lf 12416524455) (lf 11274616849) (lf 12416524455) (lf 12416524455)) (lf 13893165251) (lf 6913040483)) (node (node (lf 47832446984211) (lf 3391797) (lf 47832446984211) (lf 47832446984211)) (node (lf 7084346957107568115856) (lf 119858981978166) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1712209) (lf 16175112361)) (node (node (lf 14832345243) (lf 3514795) (lf 14832345243) (lf 14832345243)) (lf 66524279136297) (lf 66526963769431) (lf 61030076833871)) (node (node (lf 11476983971) (lf 1089553) (lf 11476983971) (lf 11476983971)) (lf 12953575607) (lf 53332690001999) (lf 206716306915384)))) (node (node (node (node (lf 1335429) (lf 3113052) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 15435874309) (lf 125906229436579) (lf 125906229436579)) (lf 11806208975238511067168) (lf 123710025162911)) (node (node (lf 139273) (lf 3326223) (lf 139273) (lf 139273)) (node (lf 7315234853) (lf 16107044881) (lf 7315234853) (lf 7315234853)) (lf 1663051) (lf 59930162520101)) (node (node (lf 31338296188951) (lf 3522881) (lf 31338296188951) (lf 31338296188951)) (node (lf 1482805) (lf 126458199326806) (lf 1482805) (lf 1482805)) (lf 14430134419) (lf 131407411765419)) (node (node (lf 12819112095) (lf 3211631) (lf 12819112095) (lf 12819112095)) (lf 136901614297257) (lf 52232909905995) (lf 140203773485231))) (node (node (node (lf 1351813) (lf 1153061709118554302) (lf 1351813) (lf 1351813)) (node (lf 96218610196643) (lf 11274616839) (lf 96218610196643) (lf 96218610196643)) (lf 5033746499) (lf 53332690051153)) (node (node (lf 82814444134824463330082835) (lf 3522845) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449468967) (lf 131951596797976) (lf 7449468967) (lf 7449468967)) (lf 6241755211) (lf 61029808365639)) (node (node (lf 119309428007063) (lf 3342667) (lf 119309428007063) (lf 119309428007063)) (node (lf 34638307680279) (lf 136354475212896) (lf 34638307680279) (lf 34638307680279)) (lf 1531274456344330260) (lf 7315742797)) (node (node (lf 53330676293657) (lf 3408249) (lf 53330676293657) (lf 53330676293657)) (lf 1564827) (lf 8191345281055680184474) (lf 17248952557))) (node (node (node (lf 237585) (lf 1157564758318907584) (lf 237585) (lf 237585)) (node (lf 22542605918217) (lf 15435874311) (lf 22542605918217) (lf 22542605918217)) (lf 5167947843) (lf 123710025179297)) (node (node (lf 3557007381) (lf 3506473) (lf 3557007381) (lf 3557007381)) (node (lf 62125695672361) (lf 105565196386356) (lf 62125695672361) (lf 62125695672361)) (lf 6375989319) (lf 16175128805)) (node (node (lf 120407194820755) (lf 3539287) (lf 120407194820755) (lf 120407194820755)) (node (lf 828762948696850582) (lf 139654620758136) (lf 828762948696850582) (lf 828762948696850582)) (lf 122609976631447) (lf 131957302001836)) (node (node (lf 2617548835) (lf 3383707) (lf 2617548835) (lf 2617548835)) (lf 105565197271196) (lf 6510321741) (lf 1859795))) (node (node (node (lf 647185) (lf 3547567) (lf 647185) (lf 647185)) (node (lf 1342097980676988962) (lf 12214255633) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 15503909063) (lf 7181492323)) (node (node (lf 84023517546408279781031942) (lf 3522869) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1466419) (lf 128655075131446) (lf 1466419) (lf 1466419)) (lf 12396716465226540220432) (lf 2040049)) (node (node (lf 1286293) (lf 3457381) (lf 1286293) (lf 1286293)) (lf 66524816023605) (lf 6510288921) (lf 69826438291535)) (node (node (lf 8338730055520019054755) (lf 11274616837) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115691372703) (lf 69825498701855) (lf 141303956283577)))) (node (node (node (node (lf 1597575) (lf 69826438225983) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 16107044869) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 11806208975238511067168) (lf 140202699612375)) (node (node (lf 1187977) (lf 3211543) (lf 1187977) (lf 1187977)) (node (lf 1450157) (lf 17046683665) (lf 1450157) (lf 1450157)) (lf 12175256455500821782594) (lf 1603340847750594596)) (node (node (lf 31338296188949) (lf 3195205) (lf 31338296188949) (lf 31338296188949)) (node (lf 31339638464533) (lf 139652339056726) (lf 31339638464533) (lf 31339638464533)) (lf 6241853523) (lf 8781713157805590528170)) (node (node (lf 14966579355) (lf 3408241) (lf 14966579355) (lf 14966579355)) (lf 136902151184565) (lf 122610379350227) (lf 9372026984762366017710))) (node (node (node (lf 188423) (lf 141304358969585) (lf 188423) (lf 188423)) (node (lf 100617059360931) (lf 12214255623) (lf 100617059360931) (lf 100617059360931)) (lf 97322144410151951708749891) (lf 53332689952801)) (node (node (lf 12013723795) (lf 3359011) (lf 12013723795) (lf 12013723795)) (node (lf 16040468655) (lf 100066832859176) (lf 16040468655) (lf 16040468655)) (lf 7315529805) (lf 1612349146651181094)) (node (node (lf 7969822190145161576596) (lf 3342673) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11437260579666835947542) (lf 131956697071716) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 52232775721031) (lf 62129722662957)) (node (node (lf 106113677910169) (lf 3506553) (lf 106113677910169) (lf 106113677910169)) (lf 1400987) (lf 9224371956382669815962) (lf 9445818464107209818288))) (node (node (node (lf 368669) (lf 3195139) (lf 368669) (lf 368669)) (node (lf 89462576903014139050622984) (lf 16107044871) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 11953940561512599404548) (lf 141302345474265)) (node (node (lf 702645114753925252) (lf 3244331) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 91882494582086001678942224) (lf 125356405981236) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 16040730831) (lf 16712081639)) (node (node (lf 1286173) (lf 3162463) (lf 1286173) (lf 1286173)) (lf 35737953558581) (lf 999917878962176150) (lf 62129856929871)) (node (node (lf 2886000675) (lf 3506559) (lf 2886000675) (lf 2886000675)) (lf 69823350956087) (lf 123709890977949) (lf 16712114405))) (node (node (node (lf 9961593105864873607174) (lf 3227913) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204227498147) (lf 14362001425) (lf 129204227498147) (lf 129204227498147)) (lf 127008023109831) (lf 15504023779)) (node (node (lf 118208171548823) (lf 3473719) (lf 118208171548823) (lf 118208171548823)) (node (lf 3691405347) (lf 117660629778496) (lf 3691405347) (lf 3691405347)) (lf 1728595) (lf 1117024664420122792)) (node (node (lf 2214846491) (lf 3424615) (lf 2214846491) (lf 2214846491)) (lf 35737953443865) (lf 136904298930391) (lf 132507192090855)) (node (node (lf 55528357404707) (lf 12214255621) (lf 55528357404707) (lf 55528357404707)) (lf 12819292335) (lf 69825364451407) (lf 17249018073)))) (node (node (node (node (lf 873787397950718084) (lf 1720444884026638398) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56627600613411) (lf 17046683653) (lf 56627600613411) (lf 56627600613411)) (lf 141300197744801) (lf 140202699579599)) (node (node (lf 1204243) (lf 3408153) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 100065759117336) (lf 1433647) (lf 1433647)) (lf 129206509461699) (lf 15369789637)) (node (node (lf 84628054252196339615170568) (lf 3211591) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1387137825643986964) (lf 128657491050586) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 5570600981) (lf 1941613)) (node (node (lf 8191210140627843104918) (lf 3359091) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136902151184553) (lf 121510733439179) (lf 62129856946225))) (node (node (node (lf 1237127) (lf 141304358904001) (lf 1237127) (lf 1237127)) (node (lf 6715398561535624495238) (lf 14362001415) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 15235326147) (lf 12986944728738600517664)) (node (node (lf 1220629) (lf 3162407) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 123156577386536) (lf 12819226791) (lf 12819226791)) (lf 1695823) (lf 13208364209366475784230)) (node (node (lf 1269787) (lf 3473749) (lf 1269787) (lf 1269787)) (node (lf 105015777091751) (lf 131956831289446) (lf 105015777091751) (lf 105015777091751)) (lf 52232641372183) (lf 7315693613)) (node (node (lf 123708011454621) (lf 3375485) (lf 123708011454621) (lf 123708011454621)) (lf 1126004372394033306) (lf 6241869901) (lf 203416228479026))) (node (node (node (lf 1286289) (lf 3260675) (lf 1286289) (lf 1286289)) (node (lf 10920724719606218145800) (lf 17046683655) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 56630687883331) (lf 9445746397716005126304)) (node (node (lf 47830433718291) (lf 3195187) (lf 47830433718291) (lf 47830433718291)) (node (lf 132503030849705) (lf 136351522422836) (lf 132503030849705) (lf 132503030849705)) (lf 14966972615) (lf 16711999657)) (node (node (lf 6241361941) (lf 3375457) (lf 6241361941) (lf 6241361941)) (lf 35737953558569) (lf 1777753) (lf 62129856897071)) (node (node (lf 87650737709102135901454371) (lf 1089543) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69823216672799) (lf 53332690034775) (lf 2039929))) (node (node (node (lf 1302663) (lf 3260685) (lf 1302663) (lf 1302663)) (node (lf 15772016811) (lf 15033171985) (lf 15772016811) (lf 15772016811)) (lf 1712327) (lf 15772475619)) (node (node (lf 6715326495144419672198) (lf 3277119) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1482931) (lf 126456722931776) (lf 1482931) (lf 1482931)) (lf 679955) (lf 13355938164705535475786)) (node (node (lf 2080595991) (lf 3359083) (lf 2080595991) (lf 2080595991)) (lf 106115288719541) (lf 136903762043033) (lf 140203907735783)) (node (node (lf 55528894308389) (lf 14362001413) (lf 55528894308389) (lf 55528894308389)) (lf 17114325151) (lf 105784551419033653416149022) (lf 17114816747))))))
set_option maxRecDepth 524288 in
private def p2398580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bbc37486f50ab6285c50589ef08ba199c12d4be38226157c06d8ce50f8a2f8a672c1131922157c6524c4d93fe044c08880db189a0f5c64dcc9b143d33661908c7199ca203a12dc02700460b4c12d8bc30d7531366268a1f189220dc5078a1719b2009c011822318e1324e64988ca99e327cc2b78a07108631b450b4c4d8abe33bc4f7856f140e210c50b82d3082e241443889cd189933be01480270de21bac36f8a171416283c3ad86671036273443889690d31322e6458c6499db142c5014ceb86ea0dec5fdcbfb13e533a60148027181930de1f88c3699cf27ec1c58cd699cb2db44744ce396da24f266dccdb19ae27ea670c75b19bf199c35a4cdd8cce1aea66dc37719b31bd44f74cd599aa334a66bc3e718ed33565f7821b18e9334e66589f299a317a440e4ccf8052009c01187fd071e0e2c37786dd0dd227bc4fd8a17141e282c169866704c21a644b588c8999b1e444164ccb804e00940118123064232dc44f4cc993ca27743fe87c50f8e155c2ac834f069a067426f8cc7857e022a662c86912c5330e4a0880f10da27225d1cba3139933061c28cbf8fb21ff265ec5ed0c8632ee263881897ff2ffc63ac02700461bd463a4cb98fb20e5c3fe4cb79386239a65ac52d17e213dc5018c038c06155a600cc01004e009460187fc9803009c01287d9180132ce6488cb18ae2286a624c55f189132be237855892d7270c4b54c43804e008c62187fd072e0e7c4f989ef05e2097419a8b85118d32b64db8cab92ce2292653c5710ade329a654c7e30eb630725f9cbf31035329e5038847143531262b78c49140d310e3ec8c4313e532963fe86ef0dba329450b8a0f0eb6206a638c25d05a623346388416994b009c01189cd13a621c443488c711ea097419a89ef05e20e644f94c4d989a207450785dd188d328e3b286be91e323c44e7890497c71f642ab89f30bba2f8c40e4c918dba3242650c7e3193f21a44d848a79376229a64ec5711436326e41c8c998ade281a64bc413192b26c4649c9b31211324650786f5044627ba647cc39103932363e2855699170f442094c89903a134c40d4c878f96155a642c8a1190721a44848412915326f44544c819836207263fc54109a2206263ec761103131ee43889cd103931e6172842484af095c4f74c77860a0d3263ac25d13dd31ae1c287d918d531b60138025064223944738c6d11d131ce41c8a1f1086285c6378c6698e321ac4854c67805200946334c6f927224ec49e8c6d90e2219c43489cd120e271440d84110f3e2032635c5810ff913ce27987b698d326d45db86b698cf13e42964c6585fa0e141a64c6390d62332630c7bf11ca273c4cf4c5f8c2a12842db4c5d8052009461e4c5b8fca31664078c57935e31564e189c098a726bc2de8c5190ce27044074c4f8aee20e4306866108fe156a5f8c029004a2fc2626c84310361d6c50b4c4b96ca183c2ab4c498c1a311e237855a988b177440e4c43804e0094178831d066a31065c288e4987f18c440e4c3d8b9614c261dc86712e930e62ee8556986f0bf41bf834c986b13d43304bf997f20972605cc0b119930ce4e68871135a1f92618c38f181123be43788ee985f0c744738c2d90ce30ae4d787e4985321b44a04c278d3214b4612c96f133a24fa611c31d1282259c4764c21938624ea475cbaf11d5307e3ad87e9183b206c60dc9ad1833273c4e64c178d6a30565f589ac982726c44d989989823185c2ae4c0f8b7a203a606c6670d31302e4ce89b498130c141a74c0791ca0c82602c309060e007a461c9ab1185300e1cb8c01863a27ca5ffc8c917fb219c473832097f32fe4466488787161ff242cc077110e2164454814697f70f044fd4bf990d626d43f44bf788c2150426986b497eb25245f9c9b313a524864d5892097e313ec2964bbb9776239a5f7c2fd070a0d3a5f6c8e517d7273c4b94be982e601a25f3c6670d2d2f9641c85850ff92f8e17889cd13a621c443488e5120a23d418d841302120cda5f0c2a104dd2f7e21584ad092e115c49289bb12292f462708bd097bb0a0438e4bdb8cd21c843804bd98cd21ca437f4bd78cd21ca440686ff17ab26fc5e9c9cf12fd2f46161808a979f20dc4164bcd8d06007a5e5c6690e0d2f2613d83be978f1d4c5944bc584b22f0e4b989cf118d2f061d785b2977f1f4c1da85b0977b25ac5ddc9c3135d2ee607480e717692ede4ce8978976b089c1148b7396e6002a5d9c3ff0c4220d25d8c1530b612ebe435896e975b039419b4bab84460cd25d4c5430a562e9e5d18944974b19fc3ea4ba390e224e25c5c00b04022e2a5d0c30b061a007a5cfc715053a01a25cec2bf03dd2e6e4438b9980ba21ee42c887a972f1d4c35b4b9590a6002a5c9c68509461c6a5c8c6850d0e007a5c7c0cf171b002c5c5c05d10a626ec43c4b89866a2e1e4d68b85939e23c25c0c07709da2e044424b83924a2e064dd893096ff128430d85ac96fb1ccc4064b7b88de15525bcc7c50f862dde2338b75893a112a5b9c07710ae26f44434b71910e01da5b7c80b16db21a44e24b6b933e273c4d64b69887e10ec3894b67871a04ea5b2c50d0a1e007a5b1c0f90ab12d8618287d496bf0d8c3f24b5d86de2b8a5adcae306f22ada5accb5715c60dbc5664b5786ba0d8c5674b55961a159c5934b5196a22d4e2b6856316152d4658a8561165d) (q (ReplayFast.packedGroup 6 0x2704406485590aa2e5265dccbb013a026432f85dd151a157c04d806119ca170453e860715321f844d68871139a20643a8875515221edc351874c99cb33942ba8a7899cb157c672858314c932ee546855f00be16e42ed8cbb152a15d42c18a7914ca339627c8ce514da1f6c542872919a533ae4d7881190ce27044084ce7999629c25b7cb6f127933963f080cd19ab33544db4cdb93923356614852a9977017c65d4cd39022333e63c89c099970fc42124cc9819a0c6a661c695197f2dbc4b64cbb8b02176a62fc8050a16317a65ac0770ee622344ad8992924b26ec4924cb38876116a658c387069525fe04c809d14f22a042bb866088fb155c23e855c8b1f20444df887112fe267c37f858f0f7d329e1f98ca58f0a20ca64ec5830cc1326e4f289dd0f261e440454c9986de1f92649cbbd0fc1323e2b18c669917219c4b0863e98f3219c63ac9af0fc131ce236855898df08c41a74c6d8fa60d32635cc9f0fc1313e305846d0ab53136025813a989708ec1a74c4994261ca45054c43984226ba61fc5b9101d30f60258138985f21c44a28540980f25b443489c516f9300e4058c01983226fa5ffc6e90dba044a5fdc779179d2fd64e2880a97e317a45b24be391d60c825b2c3d71039255e5fa8540929326cc4a448e7974e1502466c9cf128922961cd8cbe8227229450740018002286c6758112914b33a450548a380ee0f84199c88b132223fa089c1130002286c19987e5135e219c49d8c66913b200c41843338226000450d833306ea009c01287e517fa26ba447c027004a0bc4617433397f6000450d837b13fe044c06d802500461f944d789b710ce21b449d88a5024606bc1998a0690cb131465d485d872631e2206c9bb12ad0cce2ba8be284af2574087c07710ca223a000c00101ca27dc06d810f06aa336a087c00101ca27dc08980db021e339c0138025066606bc5038c6b04ae27ca199c0250046048c451886b119a335212bcc9b18cd043e4fb8333140e211c421883913f6285c50f810f04ae27cc63283d118e5095e013802500460c8463688e707a2103443388c9060a0d341a9838f0436095a087c84713f600940118123114221a4484810e866727dc19981af19cd0cce4fb8ce70046009409188a110d224244fb810f9916334a077c50b180500064ff811301b6000408780ef0af60d5466487fd13ee1f641ad89f281df03bc2bb8a070052009464740ef8052009407789fb108e20ec5038a1f0b9614c449d886712c218fc2ee85e3189103be4f289dd00420d841b6837713ee27cc4f78c6517de08cc1188b650ab2155c26f819d011500064ff857b187a27fc08980db004e009400089fb1972310c4f989f705e2217450f80ef06660c744738867119231d242eccb913e6310c4fb82f10052009c012831d11da21b44a08bf10a5a280c27b86170aad03be65c89f3188627dc1788029004a008c60088e511ce23b4438886710da273444f894102462f8c2988c3f140d000661e89ff0226036c01480250046000450f8c4f17fd000606d811313fe30f444e818507a2278c00089db07b20f5c4fb80ef198222644f9885d180e22244388077139a12fc6268c99198227cc1828c4b06a5227644e8a1f189e31bc5034c4f93ca277430685570ab61f2c418882d17a2063c6274c6f804a008c637489d804e009444e8c93140e1f645f189f31937250443688ed0641324e36e86f5199e283c4f789f70446329261ec9ff0af6044c0148025187a27ec4238a07191f172c6618530990727144074c3d822600a40128023187a287c41c8bfe987b30f40c283d113fe044c06d89e30002276c1eb83d913ee03bc1828c6511320d4c4f9885d1112301c03b8871097e31344e68c8d141e312e6258a07035e332a61ec113187a27ec4238845140e320c50b4c85900a1f52641c029004a172c298893d10d2271440587330dd2282a61ec9ff022600a40128023187a15dc5ffcbff140d30f60898025004630f450f8839140e31be0d78c85024530f64ff811301b630f45038843142e31bc5f14c3d805200940118bff835e048c44f8867127630f25f1c029004a32d244ec029004a008c0d78123113a227c4388867139a24ec29885bb1406142c64741138aca044a468c153077d044e0898cb084b721bc468411393fe044c2af80db004e009412d89fb194e32e44f98c4313ee2f8c1998bfe98870e2c6644be38abe044c6538cb31885096e4ff81130222157c06d89e30002276c12d89f717c633044f9856f140e320c50f8c9307a206141ec80ef11320c1442e8353111201dc60384bf189a21c44e68c4b1933283c646c76f1031312e4f289dd004208f411d8c4a990715bc503855f0c1a32346414c938abe33241c789ef192632645074c93804e008c36b8a1705a6105c6498260919726cc4654c998abe320c3e287d70aae282c2ee8ce9103a324660c89689907157c6674be384b627dc4ff81130222036c00089db17c60614077889910ba222464d83d118ca27cc2af89e313b60f6403b8c0710e227346268c831031312e625808a99071d8450b856f1086281a626c5dd0bee31266768556980f009c0128c0697c72f8c64e8a1e97c733c45f7821b004e008c67789ef04ba320c465425b93fe313412d83d107ae287c40188310c1a326212dc55f01b62f8c50f8c911892283c2b78a070c1a) (ReplayFast.packedGroup 6 0x79c1414d1f85e2347a6cec6d90dca2a243338a849b371d6c40c4d998fc61ccc6754d97901e07fc6cac9cb11de0c624e6c9cd132b273c4ca4d938f361c4a6c8cd8516c9363e4058d8d980220626c5c5b918b1362667587e2994332844e24d8798b21f8a6c2c9cd10e225ba6c1c63f1b03203c62a89609aff026404b80f9072204ea6bec7530cde1ad26bdc2f1063535e61788318936315cc4d84d7783fe2f9a6bac44d091935ce2bf88a49ae31c7c34a4d6f8ada1f826b6c56f020535ae066831c9ad31ba437a8a8514d2199c6b3c2230d6d30ee11187bf0d6e30ec4d048f5936623d26b2c9d31ac726cc4bb4d6185021c6a6afc31d0a4a1a626aec0f9071204ea6adc571019a335666a87e69aab026404b835506ea35526acc75b0eaa2a245468d578cfe1c4a6aaca65128b03e409d486b8ae20dec3f2464780be27a407c80fb01ad02de05b805f0bb6180c2ec40b78b7201f403c8a791aaa189c32380b710d6251454a8a750ac630b462d4d5580be176c30385d89a9b0bfc5364d03813602646814d378032006c3444c8b87d620ba49dc94713862682486cc8b127521b631f896510da243420c4bcd945227a43408bcc985b026404b835506f625e609d8a64928b25e453c886b152a02dc2ee85b9185a29944a28a7919cf158c3f049458ac613e404d8099135a26bc4388867128a24ec6a48d3114e20334536837f07ce1092662c09b01320d541b48ce6985b158c04c8097027604d41aa80bf1a6230b449d497980be25e24d8c37b035e1f9431f8cc5136121ae02f886b12f3192c2ed486b94f2025c05b809910d604ec532856509f217742dc805f0ffa1f1c3ec8a6d0bb6176406686071a622a6449c8871128a27346a48d3692df26fc407486b816e29e42ee85b90132025c02f89e919e6192c4bc886b14ca04d406c801b013a025c03e8a2913d21ba422d86dd08f21232473c8e71a6121ae4bc8a6d09f215940668d31127224fc438886b128a25bc6a48a71071e29a46a685409aa707fc1904d4d9a9a354636e8a889a9b117404e80970dd21234542844d03fe30324bcc4f919820e6c1cc8a7114ca29a407285650a8625144a5887110d624e44bc8d4c9a9f0b4c12f4d4d813a025c37486dd150a2a2433382230a521aec2268cf588ba1232679c05f0bb52ea607281af0a862514438895f0c7d25064a0886d11da0c6a081c1af0c7d02de02f85db01b629e427c85dd0b72026404b864b020629b405b8a950ac6150c6a68945017e03344388a65135a33d205bc5b90bba192c0818a6d01b629e427c80b714ca15940668ba8816f29b404c809700be27a405b80f10722036409e40b781b629e427c809d0132025c03c8a2913d229c408282f10032006c05880b5016e04f41aa83a3074229a453a8cf311f221b44a6854908ba1ba422d848c99e701ec0308339066e088c1e883d715122a644018d27077e1e1c14141038132025c03c8a291a9e33cc54a8cc102060e6c09e4cf381b629e427c8099012e01e451485630a8625144388939135a14a4679810319eb33d409e4cf3889a29e42b18d51003603c4532809d012e01f4514848d08f233cc3f34d518132025c03c8a29020204141c1813c9a9f036c53c8079145202fc058810519822a542b18d4d89f22ea26a5c8cd1359352607285429a8f01e451480b90201351649c80e510e225142a14449889212926a1c2ff0fa9350616987a29a5b1ca46964d3f89f214a269ec5df0c7934be54687291a5d34ee3a886b49a731d5440c4d3794e20d3469ac3d1103934ce1c7834e9a6313e42954d2f951a19a42078d2d9a461a5a649cc930d2d34ae5de869696d71efc5b587e69a5308ec3664d25894e16da487c6890fa921be437890e9a431d9435a4d1d8bd22062681c3eb084931e627c85cb16de14aa207ca8d0cd21a2c434855f013a026c03081f11a06219c44f890712ea274463c8a951a4229d46948d1d14d207fc53682ff065202fc2bd874d14f2161c53283771a4a036c0728a71069a0f441fd840f153206bc40d8a810ea21d5454888430f6d103e1bb812304aa103a694cc790ff62a52693c803105d34962af811d035e16045404d2396da33b2690cc79152a34841cf839714d207fc5364d2198f22a54681886712ea07c454686691a3a29a40ff8d1f878229b268ec09b012e09a410d86f10dbe2a445cb8a8896db2db44b64d1b835e0ddc20c4c798abe31e46814d198eca1ada68bc24b0821345627e84ff1719344e1808303003d1cae334872b08aa1a52688ca2513ca023406180cb1719343e1e08a749a1b2fcc47a4d0b8cd21c8434a4857937a215a5cdcb9b00ed342617883369a0f1c1c38084b1092d340e6818a8c9a0b06a41ea84169a0727046764d0181920c6a67fc97310e226b43f04cfd87f620ba677c1f10e3e2f9a43cc87900b932ee2ee85e319dd21a665d8a810b9621a43eb8a950abe333e667880e99f71c8c6754cf586aa1f92434ccbb1502172c5468a850e5233d454a87d914da202c4e28869127a157c2bd858714f2299467cc4f919ef03342954cf5951a2a143948cbb1502172c40589c110ce26bc2af87e099e71b841be8a6899e30dd43f24cef8b5a29f265dccbb0fda2a542af87e1135e219c4e08a8d00c2017c6768a850fb633943918a9110920f3a676c729101932ee65d8581152933964d78b9590ce))) (q (ReplayFast.packedGroup 6 0xbb604d82ec838702640e141c981320722026c03d0099072e04c81ca850f0a1c5f041c5813207125e8c04317a103fe01f80fe820300fc08042458082091211fc041047d041601f810485d7026c1754219805e08620e3c099038d090e0208242848f01041234241808209025c9c8051725116e018845a842f00bc10b4215805e0852109c02f042538864048e20996700c46594e8d8aee1ff4745c7c50aa9214e33386710ce6002c1028853137622e2744c56b1a913a1e3dd82f704061a5a742c3051c653a0e0b985da9d0312842d64e7f88ee1b324e6c9cd103539f625087129cf70b1c3d14e799382274273bc4a10cfe1e243894e758e3a1c4c13c874e933b12842724985933a2612739cce50fc939c6025813c9cdf0c64474c9b311d126064e189809cdb11642254e6b8e8a01a2734c15f101d221644280769ccf18344184e6585620abc19a4e6387be17bc40e4e618bce0cca72fc9c1135d220602e895b11013976391880c9cb734e46008db291b721d442bc857001521ee16a805d10f6236a48cc9ab1231396605f831a922f26f448b4e578b7a202a72ace511a71394e67287e09ca32e544e84e4f85720efa4e0c9c313822df21f1c2270ce61ada199c07706660f8a726c7651031392e2ee85549c93185c41a4e4788ba38fa722c151033d390e65681209c83113471fc4e70919265613583be92e726544b94e3d8f4638ee4068c55132d38e61df8165173d24764dd891c9c6f201438a4e358cce1d6c35b4e33846a0d2a4bbc9b312ee1ada718c23b06a538be4e285d18ba2203a716c5fd10391a863dd86a110352fce5f989769c572eec18c4dd588423752714c5611a7d389e3f18c150d753896194816f01ad388e1f780f5069938864018b24934326843df4cc78082331a70fc78507fa20ba70ec50b0b61386e2018621106123ae0ff88eb1aed386652e808a9c2f06642ae4e158b6216cc22384a69c27199c3348b3c910b26ec44248eb91d60c62708c43b094d24ee3df893b0a81383e41a882d07d62142706ca8910e22a5454282090b72158c3f089af138627044058e0b8e661b64548489b80ee03ac4458991113538262948c25984a1a62703c3fb06a538164a585409c0704246984e01951a37e6394880a99eb0b4c3d3496d813a025c67a4871816e027404c805f0bb637e436e8a89013a025c2dc86571072210c54c8a910dd22a14333873310e2202c22e89c5091a26cc226896d0d2937fe18283529bf31604330493d936624f26f5c8391bd537de5b785289bb31e8440889969ba32db434b4d13936625b2450c9b311411a866fb89d484131a841048a9514f2017c2bb85da99e720ec3fe497f87ae25fa5d0c41311e20cda5c8c2d3082d1a8605b8a7904122a546f2850b0aae036c2aa86a114e2027404c805f0b72176c33088431072211c5488a9914ea0f5c4bf8a6d0fb22e4440d89d1138627046d9880b151a1ccc6e88a8497232a44285806113d228a43a8875b0eaa37c45448a8d08ea20145d08d130e9d25fe178880f06ae37e2350ca7904122a546f2850b016e16e4679862b0aee25fc2ab85551afe210c41c884701f6191c5328a9115321fac53a845d13d228a46ec8a6d070a0bf419488090faa2f345c884450d4207943444dd9819a0db440789c5136623a44bb831b05de20246ec87d49bf71ff4377884e9beb20243ea48718e6621c4670420994f2017c6fd8d8b0bb602dc04e80991bea37941048a910a1602dc32b88490aae29d407c886b14c937f604e809b0e3e1edc3bb86cf1bfa2a326fdcdfb016e027404c805f1bea176a6fec729150937ee5388dfb04122a4402f83630bb6212453a4dfb994230fa6fcc9c511ea0cda47dc91111f52e863ea871309462e826fbcbb70d6937d62ba86609be7299407c8a708e231c441df4df18eb61d54544867f151937be1088268980b27a45148c048413082402f85750bb537b633b8d549bd71e1c4164de78b72333a6dbc50b0fa9355617e87db0fa908266f2850b016e27a451485b90412155c07c80fb14ca355453682fd0ae21f844d789c3138236cc546880517221f543ed8db69aab35546c342099bca142c05b820916f62a22689c9e914521f6c68987d4841329c46f38de50a1602dc2dc855504122a646c380b7013a026402f83630bb629d44208660841329c462c875b08ba026c04b89e914521f8c1aa836706d20d745348a6514da03cc234801f041209a410d86ed0d7a2a144ba8de98e6620426f3cde50a1602dc2ab4dd98cca2f346ec8a889bcb017c2ec4859856221626f1c5410d6a252e5db894a9bc31f846efcc1b103137765448765151935663a88d589bb7359440c4dd98eb61ad26ebc7510e25375620e834a9ba70f441a54dd185fe373e33c8dcd900e1f524cdc99d1335372e03d807d0cf219dc3cc4dc98fc2371e62185289b8b1c846e245158032007428a4dc58cd21a5a6e1c33717720cd2444c88900ed305e60b87e09b8305640a34cc5998a29d26dfcd8b0fc936f61fd88309b770fac418496592ce25926dccdb3151a19e46dbca851b6b1ccc4094db38e46202a6d8c01b02a634925eacbd50e0136be39986949b5b13dc3ea4dab98e20c626d4c83b013602641f8838b0849219e43389c1187d369e1b18c5a9b4b018402f83ce9b470e0c1e7487192e621c44df880a9b432a343bc87b69b3f) (q (ReplayFast.packedGroup 6 0x3cd62f48f129e6713f427f8856987323cc4e88337103a036c61c4f31819e031c43c887d10aa21dc10f804704b93cbe27c8b169e5b22444b486969e5715fc76d4caf81f215f46574f29821e248c2324f27811e024c1304f25854e0abc12c4f238fca26bc6108cd50a623bec22a88789e4313fc0638cd4889f13f422785289d970cdc7328ecb01d93c7e22686aa9e3b219431e4f1b8ada1f925fdca7114ca2fec53c4edd93f227b42c38edc9e331d6c57f4f1795522c34781c3a11e053c56275864084ef1a1c13b8e369e2713e42a14f1189f222ba787c0cf06353c3600b801300813c2e38084b10e0d1cd639a84eb0f413be60ff86671aee1dc477c4f0983fe1a6a783c4db1c213c1614c82129e0715fc3fe4f0196521d6c5964eff8b9a17245cc4efd863a147e3dc851f0d31308e0668c2319ed3bee27e84ff10a933de2b78cf68a13142442d4ef98d322dc425d8b989def2a1c5278b9a9deb03e42ab4ef38442087c5b94ef1910a2452777cddf0fc53bb616984109dd703e41a64ee9923a2452773c2231a313b96012802706393b4e2b084f913a6275c49e89491da622ba617cc2f13593b8e2dd852a9dc321bc4ec4edf8cde1d9448989d110313b763fe838b07222a8276dc3910ff93b6625e88789daf025404886429dab2c9c58685df163529f653e8017002600544aa4ed392ca1504766863c9da3115c005891a9d9b10cc261852b0a52031c2598ecc9d9f114c2324ec38cce19b47614ecd88ae245448e88550ce61192765c89911113b2618382409d8f244c4e84ec590c622d2761c03b0992119400589229d83172475fc4550a513af656985df15a13aee28085429d733ae41bc836f15693ae655c8373159d3ade75b836706e62b3275bcab506ba2ada759ceb31d6a2c642f98b0a9d6b178c2f48b089d672cc458b85df16493ac659785bd16453abe30f8621002d3ab674b84450ab13aae1408e309d5313ac2748b9a9d4f26944d58967135226845af8ea598ae33b2751cea3156e0df454f4ea386d20d9c54d4ea1832e055274fc07d00f2189274ec2bd058207ba74dc2390d993a661408e6b0e293a5e021803f0ab13a5626f84789a3319bc68c4e93965616f458f4e8d9d1a3a465a4872916753a3e3a986fe9d1b2d2463c8b3a9d0f384c71cc7290d2936c64d0896718f319a434a4a5194a22d143948b36978f00bc016832886031a1c18087d494c3066c0804a5d8336041252ccbc71655295652a8ab706c22a6a52ac37706be2a7a528c7230e662cd2526cb270b7a2c6a524c4a50e3929163428687003d290607d834c947b269c2b389b2947325542de89a6946b2b54568856715bd28c602180410d9914f629e833893c3078c4f04a2d953a0e445664a2986520a6410a4a2783fe0c62502c4a308950a5638982950e392786148821291e323c420849dd83fa2f9a4e7c2f11d0d270e2b08c78937b20e474649bb901236c200fca19003d26ce50089b2935727f44d549a993f226a24d3ca09134d269650e89a4934728844d149a1942a26824cfc9f5133d26464f68990931328444c44967941a259a4adc9f112b525565028954811727a4045495393d2254a4a8c9e712a100f6015803c8067277c01949038042240a026c02b0099011e04780468093023c0244047806a011a024c0350091022e4f0808a802f005c0454015802a022a009c0130115007e52c801e9367290400f49ab947a007a4d4ca39003d269e524801e934b297400f49a394c2007a4d0ca55003d267e51a801e932328b400f498994a2007a4b3ca4d003d256e518801e92ab291400f49539452007a4a8ca27003d0206040801e80ff01fc00f40438086007a020c041003d00f601e801e806700cc00f490393ba007a041c083003d00fe01f801e80bb240c02e400b9206002a03bc95b00ed21864ad8860925b256c496487f932221fa431c99110c5217e4c8885e92572644495485b9356216a45dc9ab117522664d58898912b26ac44a4877935621da445c9bd111525364de8988924f26f449348d5937a2352469c9bb11a522fe4dd88be915f26cc457491393862682488c9c312a522464e7889083bf273c0ef48e3939e25420b0c91102c102be48880ae886f259c21b48e192ce255246fc96712991efe4d487be916f269c3df48af93461efa448c99f0f7d22364d287be886f244c21b42fb91c20bea445c8df05f5220e47182fa83bf22dc0ef4161915e0582057c891015d01de446807690ff222c03b405d9106017243ec87d00b9218e43f805c8017218c005486190c2002a42fc85f0015216e42d800a97bb1a1c4038bdc9c63201c71c4bb9806e2ee25dac0391769356e1ba8d5a9b63144c6d84853804e214a713c6671c4d328e3378ca29c470c1c7184deb8712388a6bfc7ff1bd5329e41f8ca6911f0d744474c998ace3262076c03701d90b6604982d885af024c16b42db81260b6a0d8c091036106d604881b4836702440d942d581260b52101c0270405081e0138206840b009c10240eb806e03aa116c039045908ae01c822a88c700ec23144658076119222bc02908ad2f7e0148bde89db02542764b7f900a2dfa023c023008d13be04a84ee8093008c02440d1804a03425dfc7cd177d2fee2bf8d7e97c31ffc5fd4479808611e25d9c8031765035e01680d681b300b406c42e981360ba2173c09b05cd) (ReplayFast.packedGroup 6 0x26cc50484f5027a399c306848d03722f4441650898022003c0068ffb134a0dbc1778fe113da415c008800f001a3fec4d282ef005a00ac1eb8ba10abe1f944d689b9170a21bc19b8413210f036c842c1a102652e86016802b027a04e40d080db1741420e7ef8a00a07f1e143c1808a9ff73fec81f50818b62255283fc57720fb211c65c507b8cd619b442a507987461ff27fdc2ef0022003c0068ffb0dd21bd436e86ef141a256c4c4801f0e6623aa839cfff0e66203450889c50dbe407c4ad506785a641363ad8e3c9ff7419c1aa904d0f8e0044007800d0ffa41cc4f6907713f20d5c1ac89ab13e23fec42286eb0dbe2884836801ea0e70dc483989f10dd6283283bc02d00563d32839c011001e00341b68371135627c441d88450dbe2884835d06b003d419e8268011001e00342bf9067132141a62e58a08a09b1ba45069053001e003400882ff133e41344c880cd20d20bbc3999071863623a4817504d801e0034008904d0f9a00b4015858520e20e4483986ef003e41dc0d0813514ba04140cc88310dd21b748368a20a0ef41c4007800d00220bfc4cf83a113fa0e8c4ad906905de0b4c20c890911d20c640ff86e9141941d638f880ca0e71fe4838d04d0b0a0034016802b027a04e40dc8305020941be2e98b8ca0d340fc1aa800d001e004482687c7005a00ac83489ed17ca161409e8a210ffa070442189fd003e0dac4f886eb0dbe41b6506906b9ffe2622834c00d001e0044833c35b20ad41961cd89eca0c704f409c818d038d4186008800f001a1b4436b86df141a007c7e5895aa0bf15840d7890d19f141764d482fd13e9416e111895aa0b30fac41d8830a0af0c144d450558e66007a829c6ef14314146067904f88aa114c5c6504d941228042e584f905de203c4e288af0dd22834333904b8dba2842824c71f0e661aac5065047912226fa822c991174f158427c8d49174e33da821c02d005606dc07a8132a083161c09a503f85fe27d20e5c1cb0386193c81ec18f106140ee0c881c6a0730df43f250378e7e204a81ac74700d140ce2a2894b0d7540c622f846116e53ed627c85651f6940be4e2880ca05b16e4409502b83fe2b2a814c293077d409e17888eaa04b1e84811cc130fc50aa615481d704dd408616987a4a03f0dac0ff9012a03b19a43aa86952037350480cc96b132d3f2e3348fcb1b89405e0d58418a02b0cdc7f783d51109404e68988e90d2e40463dd8318a01f06440e1500d9502005400989a697d31f143e08be90b61402e33682f3115d2e2e0fc8b8aa0131cfc40650078cda0bcc4894fff8e66199c3ad8fff0d6a40165ca89749fff1ccc71d8ffea0070e141a55001807640027ffc75b1cf22064267803b10363ffc0c486670e663f243d08885021e24c449190030d2a2ebc4e3880b096a18bc2765003899e10a425984630bd213b2800cb991fe53ffe3ad8733055a0a9471a89730f453ff630f879110693fee41d8f029ff321047334ff7832603fa7fac6810d0626827f9c4cf1fe306245b84fef866e0ab419c4b978cde2e5a7f6c015002e00fa7f5c1c102793fa62fb8c8c9fcf17cc5864fe589f6164a171c2e30f6d3f8e16c82589fc315c40668cf117772eec18d4fdf8ac63c4a0eac1d504093f76066811e9fb7211c4434fd98e661e827ebc9bf11c61642605cc0b04bd3f5629688b7985222da664c36d1991095e12b85fe9b8b07fc6e24fd3926213b27e8c60f0c163c327e7cd0b192234e27e6c4e70cc13f2e5d7888c9f93025404987a49f8f026404e82090cbd3f0e3b1881a9e4f3c9c0ff8a82816f3f0c04c809d016e198a6aec1c10af235727e2c66911213f0e04c809d0cc13f0601d80370a893efe3aa881a9f7b21cc0234fbb8cde244a7dcc05d126d3ede1b9836b16093ed6066852c96f715d45bd4fb38d6a1ee42a04f77860e3dda7d8c73b1019380e4a4893d1c063c4a7d7c44d1c513d9649e894912ca34c47b28f129f5b0a3c4064fab86ee06bc20b4f6987de3da27d4c50b1f4f15f477a4fa58ce6087c35b4fa390ee21f27d0c4eb09761e827cfc66716853e76152825e9f3723a418d4f998e721e827cbc5030a810b3e167873b0f453e5604a8ea89f271cf47c8c73f17313e3e09c813b02d2071a7c6c4f90a813e2e48f84629f1315ec5bd495f91c6257a7c3c667115d3df67be85ac9f0b144c18487d49f072d1c3348b389d8b18fc31e8179036213ac7624f8189be18927bfc6870fa93df60cb85b49ef706c443f88b49ef308f43664f77846e0d2a636c0f918da3bd27bac66d0cd612f45c64f73897a2e627b8c9b5176e1af27b7c55f0ada2d445588f6d8a163bd27b5c73f13b93da61f68f6794da004c00b8015133d3d96084863e9ec7159c58b4f6187123baa7afcc0110393d7600a895a9eb700544d24f598ae633c2447c88f13ed3d5e4e48f5592ca18fa055c5470a8202ac0754f5396da20327a8c0a10a0a150a7a7c7651681000601280230002047a7a6c0f902713d2e0f98b8c814f141405385429e9305ec31f4f4789fe031c2954f45976e223263fc5fb18fd255e2fd895719193c762f68f1c889f22142278b709e8719fc3664f4188aa2e6a79fcadd0eb62b6279ecadb0eaa2b7279dc1af153903162b6888516e23bfc7998cd50a5211542298879018a215a79cc0cb0186113e43c844f10ad3cde336866b10ad)))) (q (q (ReplayFast.packedGroup 6 0xcce4f389df1fde0ccc19b4e618022003c0068ffb134a0d7417883f502ea205420389e713be15ac0728fef066e3d6441888410fca28244d688cd1cc235227acc5dd0c263a2450488df136e3d627fdc3f50022003c006883b10621774309861d0c42066c0c88a091402416c4c885691a92253c47d8ffb0fb2267c51c8ba69ff70394008800f001a3fec4cf82f106b60ce485a800f001a00447fd899f05e2088c508878720c2285282dc02d00560e840994ffb868a00b4017905a9cf70044007800d215a0adc27b83f500c60044007800d09f613e47fd895513663fe42ed8cff82a216c215bc75113f233fc04487850f1e1e4c15b8e7b002200340078989094e3fec8574e7b942a39ec3e190b3002200340078989216e43063748a1ca16f19bc85f87e3215322444d64e7b802200340078989142a42cc3378065006200bc3a586ab0fb61f5c489899f134a26bc1ae87e2856f27e467f878507e61e4c15b82c100221e3c04484a7142a200c73d90b30ea22834008800d001e262400f89f9215242dc50e50a78ae2264273dca0d00220034007801f09ee39ec7fdc011001e003427d84f91ff531a6111836718d21f8a73dc02b0022003c006802f1062210441d89a5216236641aa8367214d33fe3a889f90022003c006808b0f06138c27084dd09ae1e443c689891cf642bc008800f001a007c4c48a150ea242cc67f50bf868a0d541ae90a5978e27d267fc66f0022003c0068cff143a1bac852505b872e0ca267fc0310056416c24686b70abe33fa85ec6ed13e142be4fc8a150cde0044007800d003e13dc85790bd108242c46d989c51ac6416c35b50bda15e36ea73dc08b09c639ec50e90bb907642e64018dbaa16f30ec85ac6f513e139ee045878d142a0044007800d0f06007c50687210f2226244fc824709ba138c3a883eb1cf627e485490b385e242aa73dc02b005e13dc8578831108242c46cc880b06aa0d9c4e389f1133639ec13450b18022003c00685b90b5a28e2857c011001e0034856c80109f62552855c3c113e942a6390866f005600bc4578891187626644d689f10f461f8c163835504d1429e13489f0a14b256c61dc7530cde30ea754c9e713be00840d681a91d51420e06d80f92105428e4378410a14312cc25a8d3ea13f104c0ae815b1a6142761688410a13704cc4f64ffb9366185c4aa4345801a0044007830513f20bfc4cf8ffb134a0d741a250998c0e20c2848c7930115423611983ed06a1417667587e4a0b70044007800d0da61bb482d89888d1b031c18d43458d1a26bc62a880d0022003c0068345003e1f1c3e89049806200bc8244345a13226e443789ad170a30644d78cb718aa0d148488a09109227f482e908d14420044007800d05de279c4ef802105fe0c144cf89f9101e20341eb8337066a0c64209815d0ba6206c6448179055e0a3c5cd5099868a4244504884913fa1a3482ec011001e00347fd89a506de0d8c82e50918022003c0068ffb134a424484bc7e1212b172c62c509387ba399440d50918022003c0068ffb0ada2692846d091135e315484650918022003c0068ffb134a0d1441f89fd060a27e41b1883d1e362822846c345107a415e5048f238b96203a1cac27f0e290d1618282ff072a0d147fd86f3074d04460d080db005a00ac2af8111026a27b2680c3d706691a36008800f001a3fec3f189a48a3714fc2ae89b2872b415c1a283550022003c0068ffb134a0bbc3e387d113ce277c0188021005e1f944d789ad1842315465b90910d5628341ca89f107260e744cf899120120334680831d211a07e42e98f22872b2834008800f001a3fec4d283550fca26b44d78cb718420bbc28d8891207a39cc2ea85d30cda19ac1aa82ef13ce277c010873f0d1e1a3443c83190a5a21544fa80c3072a27b281ecc55207a202a28dc011001e00347fd89a50fca26bc62a896b101e1ee44f389df0042174c2ea851b0d2a1a6439f81f51a294246008800f001a3fec4d28355211f1c7c739508d86aa279c4ef8011001e00840068393073a267c4c89009019a21e418e81f91df62244348852ca113149c18e50578022003c0068ffb134a00c4016802b0abe15c42b1856d13da26cc50484f5091a070409a85530cc140f661089130d1a14a21a3c36f18b50d16008800f001a3fec4d282ff133e0d141ae9056868b1bcc007800d00220bfc4cf8345068e26bc65b8c5505de1f1c3e88031005e256c18c81ff141a34ae83a86aa868f0044007800d1ff626943f18011001e00347fd89a5005a00ac017837306ba0dd44f889a913da0b9413483470fc2157c09c4ba183fe27a669587e28c9f184c0454345801e003400882ff133e27f47fd89a506de0bbc1a28fe113210d16007800d00220bfc4cf89fd211228844f48ffb134a0dbc3e68063005a00ac5d08345136615e43278133207640f40e3464f8f9a153407b903f10590d165d089fd0022003c0068ffb134a1f341778063005a00ac3f289ad13722e14466886f0c9e04cc06d8fdf0bba20c41e88345066e27e2327c7cd0342104c1e888310c9e40ea5d0c9fd0022003c0068ffb134a1f34031802d005604f409c818d01b6071c5d08a01020a1f941a289ad10622334845c5dd1fbd2e863e682ef1cce41dc1e88ba113f127a6008800f001a3fec4d287cd13d200c4016802b0abe15c42b1856d13da) (q (ReplayFast.packedGroup 6 0x21bc3f18411143a0b4c1cc89f0986b0adc4fe89f9022228841eb8bc72206203c4e289bf1396327c60c886f0fc620742098a1d0bba06844218c34a20743044fa8345005a00bc19482b713fa27e40888a2107ae00340078011178e16e42e0895521fe28741cc839b10861b5c4ad89911312088c88185dd0c062d9450089d301ca23d419d510389ea196287fc9f90ba6175415b89fd022228841eb8bc713ce277c01087e3135e26b44dc8c55183221bc406881b191220742098411054e05f41468b9a822300340078011218227d45e382b700c6200c87f85b90b961704504811112aa181c88589a50fc626e44379103221a2864750c83d1d414436006800f002243044fa90ff0b72172c50481110b8225545e38063056e181c88589a50fc626e44379103101a445439987db1419442e4018839114a442a881c011218227d4406871f0c0e200c5e382b713fa00c40179103082628340d087db0d56196c3e786790b5a13542535103978e0adc4fe880d08261ccc0d08a19107a197287fd119101e04465048bc7218227d415b89fd13f20044007800d138a272c49e88f5193e21bc3f18a1d1072443445290ff13220cec20980db01ca04440849102a2330034008800f10062f1c86089f5056e27f41a2802d005e203c4e289c91396327c4b2886f0fc628743ec832907320e6c4ad89911a3606bc2b782d3082618fc50c83d10bba20dc41851178b521c62887c8030022003c006910f1b6a20d42dc85c10f1a1e3c4aa8cff01154456008800f001a4454824c7230e6641244d0867914194456008800f001a4434889c9a5178e444667287e2a21f0044007800d0c0e441a886c9f9056e27f41eb8a21100620e4750464f8c22193a885c65d1062063c0e151098aca35225e3d0c113ea0adc4fe89f9068a0d541b18bc70fb2287208cc9e713be008435d86b709a22dc45cc8455181a1a540fa84bd1e6614a408c852ea20f2554882c5c1101d440e504800d0022003c4d9910101de2552880c4fb0b8214aa87fd0c113ea0adc4fe89f9068a00b4008800f001a00bc3ec83290732256c208822305a6284436b8a18a1fb1acc2a050fb83f60c6287cc1cf063143de18c828b082102be06380aea1eb20c441a877f10a143ce13f83bea1e3133c35a50918f224242877cc51120d43b615c8714a1d709fc38e4ea1868a018c00683d1106220bc30886130c0e3a82874c27f07fa0efa873c5b90cb943961eb82f106ae274c4ec88e911ea21bc18c8d170669438e178835707aa03a419b4f4b83f63d2a870c83d1059325e64b87e4a1bf19ac42d4f7593ce277c0108d3f0d363dd434c50dd88a6216a86dc57501dd436640e8c8904ad435e42b8ff2a1ab019403183cea1a303342e58c7198e20c6a750cea101160af41df50c1856e0194031830f079d25060668565128233e2836cdb520a5351627d856519f217cc6a2504b8dd234ac506451b8dba41aa15bc2b7141a146c8604feb8b0a3faa15bc51b143a0adc5108d2ba0963ffc829451ba15627e415b8a210022003c006906d12b643245068d2b0f8a0d7417887e3136a26b45db8c19170a43444c482230672146c3ad90d38dca286228dc0db0022003c00688190d7a177422e851aa1a327e4008800f001a41b44ad90c90da62832867cc5520e91dae3b58884a19b21942764d2b86ba00c401787e3135e31548668a110cee34aa866c35d0fc626d45db89af18aa00c4008800f001a00bc1118d19134219e469550cb90e6033402350c983fe38ae1ae82f11c561f8a1efc3df066e061c40e50c78e7a3c24862c4b91015430e0518146a0db0adc8368a2081c30f7c0708336a0db0044007800d0de6007c37086ed20d942fe1ce8a5ca1631f9482dcd4b0a894116333893a9fd70e8452e4f498ba6202a620cc4106352976016802b1fd50ade1f5800d001e00447a485dd056e27e482d87c1105e210441d8a09134a42c430b8a0114ba411285bc7331ce542ce2158496a08b00b40158011001e00342e5842308420f040999045133d42c6504800d001e004451c8011001e00341e0899f215f0d7484dc80f138a418664f8f1aa0b700340078011056e27e482d89a5217e42bc42087e3135e31548308f49001a003c00889f9056e416c4d290bf215e2104504883f003e1f8c85884f7135a23342ee802d0056185c5008a5d1d12108c210909aa1631f8c4d78c55068a0044007800d0b9636cc4d08dcf1b6a2832857c2b71a4d42b647d8338a0b720ec6934f49856e3d227fdc7cb10593d261f58e7b900620d2387c5eb1e910cce0748542856f42ac4fc8011001e003415b8e7b10063fec4d283f5010e0d7419989b31ff21884418883f003e1f8c4d78c5520b61c3c830ca39101d1c3e1a2850b02a21c3c2db505b8022003c0068a15094e36cc51c850b21610cce4fc82b71cf6200c1994f598c3a20c2730c1510b661c3e38783be9c8b0fd473043338a660044007800d1ff626941ae83f5066623ec4dc8e451cc3210430988309c8b0044007800d147a1f92199c5330022003c0068ffb134a0d741fa8e6113da0ccc41886130c3a28f40068011001e28e462d4333836e14cc1ae83f5102a0044007800d1082208c5048a3d0fca26bc4d68911119a0ccc2a180db033e04fc0a889551472164a199c1b706ba0bc40ba84070022003c00685df0bce255419980db1c89) (ReplayFast.packedGroup 6 0x32ac7d8811d223217542e585d310fa2e6445d88b3223606d42038fe11db2447619082f30492081288dc17b02fa207288cc69d0022003c00687d7134a42f406e834506960d542b88c5aa2271a7485e80dd068a0d2c1aa83530022003c00687d7134a1f6c4cf87e3135e308462a911301f2264406685712202255430b8c3f1cc31a7485e87c1106a1f1400885ad09ba398425351138022003c006869d0fae2694372801f217a03741a2834b06aa1f8c4d688cd136a266c4d78c2106a6036c3e080310056280427c856321623c4c22e85dd106a1d448408101071204bc1c689fd091a256c2739020a1030044007800d0d3a1f5c4d285630fb6267c3e287c101ba03d40c98991019a33e488085b921010bae15a82eaa17b0f44008800f001a037485e83e7135542f6008800f001a1a743eb89a50dca007c3ed899f06de1f8c4dc886f08220b4c85e510f906a1ea441850f987ce0372869c0cd220143061c48c34a17f03e42bc80eea093158c3f24b81838619823a5c2bf04811c960d786e3819a047234ec00f001a00443928a1d01ba0d140328031005e1a7451086e3003e412437586d112b626243ad8bc713560e2c1f3834b0436090404482c105724014355874b1702373c38e83bf0b561292802c665200a1ada371c7250dc6287234ec725143a1a743718a188d3b4094008800d001e1c9450e879d0da22624375895b209203741a28031005e1a7435587c90cf228543a98bc713560e2c41d834b105e42961608240978f0b4c71e469d8da21bac06e834500ca003434e874b0ffe1f545e3834b06a60e443fc88310a9e29825e3c7ff0022003c120808905820ae441a8bc70e393aa6208880d1d4331544834bc78b4a1292392c031005e1c9450886770d561c7c008800f001a1bb44ad8ea122212e0603288070e951c9e10d83528e4b0044007800d0dda256c7508031005e2f1c4fe86e5003e0b4c3f189b51372266c5db886f214a1c7c35586650cf228543a987250e4e1e9435a86b7098608844f389df08321044754817b17014296008800f001a1bb44ad8ea10fc626e443789b513362f1c4fe86e5003e0b4c06e832b13ce277c3d1841908221d6c3ae875f02f621fc47fc8ff07c941a617a8912a0cb09041a9502587f6037276cc0dd068a0d2c1a980f9075138fe1fd8a20978f2f1c86949f9907e27e25e3d0651c7e2f1c2b68a089c7f4194008800f001a1bb44ad8ea11db2267c3f189b5176e266c4d78cb718aa00c40178e3f0d7a1ad433287bb0d561c7c3d1824b1016148c18e4e3fa0ca409422e855f006200ac71f50658022003c00686ed12b63a8483250258022003c00686ed12b63a8482490249db303741a2802d005e0dfc1944ea1868a0d541b990a49d1306244514c3581f2335a5e3c0dd0022003c00687510ea61d6c4d08a2110821ffc4fcc3f1105d0ade2af8011001e00345008a3d0ad642fc4f64111855a044210ec1d921f10446151841081bb443c50c80dd141a044437389f082230044006800f043a262475089f9186a2694088855f178e0adc4fe89e713be00843f489b5135a26e45db8b8510de104420982cd0592088c19a87bb06761aec35b8179222641a4268815d097a2e6a10ec0dd141a443c3678a1881bb443c50c86f3056e27f45e38ea10022003c0068c35134a04442af87e5137221bc209911b140226b45c280dd082241a414689b712ca23344d78c2113ce277c010895b0592446474489ed0b0628240d4821d111221f42f384b7097a18f210ec011001e003461a89a513f204442af8bc70fca26bc61089ad170a233415b89fd1d4226e4437841320d2104414680dd223628044ad82c922323a2427c89b518c643044ef802110ee225402380d10a5a1a4c229825d043a216a744c4f91d4227e4008800f001a30d44d281110abe2f1c15b89fd13ce277c01080e5034a3a2419d8545099e08744428ed9089d446e08882b713fa0044007800d0afa15d44c881af1411037675089f90022003c0068111178e0be419b80dd01ce27b42be89b2a2330044007800d186a2694088855f178e1f944dc886f135e308475082b713fa06b484f8a090aea26ca88ac2f909fe244a834c011001e003483451138022003c0068c35134a04442af8bc718b526c60d789b10c8a1314277510f8022003c0068c35134a04442af8bc7218227d48878a0d0fb64192887c00d001e00443999069986a444a753c0a117193a867538a190022003c0068c35134a0adc4fe89f90222157c5af89af18aa0f5c5108803101e3a848345095a12a2d7a881cc551e453a9e008800f001a30d44d282b713fa27e4088855f218227d45af89af18aa0f5c51083d122061f143ed8a0d1d4e4436887910ba0d236d2881c011001e003461a89a50222157c5e39065a09239ca730c803068a1e343c78e6101154126008800f001a412261ac111068a00b401790c113ea1f643fd8328822343044fa89f9178e0adc4fe8345005a00bc0888a2107ae30d45049103065241a440789c51396327c43787e3082628740d79064a20730d4504800d001e004486089f5178e1f644d290ffa12a1f8a61ac00d001e004486089f5178e30d43ec89a50fc626bc62a90ff101d30d6006800f002243044fa8345005a00bc1948c35003e440c824880ca2070adc4fe89f9022228841eb8bc7218227d44e289cb193e))) (q (q (ReplayFast.packedGroup 6 0x3c006802f06521f0c3e087c5101e39cc67685c10e3e26844aa912321da0d2c1f683ef011543b6876824085b306d45068c63175e279c01081ff218e40242e882591102237416c82a7054a206a876c2c121d944ae2e58528a227063421250cb8eca206a85ec9df00420bd41798854a10f139c39987a6a107086c713506381ba0fe41fb808aa0971174713472581ba0044007800d01b603e43928990a04b06bc08e4a158e522852175c011001e003481289a5036a28344fe8265068a00b401787e9135e26d44d68c55176e306417589f506521f0c67689a120962034407871f0e661cfc2e585c10baa2864504895520c628840da8a0d13ce00440078021001a1bcc36c89890cce420c71b875110361ad440c83d92001420e06e8345001e0eb413f82410695418e41e864ea0971cf47a442eb84ca0044007800d204a26943f489b518c626bc65b896b05d6286485e8f31836a28344ef8011001e008400681ff0db226246bb8c0d08aa114c6ae82f505e621541908e61836a2834229845503fe279c4ef8021019a432c798828d04c135760da8a0d03fe279c4ef8021063a43ec0668f3085d70994008800f001a40944d287e9135a23344da8c63135e25ac0da8a0d13fa03741a2879d05d6256c37b81ff05a6371412c89a1043619fc1a583f907ee022c3c4911285d71e741328011001e003481289a50fd226b446689b5176e03741a28e6113120bac6ae8e35069538fe2c1848c9c6b06d4506866701ba0044007800d043608cc35b8e350ea21d4c51089a10ffe20d42ee819b2106022c30f8a6085d70044006800f0f3a39844c489b5176e06d450680dd00ca00ac01782eb04d2086c71a8e3e9cc303741a28065005600bc7305025a04a2824831904b144141ce0da8a0d0022003c0069072a0c720e4327c0dd068a0fec4018d27069620c4160864ea04b18ac81289ed0b0e418a812d0871442003c006801120ae267c06e89fd04ca0d1406681af204a0d3406d811d113e3084894c5cb2251418e031802d0056418a843c00f001a004482b899f04ca172c40789c5139224f44a48965210e26cc76e8991225343443de8cf6a10f00b401585e919f23cd431f908713d943e61fd8d26a14b0f6c5cd4feb8be620724dec2650fd11a7628085df0a85099634e89c51292327c3f08a1d04ca26f47f590b4937b43e44de4edd9dba0372132c00f001a00441aa869d138a327c3f08a1d20ae267c06e8d63036a28341a2899106e20db44f889ab0dbe1bc41328989003e288471a821b07ce0d2a76ec57f20ed26f6007800d00220d5482b899f01ba018c016802b13fa0dac4f8912b00ca00ac01782690de20baa132c0dd06aa0d141f8834b069a20ec007800d0022415c4cf806313220dc44f8823304ca10940c68101038a022c30f89bd09c220ca34ec00f001a00441aa869d143a415c4cf912914423b74821c99106e242d276ec0dd06aa0d140078011001a44b44d583f1069620ec195810720861bd4848882f0f823b72848c00f21224292896c00f001a00441aa9057225a267a898c5cb1a7d44be4fe912d86d642d2895c349026604e40c78585038d44a634e904b1439449e37a8a1ca24b3ffc00f51198f8220c27f5c355068a03741a680db001e00340089057133e0dac1b889ab13da3fac07c8a0914023cd4510883b1e260044007800d0bba177c418880112a9415e1a2802d005e1f64194469d8d3a415a6aec0dd068a0d3234ec3550022003c0068d5d22321a744d5511994320de485ec6f313e142ae07c85790ab135761aa80dd068a0044007800d0f3a357450890bd223238cc4ad8373215544663ce90f92179444e06e8345069e1b3406d845d08ee2804886c4f90a8942f61aa80dd068a0194015802f13fa0de44f88e61846a38cc17582689abb06d4506835501ba0d140168011001e00340178d5d13fa0dbc4fa83290f8a33b47ff89a114420fec8864d5d86aa0044007800d0d3b35744c88375215506d606e83450022003c006869d0fb61f5c4cf89a5217a06d41aa836f06e60dd41a689ab13e227b407c8a01056e1f844d789ad18aa23347309083144217a45048d5d8b0629720dac011001e003434e87d7134a037401581b50ae215b42b189ed141226cc6ae911313f906d6008800f001a1a743eb89a50fca26bc62a9107001e0034008869d0f861f043e287d7134a06d43f289af18aa4464891c4a10fca26bc62a880f1ce616e438f91218b5a447e2718712a2330044007800d0dca007c72e8a14836b1a74008800f001a1f5c4d286e5003e1f944d78c55223228847d889ad183226d45db81b5043603744f389df0042203c2ea85d31732447c045829f047a26243ad8c1f0d7a3fcc40c511f801a0044007869d0b8225542e58a090b721f143e0860919fd44660078011001a1a743eb89a50fca26bc62a8e619cc2203a889c69d0fb6019403190e7880e0f3a840c78d0c3620d2730c00d001e00442dc85cb0b8228244aa86071cc106d685e8011001e003434e87d7134a1b9406e834506a60d2c06d8355222628840da8a010ac641244d789ad184231544668f130bba17a48408a0902020e24097812b1096439c40741b5801a003c008869d2226288485e80dd068a0d2c1aa835301b61f5c4d286e5003e1f6c4cf868b13ce008407c8991019a15c43f289af135a26dc62a8cb71832) (ReplayFast.packedGroup 6 0xb643ad8a19068a1bbc50e4345836a2834008800f001a256c1a2899f03fe199c13287e117421c9e4d789b512d632dc6318c0d0e4b445c25d84531cc242f46ae4345805e0374008800f001a0e1484b89a485b313cc510802f01ba0044007800d05b217741a283851bc226921a2c2e705b2185483180630c5611f481d826501ba00b4015872501f215f409a42d985ce142c06e802f05b2418c1a0846d0ab90b662798a2101ba06d45068011001e00344ad847d13fa199c356802f04ca0d144f389df00421c9c044824106a6036c07c89910e4a06bc1c289a50fc226d44d689b713722edc60c8cab10de1adc35a881b103204841108ff304a60b6480b8f928e4f1ab471a84f314420b9c06e81b5141a0044007800d12b611f44fe8667005e09941a289e713be0084045829f0e4e264439281af070a26943f089b5135a26dc4dc8bb7183232ac43786b70d6a206c40c821b1fe60d4c16c80db0e7e1cf40908b9904a6405a393cfa901b91c96007800d0022267c06e81b5141a256c4fe8667068a26440669117113e25d439287270d6d1fd671a88090a1606d41a28011001e242c3bd84e10d1215542ae87d5025e1fd419283a8921720240da834500ca018c008800f01161df434487d511db0c941e744f385ce202406e8011001e00344ad847d13fa1ab4132834507f6185c71a8831106a1d4481f9091003e0d4c07c899111da282427981b5141a242c4cd87331a8123b623e89fd036a2834008800f001a20e44d287e10e6626d44cd8d4089e70044007800d12b606bc68d841305a60f4450c8e35207e20d2173c00d0022003c4aa81b5141a256c23e8667005e099406e806511da0f441fd906307ee288425f82e721a6267c0ff84f317ce2e844b88a1d11de3b62279c00f001a00444cf895b005e099406e871f1e620e444c880cd222e274440e881b0bc61d443ad8a091432210c2795117836a28340ff8bfc9e63003c0068011133e256c13289a50fc2307c4d789b5143225ac65b8c631e61434e01781b5141a03744f389df0022003c010800d070a26943f089af135a315460c881d103617e43b8888505b21cfc39e8879142b171c40748ed801a018c3568e3502aa00440078955005e099406e9117133e28544768cb7185226bc3f48a1d0722434c4c85117801a00440078955005e03741c289a522171f84883c9af20cb31548824a158022003c006895b005e09940da8a0d01ba0c3c0ff8a151db30e443718990942b11f43568265068a003c76c8241057228541df447d805e0374008800f001a0e2c4d287e1135e315423e91069c6b03741a2800f010a03f48324a15836a2834008800f001a2694333899f12b62e840da8a0d0022003c0068729142911f6008800f001a00bc06e838b134a0dfc4cf81b5141a0e1c4ad866704ca2e84394847d142b201c4d046e3819a0c8223ec00d0022003c71a89b30a16099401780dd06fe267c1c3895b036a28341c589a50cce2e8450a8a210e3e0d147ff8729143226841f3910b0dc609fc3be847d222e0efa371c0dd001a0044007802f070e0f9c71a89b30d5a0d1412086e3137b03f41a9447d81ba0f9c13f877d05c20b143db834308f91b8e06e800d0022003c017837f133e0e1c4ad81b5141a0e2c4d287e1135e32dc13283e70cce2e844b589b5176e28545108407071226444db8cab135a306462a86ad068a09040458353097e036c4de911b0dc5442e210802e942b442c0da8a0d0ffe2852885c0dd07e206d45068011001e003439987291432268441f8779105d38d60da8a0d0022003c006802f01ba0e2c4d2866706fe267c132838712b62e840ff87e1135e26b446689b5176e318c1c489910a6638d4510912322162552891c0dd07e206d45068011001e003440091230c3a20c441f9054a24703741f88011001e00344ad81b5141a199c1a2810106a6086c84886b704b220bc3cf883f1431442e06e83f1036a28343338501200e244c17a88032246150c071910aa24703741f885dd0bbe20c44208a08a2171ab406e834513ce277c00780210a86150406d903106a60a7c120506b81c6037c8184e358022003c006802f01ba0e2c4d287e1135a3064203837f071226441c38265135e0bac71a896b119a26d45db8cb718aa26f40718f129c6b0044007800d005e03741c589a50fc226b460c89b5176e26bc65b8c5512d60dfc13283870712264420385fb0bfa26f60da8a0d0022003c0068667133e256c06e832b13ce277c71a89bd0d6e206c11088a29c6b06d48048a0c937b279c4ef81b5141a07fc0108ef901920c82175c5fb191900be17580dd068a0044007800d005e28841f8834d069638d483589a5137a26bc62a910b100620bc418819b2121442e0da8a0d0022003c006883f1082442c00f506b801e03741a283f1069620ec36e82410582349a71ad12700220034007834505d603740178a2107e238cc4c486f3003e0d2c1a689bd136a26b45db88cd1c6900be0da8a0d0022003c006802f0de61b84835402f836a28340178d2b143900be008800f001a06d4506802f003e1ccc16cc2651ce500be008800f001a256c175840704ca06d450680dd068a1e7469586d9134a26243f48667135e26d44d68c55183200bc4cf8ba10e3e0f9c1a5821b04820b6416082b31412212427a87b6805f06d450682eb04ca03741a2802d0022)) (q (ReplayFast.packedGroup 6 0x842af803106aa06d450e824f13da09945048a5d225d093e12785651401093e0da8a1d06aa0044007800d1dba410a0dac3550abe0374016802b0022003c006836f06e60dd44d589f113da3d3415b40318042157c06e8031005a00ac008800f001a093c4d285710ada158c4f68a09136603e409a81b5142211bc2ad8653091906d60da8a0d0022003c006824f134a00842b889ed01ba157c2b189b320ee0e344ad81ff0fc626bc4b591170a4a3032127c02104ca282412790b484cb0374008800f001a15bc2b089ed13660e4476e424f836a283412782651a56193c51042658022003c00688471072210c4fe8a2120e6007a127c1b5141a07fc01080dd0022003c00683911322033436e898917c63034290832111d227148364119900e19fc3c5839480c71e1c417402f85a6350467a8d1b098e13b2010c00d001e0044132802f01ba018c4fa8385134a1fa44d78c55101a008450881b5023228320d5c5cb0c89018e03181aa80cb064c080406380ca018c18790e683570034008800f036a283406e8021142200bc13289ab07160e1c4d2895b03fe1fa44d7896b196e0c643dd869702331ccc36c8a18804311f406e802f00420e0486a408b81b60d4a010c08b14020044007800d12b611f44fe80310056046450484f905b200844d287e1135e26b44db896b119a25940d589910b1206bc12785411c8e190a127c011001a003c0da895b0116280401089a50fc20b644d7896b0356264408c858914121ab4018802b0bba17a42ef8a2112aa0d0c400845d091a1bdc3d987ab1059008608c8a090b96022c5008011001a003c06e802f072226441c2899f019a099408c8a0908fa27f40d7895b222e227c08e80df01c613e40da8a0d0cce25d44a38bf703fe279c4ef802120be382429f84531de61aea08cc011001e003408c8955036a2834008800f001a256c017826501ba0b641278971175e23bc4da87e9143a0e141c8899f13220b9e0ff86e285b300bc13280dd0022003c00688c918c626d43f48a1d070a0e444cf8991019a445a127c1b5141a022c50085010022003c006895b08fa27f4333802f04ca03740d5899105b207fc0fa89f5070a26943f089af136a26b44db89b918422edc4668cab10de2fdc173824f1c4e1adc88089e713be0084061903105920ac412f8115082d093e0da8a0d03ea07f44f389df004208841278b71110a0d040658f390b7e2e6216cc011001a003c0d58991036a28340458a010a02256c23e89fd0cce1ab4017826501ba279c4ef8021181a114c1a28a1d070a16044cf82d9019a139c27a9117003e251c4ba899705a62fdc17382590f4a3bcc35980df0a890d160da8a0d0022003c006895b181a114c22a8667035626440458a010a0211f44fe826513ce277c01087e1135e26d44d68c21176e23345fb82e709621adc5c083451e4a34c45b885c3173112c60458a01036a28343f089ad119a0b9c2808011001e00344ad8667136a2edc5fb89af1842279c4ef80211de6030c88042e781c60b9a1a2c0c30196097412c810b0fea0b9e2fa8f12835706d45068011001e00344ad8667005e099406e8391070626944cf87e1174207fc4d78c0d196e1c9208cc1b5141a0044007800d12b6199c017826501ba04641c88383134a267c3f08ba103fe1c9a08cc08b140213e40da8a0d0b160044007800d12b611f44fe8667005e099406e899105ce0e144d287e1135e26d44d6896b1842318c5db88cd17ee0d0c25886b70232038c06f81ab068a07d412e825902161fd42ea8d3083571d443b8875f14422864400860721c104660da8a0d04ca11f44fe8011001e00344ad802f01ba0b9c1c289a50fc226d4631858b132212c45c0808b1402199c5db86b70ea20d0c27c89ad119a2fdc4dc886f136e32ac4d78c2112d63c4c2ee87b5121606ac08c87710ebe288450c880121c12e0616681fd04b1242e0458a01036a2834008800f001a256c23e89fd04ca279c4ef8021023a048406580c30fea105c12c82b103ea40c23fac1b5141a279c4ef8021059a0b2412a8f411ee91ed60d28189082512c61a1808b140213e40da8a0d0022003c006895b0cce1f844da8bb7135a23345fb89b910de26dc6558c63135e30844b5847d13fa0994110821f068a3c4c25881a5031213ce0908253082d12c6110821f068a13e40da8a0d13ce277c0108b712062030c2968341023a115412781ab1f222f9a1a2c9e713be008483543438116280427c81b5141a0044007800d12b6199c3f089b5176e26b44668bf7135e25ac4db826513ce277c01085451c4e1ad407180df04423bcc5b88453086e249c34a84b10df6126a1a0c1b5141a13e429684530cce279c4ef8021023e048c07180df03563bcc12e825f03fa0b2408c42e788fa00bc1d4858104ca11f44fe8011001e00344ad899f1322033488b8997005e0ea404581b5141a1ab4377801f05a6421c16cc063006200ac008848d0ff211e474a80871701022e17382d91412436c0da8a0d0022003c006802f01ba099423e82e70a1613cc51082d91412180c85f8345070a26943f089b5176e3ffc50c86ad00c60d041a180fd0fea070c0da8a0d0cce0044007800d0aea13d42aa866108ba11b43da8d2101160b1413f89a0868b0044006800f1322256c0da8a0d133e0ea42bb8555019a117488b897519c2414a16cc4f31442) (ReplayFast.packedGroup 6 0x172c27c858714ca157c43887cf0f9201ec03c807d0fee20446e585dd0bbe20b453e87990e1a16b26e5c961128e352431f8a71035e372a697c02f0cfe34ba7bac57b005d3c963998d7699c31ccc6038694997f3a84209402f805e368265dc5cb1b65106e41c8fff153100be7d986e91f862a1420d8871013a025c24687f90dea1b0c22e844514d22a2465d8a99107620e453a8a810b9620444838975132e3dd467a875309d62a343438953197e027c5348a850fa21f0c3328a2513ca1a5c34a8d7703ea114c536885b145224d4069802f14c932ee65d8ce1176e27547924fc3887e116a670c09d012e1234361845d19c22a22792cdf1103132ee3e787c9013a026403d807900fa1774792865b14f22a042aa85570bc632ec2228a7d094e16c434380b512a53ece374873315093e5e0a987110b6932ee3e787c919753e4e2d68a7c9f23054c2da4f758cca1ad26e5cda914e9106e374841a9aa7354c534441b88362a643778a91150a3ffc6a8441b883636863778a908d83027404d871f0e52368220dc79d0f861ff43e4807b00f2018402f807d083620bc3a886c11b962a2454287331ad23d9c1e78da9073e29c42638a689ad32a241cb8399070a29d45348a711a8225cc6b4441b816e2a043e187fd00c2017c1e8841b14ea0f3c1cc839b14d229941698fab0b96241c62a8db89e9b15dc05b4f4194f218347e34f3984461bc45344f3185e20f9c5384ec78a023b1c7f54ead8c0e377e8828a7c980b159c2998c0506aa026404b807b00f201f427c85cb19aa02fc09a80db020a150c34e80b9016a17742d88a7c980b026404b80790c5111ae2b1846a92f3026404b838302750bee42f82fa8d9316d41db871a8c5304f409d80b10209151e140895288d718a45448a25013a025c4f28ead150a383479286e10db2339c5348a91135e26b44b588cd08d6151c2a18ddf08ba1ee428285030ec21234232844d123e1a640fa885688d718a45448ead19ce26b44668c19135e32dc610896b0dc229a404c809701b611ac1aa837d12f111ae06d8a890db22a443708a691c1a3c94542809d0132025c3648a65026a11ac53880e901ce3014226848d08ba3e32602c0bf1e6214b2235c097013204d405f813b0dc229a404e807b00f201f42358383091a3d9c22681ff1d551b2606d8a891c1a3c94542809d012e039407180df14e211ac79c848c88d71b242358c051a6b34d41a94f398db22a442268819144a02344f287630ec22dc479b8dae9e63289404689e50f72140c40c86990ec61d840fa8b729e4b027404c85dd0bd2196c5404ead8c52379e3698a888c53379c67389ad183218a43728d9b1521379e2f48a810132177404e865b0ac6379a314ca850c522a042f48a850c522a042b387e1135a23344d78c211d593c360c288888c5318a405b4edd80ba2e6449b8b7122363b6627786429d5b13e42a0896d089a44aa755c6990f760c72735cb7d152118a66738d8b135a30643ef8e6b102a212c299809d013201e403e865b0bba18a440c87510eca2a3440486ad0a661a2c04e809700fa1ebc23c848d1d332da422d447988f2111422087129d2f11344b64e6b909239aa742c8c5045539ae7ff8a909cc3138422540638ffe018a723c7210dfd14f63de853c9c6b203c4e2893d193e22bc29583130fc91d2e1a7874b069935864038d60996b0f1c1e48068973b0ac42f48f3509f206142a084d119691c26343870905362e743294e3186160c344d44e2587fa1e3c41a4e09854a3f0a6f7cbeb119a3eca6aec56519f134ae16987e318261e8a42cc5130a2226a2284c17300d1141e283850882b324442c88fe5103a13340c080a302b22162621cd1311d2404434c4c2987ea20c25f4c79307e620ba31aca71002a004c00b89a88c6319ec33e89a88c5b18d440786310c5a325a31ac9c51396327c43787e50c6a104a5cfc81b1912446c1538b70971713d442486628d3700a4013869a94bb445417b885a931b01744c6874094631a3c8084a218fc62ef4685492b8b76158461488df11c234fc2c9859113ea051c24c892b1159287605c8a609433299400a801700262642508c2f12089283617883570669282627585c9056d28060d685cd0c7d27f63a98ada81670ca405985c293eb10a47cb49f18f3e1062006c00d17d127b60068fd093cf00347f649df801a40d24aac00d1e19242e0068e988feb00347554081801a020203fc00d00fd00fe006803e810700340414041801a01023dac00d1d2d010e00680428e4f00345184725801a3ab2329c00d1c61193e0068e6a8b8700347124069801a01a22dfc00d173d131e1ac9026896317cc40c449b90de106223ec7510d9910de3998be6868300341a04345872637ba1a1c4c51fe10a1e03b88d9050d0d063a8875b1462262216cc5fd07b6208215bc5e90c79099622a8453171507663dd80a51032206c35a86b70852076415690d6836b2fdc22f849b086d00c63338031005a03740da424f8a8a133c2a1402d97ce277401641b59de62dc412c828d173103761108f250d6d00c60fe802d83ea2e32015c38707ce3a12010c00d008200fc17782f11c0e26a2008c1f905e60c72007cc430a59003606e8011001e0034010803113ea00ac1c28383214e2692015c03113ea00842af80dd005a00ac008800f001a415c4d285710ac627b47a689b28063))))) (q (q (q (ReplayFast.packedGroup 6 0x29942b8841d150a05641bd8a751e522a6474f8c749e5321047a04e9f98aa05641bd8a751d2f082453c809900f601e403e8575171634b45488a7d0e6634ba0acc57114f22894046807b00f201f474b85dd0c1a180c54c8a7d0b8213ec3f28cd5135e26b460c815910313a5e1048a79013a026471a4e6982a6254a72dc02f1a85107653c841d0aea02da20eca650ae2082453c809d013201ec03c807d083a1f944d78c55220a29f43018e358aea196a20eca6506aa0dd41be837b06d229b45348a7514e21f6c108841d05fa29042e14e01898a134c3d04df387ae2eb26f8c4a30b5910ce27c88cd0a82150c60c8a25011a199c2198819103a1d8c3b081851e51377e46f89b70fc1377616984189b7322c40d94d2d813a026432d860308d629e2616c1ff1ecd30ae1b18c2d06f637ca253c363185a0dec6f98a78888b0ca405885c2881f0a34208426786a6099c1a641178fc22ef434c402f805e2a5408b85b9199e0d162b18208822f00bc54a809d0132045c1a2865b150215b420780bf022e00bc54a87cf0f9201ec03c807d088a19e433d84a70b5a29f48808c05984231d2222c02f152a045c04c809d068a196c54085cb150a31ac4e28c051015103e0178a95081e2994222837506f6343c53646898e521a5a222c117013202741a2865b15021f3c2e5802f152a15b43e4807b00f201f46158a7909f241244d78c2118aa14a46dc8ddd1522111434486791bbe129c7c94689868a11140178a95022e026404e865b150215b469686d90d111116226809d012e11142464c2b805e2a5408b8099013a0d1432d8a810ada30ac08b83450f9e155422285570132027432d8a810b9600bc54a856d0f9201ec03c807d18aa37744a980b50b62377c53e4c058e5234b4546440f822e026404e83450cb62a043e785cb005e2a542b68097027a04d41aa80db081e1f944d78c55180a29e42aa844512a6377633e86871c022a12602c02f152a1f944d78c2109f242c474b8d3e881f045c04c809d068a196c540802f152a1f2407980f114f230146a59048868b045c3e787c900f601e403e855f081e19e433d84a70b5a29f472d8a791be22994280867b0cfa254c0178a950cee38d46ee809b0132025c03d8355026603c4538824706ce0d8c1ae8a6914ea0d145364e358b8200bc54a866500f601e403e80d31c6a3d9a6f8c40f005e2a546f8807900f601f43e487cf022e103c33c867b094e16b453e855f1bbd396e03c807b00fa1f243e78117081e19e433d84a70b5a29f42af857d14ca377c0178a951be30df43768a689bbf00bc54a8ddda20e1f92207c55f081e34b6342868712a600bc54a87e1135e315408b807b00f201f46964d358e662a42696cddf0f9e1f245d846fb996e31547348320881f2a143328a8d081e34b208bc02f152a199408b86fb0abe34d45428ddd0cfe2a342078729192537760178a95022e2a6437d855f1a6a2a142ee87d10f9e1f2404e809b15123ffc3f08a91135e26b462a8c19103220743a8876507a22a34343868512a641d43db864d1f2e3a7a69ac02f152a2a642ee8de10cee19e46ee46fb805e2a5408b8a990bba34d454686fb1502396c5488df11a721c8c4e989d113aa327c62a899b0fc2202c31c87a09cb7396c7f5c6e51509396e37d8a811a6a2a340178a950e5235bc5e6c5cb19d51bee69a802f152a045c54c846b14f2177403d807900fa180c53e80b7151a170437d88491cb62a4237dc02f152a2a3437d85c114ea21ac5328feb179a2a243b28fed9b0a20627f5c02f152a11ac53c8099012e018402f80f3026a034c1e746fb89f617044d789ad18aa244460c880b0b221bec40c4d35805e2a5408b8a9908d629e42ee87d1013a026404b807b0cfe19e43438a89150a3ffc5488feb171629d47e1848d08ba154c3798c2d14d209043f18e27044626b45388c191a693fae08b8a990bba2a0433f8a890cf22a147ff8a910d0a1a1c4a9809f005e2a543328a25013a025c04689e51f8615b46b785cb091a26bc4da89ad136e327c22e86f312d630845db8c1912ca38bc35a86bb14d2323440e863f0ee2087c7b5817b089d3f4640989c51f8f327c6b7411799f63f4408b8a910db22a243798a690dca2a147e38feb15013f1e0178a95107a3f1c2c186c10abe299467590389fd700bc54a85dd0cca023403d807913ca01f42b68d6f135e26d44d689b712d630845db88cd12ca3dac31e863f1fd629f430b8a7909f234c48508bf71f73056c7dc84ee9fd700bc54a856d1ade26dc4b2863d135e244462a8c9f011a279427d880b1c5e37242c884bb173213047bac93309dd045e0178a95013a025c08b8cfb1b72271464f848d088a1b0c74a8d6f0c1a2a0267dc07b00f201f467d41178abe00bc54a807b00f201f408b8feb150a19e433d867d151a129c4a98f750fc2181c4d78a7d18aa17046d94feb805e2a542af807b00f201f439987e1135e31544098cfb8b962a0430385c114f9045e2af85dd005e2a5403d807900fa185c306857d14fa2a0453285cb19f62a14399880b138a272449e8c9f12ca44043f481170c7d33ee2e5802f152a19e45468cfb1add330e3998cc29fa31a7c7e14fc7907a02da7bac7cf0f9201e403e8f910c4500be0178df78dd22a126e5c7231bed34be2e0880a805f36843ce8f751a5e2a243998fff153229e401785811502) (q (ReplayFast.packedGroup 6 0x82453e85790c06196a05bc0df0b0602da20dc81d030a150a1a2c811128d02de1a2841b14ea21c454c80df0132025c03d807900fa02dc4238a9508d608246968a7d0b82301429580bf1a8e04f21a2c41b14ea21c454c80df013a026403d807900fa157c05b884710922a54548846b068a29e432d8d2d0bba29f42e084fb1a8e347c49c893d1832271440c8e970eb6379c5424d4786aa361a68fc09d0132025c09e813b017e154c6ba852e8837037c2c1841a8c8f1754407449ba09239cc4dc828d0935106e4388a9908362a5420380df013a026403d807900c2017c03e846b041234b432d8a7d0bba170427d86471a3e2d946d18a709a3f21c454c841b152a11ac104807900f601f46968a7d0b823612323c5dd08d629e404e8099012e04f409d80bf0c8e154c5388b6513a6123449e844d0a5d106e06f8585016e210c20d8a9099f7026404b805f027a04ec05880d890e3037c04e809910e216e467d85830cb533161b1833a97231cec16887a2918b0f442084883869a3b241a8487190e2037c46284f9172220e454a8cc5089a220c2c180de918b29e42bc88c4998b2e444388839152a325e27c8dc8972321c441c8a950abe158c462488391061f82462c09d013229e4104860d0cb5220e4d688cd135e308404c80970ac625b46988545017e036c09a487181be160c05b41d987e220c20acc93d01c7271488240df81be2a640718a6502b215940ec88c5152a21ac66287e483b3038c4d78c5503b2177404e809919a507664d688cd135e037c54c80e302b213e45328565013a02646a48a7103b2197c6f288011b79076662a80df153201ec03c807d1d59037e07180b702b213e45328565144a027404d8099011a325c54881d90cbe1774438881d10321d4415887b70e3e160454a8d1f0db2367437986e5135e26b45448a69150a25ac48988cd18fe324c6bb8f931a92150c0fa807701be220a438c15901c602dc4e98c9f0b022e420ecc5b91b0a038c0ac8871192e2a4427c8a650aca076468fc15917232a5453285650fc107662dc8a25013a026c04689e5135e26d46108c55176e14ac294880b17221c7c54487b71b3a1d440ec8912992f056407184f914ca159404e8099118a2a543f089af135a315460c88cd18fe351c5368c9714ea347c7c98a25011a207440c8d490a8615041ec875b01be222403b8a8912421b4c2328a85001219ac44189129a8f29940ac856509f2231454a87e1135a23347c98c7f183226bc62a8c2101c6289404e8099011a279467c8fb10b7217542e98b990cbe2dc42ee87631031325e53281590aca13e44628a950fc226b44d78c5501c6027404c8c971a3f1774669cc3f0cbd325e4668c190136026440e8d4907a229c41bf842497231ab43698e0c918b038c2c080b689e739e440e41a581b63192071c15909f229942b28cd30baa174c0718a951072211c4218a9914ea2a4427981a514e1151e28887d4834b069462a8fb3101906961eb836101ca227c4798907128e274419d84111a921514127881b02220b443ad81a489e7038c54a84f3108e3692279c0e3152a210c548884714ea151c54486df14d20b4c5328839153213cc03c807b00fa334c2e08a7d02b214cc01787d905fa0e143688a850e6638f4406875513962a34437880508221f541e888c48a8f038c54a88391532211c53a8843152201e403d807d19a6170453e86ad0eb63ffc3cd8a850fae1bac2a348c59a8e0d322a3ca69152200bc5e3871f0e4620241828a8d0faa1c5428985110a8d13ce1bb8a690dbe2a247ff83e58dd62a12071c15914ca1594071837b14ea3d343f040e399a6174c2e085d502b213e4532856501c60f9453841a5811a28944f28879202a0bdc44088c5173240045b8833b034a13cc11649018ec60f7440d43e58fca26b446680e5049e15146a48b850c5602344f28e7307ca29d44248d1f15223fbc5d6873b20010f963f289b910de26b460c808d13ca0f94146805d173225744808601034a0f5464b4901944a02341eb8b9f08250f96512808d08220f4c1eb83d5021e257430040e382b229942b287e5137221bc4d68cd30ba6175427c808d13ca3d3453a80e300e601d463f8a99107a2a447f5888112022e44208832b07c92e462b282d314d239cc39982a78dda2a12071c15914ca15943f28f4d14ea26e443789b7195626b446689b51336334c2e985d509f202344f282a7107a2a447f58b9910ea3ca407181a50a8604840c48b9100913fae39d8e729e5318ac512808d12662dc427682cb0f4a0ac420842a782b229942b287e51e9a29d44dc886f135a233460c84f9144a023454c8f931fd63ca45b8881b054e10427f5c7df02b229942b287e51e9a212c66985d30baa02344f28b991ce61cfc7f54f9788ae216c052852c9e9b26b446689af18aa334c2e985d502b213e45328565144a02344f2884910822a4454c8c7f1e9a1d8c7c98b711f622e627c9c0e30bfa150a7a6c9ad183226bc62a862b103217f47d889ad183226d44cd8a25011a279402e8b99126e2dc48668e090f4931fe4668c1918fd3d062898153101216c2794ca25011a0f641ed8b7099a729946698a911086212454a8a7518b221aa74fc3d90ee2206a669cc5902b229942b287e1152a106e37486dd150a106c544441d8e66334a0acca7902b22a546fb8f4d10862a4420d8d5082b3) (ReplayFast.packedGroup 6 0x315480485d112d602ac53490c710fa401c0ff8cb7144a0c7448980c121bd069e1348d53135e25ac03e807b00f22fb47b380ab14d235dc0ff85c9152a303425d86670362299405b8a810ae626dc4b289b5176e3154512808d13ca17448048fff200e244c43c805d05ea215449b84290d6a1dbc0d38ef884d3354c4d7807d00f601e45f68f67015629a40ff85c9152a06c45328375196e03863de8318815702dc5408d53135a306405585ed191a206454487610db62a42055c5c9152a01f403d807917da3d9c05b8a81036229942b98d53135e315480485d1136e25944d68b85183226d45db80ab14ea289404689e504d210cc39e805d173224dc0708a71070e0f9c1828e33151211ac5b881a7834e17bc76c446b8ee2206c1568e0c81c30dd4512808d01c110ce05b8a8106ea15cc73940e185e203848498b7084d3172454a807d00f601e45f68f67016e2a042b98375216d06c60558a7500fa01ec03c8bed1ece36842198a7908d6041c6a989b712ca26b45c28c19135e32dc4b585c9152a02dc5408a25011a27945ce8a7106ba398c134839d14d207fc18e80cf018e147c4898f37112e22cc07681b11fde32f45b842698b922a5403e807b00f22fb47b3835d015629d46d0843314f211ac6a989ad170a26bc65b809b0132025c71581f103fe29a4134821b0672036c72c8132973b10cc53c80ab218229d2235c2ef1e620bc47b08a708867354c4d688cd1832172454a80b7150202ac2f484f91fbe334440c8c7f08660cbc0c282b108d510ce27c80b7150217a46a989ad119a30644d78a25011a334440c89130cce19a42198b9c9b4b02dc54085e9119a3064512808d13ca1ef417a82f319a2206463f854310b60ac47864da18b922a546cec0b70ada2a026a9c5c918572a5405b8d6f15012fb60558d0e9703239418c4977910e3c0c07f45c98b923542476c4f9112117262e480ab14ea02dc540807b00f201f47ff85cb152221144768355072e0e2c1cf83a11ece29c45348a6505e207fc79c8d6b17da3832476c09b01321094321c3d10c5b361440d42098b96202a055c0ab041235421a2c5e909f2172c1a28540841302ac10485c98eb63682055c0b715022a542b680b7150225dc53c85e9152a23b454484a7136e2594316832b04121dbc3b8875b152226d463189ad119a1724055864318322e041ed8cd097032894046810f126e13ba055c0b71502289404689e5035a06bc0d48889110a226443c80ab0d661bcc53483791701172605b8a8109f2172422a8dc897e70a3420c4979897a12dc3224977952a23b4544897714ca0dec104875b15221d442038815211e02dc04e809b109a1eda4bbca950c5a03e42be8c2b094e26bc65b8099012e01ec03c807d026a04ec4bc80bf071a354c7b348ed952a02dc25389af18aa101c40a884d101a2df46fe8a9090d317bc173c3db1039082605b8a8105ce2a5425389ad183234741738a95094e26b460c8819016e2a043168da505ce2a5425389af18aa0f4418289b5176e26b460c8bf314f236741048977080e01ec03c807d0bba178c53e85b10b5a054c434834b00c2017c476486984363834544823b12a6128c23a88690aa9383633386b697e702dc540807b00f201f470680b7150217a42b38de085cf02dc5408da512ee18b418283d1065600bc03d807900fa396c3ea8e6913a6275c474894912ca2fcc53680db18ca0d347b3835507220e3c53282e714d139a6182802f0faa02dc540807b00f201f47348e0d94f2142c7064e69816e34745404bf3816e2a0453c8bfb035e2fca72dc0b7150201ec03c807d0fb237947b389c5137e24f460c8d1d17f638761b6912892ef02dc540807b00f201f44048a7d12ee178c6c64e0d94fa178c40c4de7872204026f2c0b71e462a026d2c0b71502206c6d1d10313a13676017897716c1356617e900297e702dc540807b00f201f42858a7d0bc615bc2dd863e97e3142c5b044a7816e2a043f187e10abe159c2534a6d8ac23cd24bbc0b7150201ec03c807d100e20245468a7d0b7a37e23a6c3790fc518ee1eb866704462fcc35b462d94e218b453483d7016e101c40a809d01361d3431d87330e522a444bb8a8c8c771d343168a6914e20f5c203863b151a29b45488bf11a8f394440d4bf1902a02dc04e809b0ea21d943db8a890dae2132536c755139918ee03c807b00fa02dc5408a711b4629f43a6862d14d20d7c1eb868b005e20145368a911ffe38344e687511ab21c542518d9d0c762fc45b28a790bba387231dc2d313a227544ec8c55133621bc4058cf50c76105a4e6c9cd1a8129b605b8a710c5a29a43a683d7080e205404e809b12ef25dc3db86ef10991d36538862d14d20d7c34580610e3e1d345369111152929b6538862d14d21c7c6d28d4714d936961af81ff05e236566ca880c9a8f01e403d807d016e2a0438f8da314fa20143ec880d137e30645f88a790a16396a4bbc7510eee206c54489d30cce088c4bb462d9a8e2a4431686f11529368e2de8c031ae918b605b8a8114e20d8c3f189ad18320f5c3168b649b3b0a047344d758bc62d926a3ca710dea2a541b187e3135a30641eb881b0eb61b845444d2d8ec61e92123c6df048e09a268fc15d082530162c686fe90e31c8c5e3446b944a023445140df8f3638da05bc0b701be027404c807b00f201f427c84fb14f2))) (q (ReplayFast.packedGroup 6 0x29a45488a8905a6088c12c81f1173a3ebc3554589811a1624542408b811a2a1404585899b3a129e3748a9481170bf40468a850fb6022c219c05f0e3e0234542802f00fa1b9454884a7151a373c219850b0a1a12946b0408b80be1c7c05b8a810b9611e454a808d150a1f6c0178a790fca13e44d78c210a523c7c23c8a950fd226e443789ad119a023454286d30dda29a43728a9105a60bf403d86a9041e090404583831189022e53c80b7150229942c48fab12da0f440458544918b0bf4462834a95330d5c6bc4a258b7a360a4f2c30b0fa91fee7048d2c868b0d143d046c1861a1f52253c72300bd0f962f48d38868b31ac4cc40e1860a0382191c2fd01f20e0c1a742cd859a104215bc2fd0b86111400c874a854f0ecc6e740998bda31f202fc08d150a02dc54085cb00be1f5c3ed809917ea02dc540808d150a1f5c8308a94842f27147b289c880bf017c1e080b71502172c4098a75138a327c23c84a71529017e03d807900fa3d9c02f83550132085c53a836d054d085e05b8a810b96202c04c835500fa01ec03c8f67042e29c41ad82a794ca161c67d4217938a25241aa807d00f601e47b380b715020cac6d48a99064629a41b88bfb19ae04ce06d8a6c813301f403d80791ece2a541b9809794d2018604682a680bf018405b8a810b96017c2b7856114f22fb45fa4061816e2a042e58b6e80bf02dc54085cb17ea1fec54a807d00f601e47b386c1016e2a042e5802f129230ac53c8cf91a62299405f82b7068a1f5453c80b71502026404b806100be144c1f282170266036c5368a991b520f3a1f2c099012e01e41c8810507c90d1653c80b71502026404b807b00f201f453e869d01b6410215bc0b71502172c53c8e2909f2023451289e51006202454c8eb510160d144fa89bf1392369444889651d9a0ada615c07d00f601e47b386c1016e2a042e5802f17da033467b910109ee37d453e4bed8a6623d447487fb152a01f403d80791ece026404b8a6517f615fc1788cfb074629a418d80bf026a036c19c82231aa11fee05b8a810b9633ac78d46c1816e2a042e5807b00f201f423c8a950ada0bfc7b3830514e20d7482e4551819a0d6c18d4479811a37da1f2c7fb0269085e02f80d90132025c03c8cfb042e04ca191c08d07c9091e2f68c8c8157200c3ea409d87ae283204dc2f1215a25f2046cc2b17da30ac0558a99064602dc54085cb106e2a440468baf138e36d2046cc2b1a0602ac54c8323106e2a4405b8a810b9602346f48996811b30ac0558a99064620ec53a883715221f64360808d14ca0e6c04c809702761a2c030874f048e026c017809d00fa35043a886dd1512199c3a98695151a11343ff848d0faa154423c4d0381562a646158323016e2a042e586c1107629d4123808d14ca01ec03c807d1ece33ec40983a3138a407c534432398561b0403e807b00f20c8c7b38247011a299405b8a8119f6172c1aa83a314d2204c0ff901313891b06615808d0b0e2992191cc2b011a2994181c5871149091e3608c2b01562a6441b8d348137026c191808d14ca30ac04d839b06060c1404c809700f204cc09e82178afe041204dcc2b01562a6410b883710762a4453a87330135085e615808d14ca02ac54c86c1013629d41d08d02813701f403d80791ece0c1453882ef0d1601841ab830b042e026c53481ff1b29026e615808d14ca026c04b807b0746091a616c1e3042930ae616873319ca30aa688c0f9186d30b66168a9501562a64548883f14ea35341bc8d1114d1353605b8a810b962a546ce8c5a9a231bcc5484cbd85021c52616cc2d152930462858c10985b1b046ce8e52979b407c8174bbb84620d2a4d8cbbb0fc503061ea8412811b03043608f5301191b060558a990e661b0454849538e66131a060c08d175e271c4da80ab153202dc54080c1152a20dc73540c18ae61f82059c7790ffe20fc645408d81662a4437780b71502172c2b780b3152202ac54c808d13ca2a543f089af136e31544b280c10e7e1cf4360883f14ea191c5cc89331361030605b8a810ade2f343f040b3816e2a040608a890e66172c059843712a63f4454a495380f601e403e86f50fb230b453440b381562a6440180c1151210dc05b879d005e254c688885101661f545f681ff1a9902ce05b80c115121ccc21b89530f3a344442881f100f601e403e8cbd020e1fe43e980b29a23254c39980b7150202ac54c883b152a15cc3f089af18aa204c5cec0b70b962a024a9c0b715022e7454a857312a61f825cec0c115121ccc03d807900fa2e7465ecf671aee2fb637a8a68973b02ac54c80c11512199c3998695089a10dc05b8a81013a025c1e08a750dea29a41698f6b03ea2e741c28a7104461fec2468d6908ba1d4435d882f12fa0f444378faa973b02dc54087fd0abe15ec53c845508a6172c6888d3119c636d22e4c0190b91030605b8a810dba2a543708a6906fa1b6454880c112a726bc62a85cb1b6917260f085c28867143c286895284d3007422d41b185e20ce20d3c66d039e1a5a070c3fb069503062b987e88157354c4d78cb700fa01ec03c8bed1ece172454a81b114ca0dd40558a6903fe03840d38a8900fa01ec03c8bed1ece02ac53485c9152a06c4532837501821eec7058ba08183279404685c9152a01f403d807917da3d9c05b8a81036229941ba8d53135e) (q (ReplayFast.packedGroup 6 0x2b6c77c871f0e2a36745708e6b0bba09e440789bf18322d9456783c500d10e563ec83e515b61f0c3e08ef90e3e0e52786c23319613be63ec8d9d15c21774735880b137e306440c86dd15b21d6c75a4ef79ffe2b626cec6ef1b393a1e27c84fb15a2185c5694e77833a1f641f28adb0f821f0c389871509b60aec7b34d9d8fb21f5c73b819d07ca2b6c3e087c31b3a1f647564e778f821fac4174de59bca16da4cac5770aa90f963ec83e51d691dde3ec8777132a2b443058f669cd71f642e58ef6932b1f643bb860f15a10f9637c879d1cd63c7c73583e509c61d443ec87d715ae1f1c3e0882b1df22b542e58f0d1bf21e4c4e38f67130a065c4ca8bda87cb39ac3a887d90fae2b5c39487c107ca3ca441c88311e6237e44e289c71a26358c4cd8e870f2239da743c2c30fb23a1a798c2c30fb21f143e085b90b823b6456984dd0b6206547b34f298df239ac3ce8f1f8dba1e521f2ce6b0f3a1f5c3ec8ad70df21f1456a85cb1bf226fc60c8f1f15c21e541f28f8915a13c7e3ec8ad51cd63c343c987911ece05d41508bcf979e2b42150c57b1cb10a1e2e58df9138e26145ed899b138a344c39486690d2e1e843d181d109d20a841434f0d8fb21f5c56b8e6b0ea2172c6fc89c7133627146b18d130e5239de56c84371c1a1e8c12586f5156939ae3eb87d915ae1f0436e8ad91ffe2b84735882d107220ec56a8acf0b9639dc6fc4e6b8dba1f643eb8ad715b23ffc57086f90f3a27f4394866913e628cc3e387c50f863be456a8e6b0b9637e46618e5b138a271c22684531a26358c4cd8985086e383435a87a317b22f6c0f881d30512086c22e824b091e09ac0f7844b0406267c45c809f10a93be63ec8d510eee2b4277bcad50b821ddc569860315a13bce57087eb10593b663ec87c50f8216e42e085ad15a53b360178153029a05443e387c30942128c7b38069133e09f43848e3705323a72764c8d304dd3b0e4e88d0398aa33b2384c02f094605340a980690e1202023bbc7d90f821ddc6818ae110721844309882f1d5b0ff47b34d038fb21f5c56b8d031d862b6272ac7650c75340e36b87d90eee177427c87d715ae1f043e18add0e66340c56d8e5515a6170440589bf11c616442478e749cab1f642ee86050c123d9c72a89bf183220741e88da09cab1f643eb8ad716fa2b72681c7d90fae2b5c39985dd1ca91dde2ee87d90fae2b5c3a884e31a063ab4570881913a231543bb85c115a618247b387810f163b16528880c8eef202c6fc873315b61ddc56e4ead89c6184c3c98f669a07138c2ee87d909f21f1c3e08ec515c2184c303882b1d5a3d9c5698add057a1e3c2e08adb1b6626fc4718d030b253b163ec8ad90fae2b5c761cfff1d6b1bbc56e4ead89c6184c3c28f66929713e41c583a1073e2b3454e8ab5044615946a4894b0d6d38e63348e389baf17743ec85e90bd62b845e7c7eb0fb22f3c3e08831105a0b0c6eb87911d0d375e16187510fb21f5c56b8add0e6615842e584f914d627cc56c866707fe3d9c26e878d0e922b6c6d98e5b138a271c689893d1ac6266c21b852b1c1a375c3d181d31d3702941518bec979f1f643e08837179e20c474bc7850f063a1e1ff8f669cf311bc7454d3d8ac234f26ebc7d70fb22b5c3e087c315b2199c6be86b51bae2b6a73bc7d90fae2b5c7ff8ae1138e266c3ec87d715ae1ccc3e087eb0dea20b455a87511a8139ae3ec84f909f62b445698e698af6185c72c4e638cce172c39984f91cb7411c4054e598f8a1f0474585570fd63532723c0670bb5353601788311a9a20b270fc4d908821292705c02f0026279a701c6670d2937f656c8b2915fe387455549fd95ba27f456c4df78b96170458c4df3996637a62db85ad1bcb059c2ed4da99e8a35f2486c56f035e243467b41c782d6071a6d2c233069530f6066836d204907260e381c902d230f26d0c02f0f8e1f0c13f86529b3b136c73a4d95871e0efc0f382409af310046a94d698c3e35863c6882c9aa71e3c4174c4188da3a2a5d6cc411759354641c87c11cce00bc3e287c10aee18342ab882d1d1635360cc8bd09a6b20e44164d2d858201e2690c0fd0aad01e601780789a1f00bc3108eaf002a004c31a8041007e0d4a681c13f077d33ee80f8ac299f31ee47664ceb8e424072663c3751fc131ae1b08df294831be47434797861229023cac79501121e5a615ced71d8929763dd8a5c97f71ccc71e4265804e09925f6c03b20612e862b28e02973b15bc7b74b6f80723bca54ac37b1fc12a461b98ba0951b02447bd4a89941e3bda542c6691c8d2a061b690d094f30dac87d4435886a3b0a53ac66f1a411c963e7872494e320148404a698ac634c2532c80721d10d0e04a834292db00ec7f949558d063a6a462c8031c3d1c9e3438d608b13201473b44a78f0e3d0a23cc387211910ce05a8ff6816f19fc7fa4097805e005400980171311023601780150026005c4d54065816a019203ec02f0026005c00a872680f700bc6634079802a2552030c36f213500be0468a85094e025c03e807b00f200bc7b383730fc626bc62a8de4805f00bc23c8a9500c229a41e0837914e900be0178d0e81170dfc1f8834a805f00bc53c808d150a1f6c17f843280bf172c714402f811629c423c8a95016e2a042c4808d150a1f6c017805f0fca1c7c4d789b51842318c37686e50da6) (ReplayFast.packedGroup 6 0x76c0c186cf15b5060e0ed89af18aa060c5708c730e3e202c2dc89ad18320f4440e85dd0d461f143e08d351d022b4a639c18315c2076c4d68c1907a2206c3a886a3135e31543e087c318e62b6c38984a1220a2b4a639c1db0d9f26bc62a86cf19da2b5a367c18315c20f440ed89ad1832206c3aa86cf15b931163918ada8d47076c4d68c19135e31540c18ae107a2053c3e087c31a6a2b4c63987dd1036202c3a885b9188a06547b382bb0d461c546bf8f3c98e71c7c69a8ad303b626b460c818315c20f443e287c10f86206c40e87510bba35fc56e872315b61c5415d8c731ecd35fe0c18ae103b626b460c83d1103a177469a8ad30f8a1f046bf8c73832a31cc2d84d7f829e060c57083d103b626b460c881b0ea21f743e18f67057638dc56d86cfa1961b3c56c4d35a20e076a622c7c50f8231142d84c739b16076a622c1db135a30640c18ae107a2311251ac2790e29076e0a78adf146a1f8c0ed80870112060c69a8405029e2b7c2b88a9d0abe31cc7194d35829e2b7c0c18ae107ce3adc37986ed1afd31ce3e280f918e5076e0a78adf03b60d542af814f15be1f1c69a8199031e04ec0258eb91bd63ada69ac355029e2b7c3e38f6700f634d41a780f91c67158c5684d7f95ba2b5c3708ef69a6b053c56f8acd07d22d5a600c76515b528d60a787e115bd076e54e837b06d22b3c7b48acc8307053c56f81831a6a184430f8a350fc20fac0c185dd1a6a187c568861b15a614040a78adf0c2228d46008adb15aa0f4456783fb159a35fc5ab89ad119a15044db8965170a26bc6108a6b13e628cc2e58a011c5214ac398872f085221e40ed887c9aff0fac0c18d350c362b4c30f814f15be184451a8ad516ae35fa600cc010f821f0c0c18d3509b620ac389861f0c362b4c0a78adf0c2228d456a8e590e3e053c56f8d7f8fca26bc69dcc551cad34d60c1819d1d5922fe45f88b883070fec69a8add07a22b346bf8d3b135e26e462a8911130221bc7198e6b07fe0ff41f58f67159e42740c14e718446089c101418395ba39c46d98adb14d627cc3e087c30c8e202c38f87390e261c54431848f0942127c14088ad15a6020c27d85950b22027c0c181469ce32b6456e87c50f8216e42e08ad30b5a2dfc2478adb13fa1c8c33786fe9cd72b340a78adf1cb30fac5ab4e33959a34ec4d78c551a6a38cc56e4d1f937221bc4d78c551a3e204a719c6d316fa2b5a69dc7c11afe20b40a78adf0fc61f845ab884107e634ea6bfc3eb1afd375e0e086609aff053c56f8d3516ae1f8c1618add135e31541ff8f670f1a397456d4d359d2e34d269dcad5029e2b7c3e2855f0ae628d42ab8a9d0aaa03dc2368f669a6b1f04416883d15aa053c56f8cff8ada425a0edca5d066a0cdc48980a103b62152614c5950b22060c8614c0187f62b325e7c783105928b60cc80bc829f1f640a78eb487cb0e8c7384395832606641df414f872a1f643eb8ad7029e2b441f28ad91ffe0a8457043e58fb2053c56883951cf21f640a7857b15a1053e3ec839507ca2b6c3e287c1145a1f6427c87d715ae1ccc40589c5127a3004295814f179e2b820a7c7d9029e375c56a83950f8234d43ec87d715ae1ccc40589c7133627146b18d1309f20f9456d8a6b13e61d4477c87870f1a3d9c56c81750cce383435a8e5b0f46069c74d4c018fb21f5c56b8733101627146b1814f072a0f9456d87c10ac214dc56a8c0115c235fc41c8ad9105a199c69d4c018fb21f5c56b8bcf9ffe1b7456c4a2d8b72170476c8ad31d9a16c23bbc7f10fd619620a7c6dd029e1f643eb8ad7072a1f0456c8fff1de5053e3ec87d715ae0e541f28adb0f823be40a78ae10f1a3d9c3bb894b87fe20c23bbc7d90fae2b5c1f28adb1df2053c570878d1ece05d41ca88390fda2b5472c8bce829f1f643bb8acf0fae2b5c1f28adb1df21d4439983951ffe2b643c48f6712962b340a783d11e62300c40f414f8fb21f5c56b8fff15b21ccc3e3814f1016271c4cd8d41156a0e3c719414f872a1f641f28adb0f8a1f042dc85c11db22b4c2d884a30326053c711807e92971f641ca87c50f8230042dc85c119fe2b4a3bbc7d90fae2b5c3a887330eee2b84495ce5110311dde3ec87d715ae0f9456d8ef9072a1f043c6883b18523d9a1cac7d907ca2b6c3eb8ad70bba39ac1ca875109c63be43bb8f6715aa06740c8892b145a2b743998d8f15c21e1c30e862115b22b4c568894b1046395c21289c7058e36464cd87a29297199c4a54a2d8fb20e541f28adb0ea239ac2ee87791fda2b82495c7d9072a0f9456d8e6b0bba2b3c5168acd12562b743bc8d9115c124ae3ec8acf0fae2b5c1f28adb072a3be43bb8ad5145a2b342718f6702ea1d4473585dd0e6630045708e870f0e18743108ad915a6204c5688667137e27242b08de3198622444b28a0108c2115417c892a9803202c6008b649df31e2c3c7877d15b22b846cecfff15b928b63ec8acf072a138c3a88e6b0fae2b5c3e38a2d15ba1ccc6ce89c71336350455a838f1cee34b47b382c3069539de3e3819b033a0d326cecadd1b6a2b5a516c32b072a138c3a88e6b0bba1f641f28adb0f8e1df43bc87771ece2b8456a819b033a0d3440c8a2d13ae15bc0d78f54872b1f641f28adb0f8e1f043e18ef90e3e1c4c73b84db072a3d9c0cd8d9d159a1fcc1a64d9d805e1f643e087c307ca)))) (q (q (ReplayFast.packedGroup 6 0x2d048658c9114813d8e5a78f630fc242865de8e8c9e9f3d3c5a35097966a1d945995093907a196220fc41f0dca09a2848cb4f211a2cc2847c7e1168138ce5708b4f15962cec0ff81168817293c5948b4115b22c3c2058e32a0ef41dc586495395962cec5a18ae112a62bd2831cb4d162617a4596441f883e1ba4134505f969a2cfc6ed8b449beb384c59a866f166536b65988561162d107e13486a50cfa417c185880907a2113420f861509b6181439386d31b5a423a6dbd0631695107e13486a50cfa417c1e8844d1b6e121c23d84850da6416c2508df509ee107c847cb5120d6423c83187e1135e26b46108c192122206c6688a58a123017c5985063968e418c597508f96962cb4846c5cb1b9137d61858df4a0b71c9c3ca84e49b6f1a9433e830b101236da20fc6590cb6107c82d5087962a17a45974b5596aa2ce27b1cb311ec62d3a840c969175e30644da87e1168e3efc5a750778bd22c9a83ac5cb164d41ce5868b131a162c42836d06d0ac21594553506d961615bc551506b96162c4c58890638b96372a5e0c8091781417e82f86a90cfa0fec18580890da61bb412283ad03dd41861788b88a0bf186c40483af196616ca5caca511729417656f8acd15ba2b6c56b8b571441416e00e834188b61ba442540b786821d6c3aa80b71311415e1aa835d069e18d2829d12512cd1c662e08b1c8e2f1c643e487169217201c485504583fe0dac12e4dd79092375a821ce0d208330543f1503f8ada158c5988603162d37c640285111be12ec62898bb0a07708843b486b6a073183c3058ff1802a3fc26d4c66f1b5140d63bd877d1c1540c669f852909f62c227c4c36f1eaf32845be4c9d89ea3272757c7871d5d19de62a8e5c847f19dc36686d5047d3abe3ff88349cf70de47764d0f81e20ea24aac4030c2620d2365cdc50e42406a361c3bf05260a0a238c4710c42187c361882710461b2c68787d100f91b2e310861f0d9608f44aa87d1060e11d43664955847a0d4c10a855312a91b2e1848013047a1a8a361c4710c3e188436180fb0612004c2008e788d8733f4238861f0c421e4c3bf878710563abc6878e7f1ece31cc00f87d313420dcc3da855f0fd226bc4b58dc50da6259a238c6c308e236f2361c0191fa21b0c20084031f111b0e7e88309106a1b2c351447188e220d40ed8f571c4611d42ae8e7b0fa601041a944718802100c4128e7f1f121b0c041868108e20d2436646c393ce1b0a813c0f90af2321c2ad8e67105a100c5e850258b7633da80ec0f907120d4280bc23306a53fde119835088e3005c2388e7a88eb11d40214f5781fa3d5a10ac9bd06a61a8c7ab82151fee00fa4dec40313794056182834aa01f0fdc00a500381fa0fbc1a94ff788ea1b327fac16f01b13fce15a87b69fe3004c00b89a29fc3138c0ce82c300293f4607d850f0ab93ece1f7807b05fa0dfc1f68e0b069d3ebe45d887c9f57188407e8403010a388c3658e7b0aba143c03f4f93a146272a7c4c47508ee004c0214e7f84761a0c00a87911cfd3dee00b8013002a26ca361c07d0d861f3c2ae4d91936a1c8c6c84f738f0634b21e6c3cd038939264008e489edf21444184f6990de3bb27b2c7ff0f1a20d22e1c2fd0702369210ac6830d0200fa06bc5c301ae019c10a4f5d847a10040ed87c90d993d6e200834a9eaf1e443c98e0a9cf73abc286855c8edb0fec73d414b8c12052a174c2b305d11dae3b6876a9eab158c27c905b19cd3d36462882f0f06382a205c5670b96203c2e585e9138a26fc4e48c9f183225948248cd1081618fa7a2c7e30fc2339c6b783550abe2c345938f4515820d9c1bc8aeb15fa0bf419180f91dd637ac627807a9e8b012c1e08afd06c62bac4a2832301f206e41198c4f00f13d0e3f18ce71ade0d741ba8b0d164e2bac85f8aa88b2b17042ca43cb879a0f2c0344f3d8436088c1918aea9d4f16c445fc14d00d108b60888411063243dc125822d117e0812358c3d70d6219c47534f39921227144e9841108262034407828d173e05747b946638cc6403c32c4ea786ae0bc440d89d313a2276447488f518aa21bc19a8337101e203487b831b043a057c25e8ea6833f06e420180f5033d376e3b28ddb1a3109f613e80149e6b1f2c7fd882f033a18441f980149e631e4c4174f29878a3c7e1e180689df31f2c3e787151def0a743a74ef38cd233b43948bd4970322445c045098f961f3c3c8883509be1b32017c02f0a110036017800c93db00bc4f649e7805e279a4efc02f13bd242e017890a8feb00bc3fa4015805e0052009c02f0025005e01780169d5f00bc7574653805e194a327c02f0c9d0136017804c97a300bc5e845bf805e16fa76cc4f9215241225c4c22317121f8a4a2c38d12893b361b787e28d1319a43444eb582ca0552756c38d1dd53a6e33d867d13493a5e01780171eb53a1e40287129c3300bc30d861d1c313a060178e810c42187c0094a7990ae2e641798a789d0300bc310861f002a3abc4d24e79905e34b41a94e6b969a0f5c5814e598f760ce265ac02f196938ce6b789b712ca26b460c89af18aa17a427c85670b9634742e8863f1ab63c7440e911b05622a326c5c5cb1bf135fe0d485eb1ead34d62aa855d0afa03fa034c02f00d131ce01780171eb91b3e3ad8d1c829700bc03485d7029616c2351c0fb06a5076e3c988348307) (q (ReplayFast.packedGroup 6 0x265c3d18df9168904f609e916787fa186c00b516584f21c6a7b1c3af0b6d04f60ce83d11ec604f400b4daf967636bc5a6451b833a146a8b1c69f0fa942b64d7896b215930763e886871839458640483ab87561f528afc61722ae2f44416515d8c361e344ce51578c2e42da082c26908b61a7c36986ed0dca041474185d700d2455c8adc80921aa09e48acce370e3612843cd51578b720f4465a91570b3e3164869515787ce45568a9914d9d72361a7afc3bd0b6d307e0cc8e0a8b3f2d3c5a38ac916822d2c60f8af2820b09a422d86e50dda1b4c242847b09121a7c3528487101245340828e830bae01a413c83ab0e36167c6e7410587f60ff41f583ff101216e42268e830c0e175c1d587d50a26167c0828cb5074e03640e18661104a13948a98f7b0ac63d7a8a9cb4715922d045a58b050e4645463a98bc6a29b185c8a64e3989f238e28a7c5991d0e138c3cd514d890e11ec85b514b8bae01a2846c0812119451e56e8db315b544961c09136a22f0b0c416508183de02027f9c5710ac62a8a7afc4f71b9138e62b18dc899d72b245a588711609325e2718016983b02f403f481185863fca2edca511021146e04381951c2216da1dccb3919862d2a15fcc9716710ad65618ceb166504f615a82c3011206742ee85b907a204f4313864b0f6e29444058f5f224904f615a82bf058617742dc83d10c061b342ed817102da0eb48688e3914a20d5437987b7027a21341f68ea2875b37d440589c5137e344c60c8e8d0d2a425c40d42698a3620141d6869f21aa09a41e883b9183a06748a284870da61ba4372845901061e6c84091170b4a451a60ec3b90a3620141d6869f21aa09a41e88df117623594041803f0086268c37484870da61b9474b855b012e007c4d9875b183a339a1dcc3ad0d3e1a9428d914b1056420471b85a50772373a8a5c3ff07d60fec28d8805075a1a7c86a826907a237c45d880830082010c4d589a9094e1ba437680971d2e256c1b18b890042452665a8f66a28f45143da513995e22b1c58190e515b9254e4a98b4ca1cf0d8c3f143ad8a36201465990e7075a1c6a899c6ef0dba1e6a88bc5dd229542064028e870e2e1f3c1de85b49f8f142c8994d65832a01fc28985b08b5f2ce45a791171681146e28d86e90b5d307e8978bc19aca432a2d7c2690a36307c40485af07a2451c5e083e71f8e45242ee9145227242048a5c9a5134626cc40e8c1b9836339a8a4cfc710122ec48708511224e26944d189b31342010c67389ad1832206c8658751047e025a7e3c50b21c2177430186151fe2005c009881d134a269c7e389d2a1c320245d891390b592f068a385af1782101260fc8090112448c70890e097831a9434f9147178216bc1e883f717e232d436986ed0dca116460f91458026136c7c84c1f934a268c4c4801f228a3ae460f4f919012144c7c84bf190122fc28a3c5af089a0ff45e0861b211b181c30b8e19002e3dec5a8900d09f242325e0c809176244e45e0422d843a08b28a2cb510c0a450e2b18f7aa2832cb45948b2b15d244bc55f4001800227aa89fcb490e462d3289ec9a7211a26922d7c0871c2216ba89dcb0121962bfa51eca3d0fc144e6708843b010544de17e83289803300456c513595ea0d7457051338c2a005c00987b4a25b02d408050818a224382728cb3b169219a4719451ba25a09a4899851a9b63004c00f451b9b62420428d85dd07a21134728451b901232cc5d885ad0a22268c28d8966a26709a489686ef210336c465985af07a2113489a9133227220245d885ad0a22142c89389a51342259c00f8f7b1a16158c8405133889a44cc2ee8f6300263a5c31a8e390de60d9c63951359b6232cc2d783d1089a0f9c89a9137227317747b18ff1002e004c4d089671f9e007a89bc30510122ec42d68511007e269402089a112ce007c1a78355144144d622691330bba3d8c009808d1d2e1bcc71c837918e544ce4048cb3089a2ec42d685110a16449c4d289a112ce3dec36c8ce7177a29026d8c809196616bc23d844d07f644a431a80170026382c4d0896718221ca47bd8db112d22ebc5f589b519ce3a5c37786dd0dea007c6398097225f088c5cb512d901232cc134912321c143365ae8af306ae2c125aecb5716b938e68668e8d103a274c64f87e31c7144ae3f587d4a253186c2d691278a22144c0414f638bba18543028f6316a220744e989d1193e31543f08b39168e362c5975125962e2d3c8928bbd19cd449659d8b491a162d326dbcb51162a13e46db51238a22144c04051179ffe2d2a728ca51180e394440e4c0796762d346038e8c898f2cec5708af515962d0c74884c6a1f7274c64f90d2883f0b4c57e4269883e2024134867d0d5243a487d801502a206740f48e1105021c5436986e50f3543ee18582bf21ef09ec0f750e987fa0ffc00a50e790121f3c870c3af0b69428685090d6a1bf2b045998b3515d6432c6b28ee699d72cfc59e8ceb15fd436e55d874d15ed435e565874d160d435616182bb0e29434e75b87e2a1a332445a750cd92d22ebc60c89b5103a1f8c5a745af833a06540f4c5af0f9616ca0b4c6cd03d21f52007c00f0fc1036609c813b02d20362861c66f0d6d42f627c8b12a16f142c2aa50b59002186c2d950ad9bea42a634c8a4115b607fc5624e39968e38e459c50a78e522a42648cb471672) (ReplayFast.packedGroup 6 0x2d748408687237d2d760a888091c4a455c74b8f6713ce2d742c4c589177a1f8a606d0c9196a2f5440482691d4e16c40a885ad094216cc082844d10122ec45df83c30532303434391318fea3a7400a4c0d934a267c4b3898912b641ac0ff8c0ca1932f5413486a5177e373a728cb4f207e3942691d1c5216a348c5a350b5a0d626bc4b58df521524712835ceb90fc53a3676289c5137e344c60c8e8d20bb04f440c4f1fa0ba3c7a5eacbd508b5416e5a38d2316713c7e528911097ab202435282690d3e27945ea4423992e1f8c4d789b5135a327c62a8bb71832108c09e881b0682430c735caef07ae2c02211ca97143e297c5a18b490846430a708ceb91ddd2f56372826921c23c1c7c889a5020a32d44cf8dc5134216cc4c485dd17aa007c4d187531ddd371601f804106aa0d741a889a897931f541868bc897ab09a4870844d1c2218740a9908c979326944cf801f1346256c05b899186e63bba031c10508f6018a3aacb47166a2b6c56290c915dd16ce369845a84731a0c87b8239002902ae1da80aa84d309a422d45a785e22bc46e28ab684d31ba413444898e462f5472e426988b6121c1344423884639745a644238eaa205c79c8b02881739ac578434195fe0f5c57642698da609a2149c9810e0109a6285851309ee1aa434f8cb5020a113423d84850dda1b941348341084626944d980bf0ac6003a134c50b0a2613dc2268b51227a142c5a887d3089a12248d0840b04d21c9c8358db705261f842ee9130852720242d9905b02a2464a134c44d0a162d448d087d31012123c2d59177077e1fd413582931b6e04f403487e1078a26bc13489810cde1c1a244c7d3101212242d285a70e4e42d41df4489901220c4707885122ee16cc0a68f1e88471bb4244850b0a261f4c27b8cb5020a11341a089a5133e010401f89b30ac60d4c00780cd132204d40e083a701b10d0637286ed090a1f4c354869f196a202408291d50682181430485a7179200521a0c4850cb619642118340a3ab1f4c40486070cb620c441a81a110821d448bb87270b660534034827503de086c8e9d1531d721f8c4d789b5137231545db886f1bba39748618b3e9bbb2d145808ddd158945de3e9880922ee16ac8e8c281077d437e5758afd07ae437a8e7cafd0e522c028e3c7511ddd46de6fa8a51236e1a545d789c71d8946de5288b33166e2b0457e8b3520ea1d4c16985db236d348e6918a4084d32d1c5808ac506f209a28e2cb3915822bf484b91c4a327005411b90f69047269401f8081010601fc8df8c11104539565878abb15ee2c4472a8ae499232c1464883d715e542868508b4ea2db2ce4586856322d942d61db827b232642d48e351cd938a358c5cb51cb9cba2cfa8e4cb43169a2b2c5838b49227e454287bd0f70029471e30e8014a38b0de477750938c0e424a8e1c8090e4e020c8e0ce871f3e1e6a0f4c1e9020146fe040808300fe28f2331c663047a0d2a8dec75b0d7946ee55a8d671599364e4028f9f2242364a331c7f90722198a8dcc2fd070a44dc3ea81e5145146de4cb87a2a36b0b4c5fd51b38b962cb284cc801107242628d8c7e306f246be6738abaa35b142c30185aca357133c74451a982ba1062898c9af135a308460c881923521d945879131165146a658891311655469e03c8e0b06a1469639187a2a347144c8ca40b5816a00fa622cc4515b94686797909083d3066c0f4519f852607ba843d087169d07a60c981e8a0d713dc2858b511b6e1f84848906b136a26b409e8bb7183234748a05121900a1284890519d84fa42028cdc27d03dd447e40284a1223d4666570836f160d3c6678c8b02a32f201425086050b59420671b8d2d21021e6a708c8010b6216d430d8e10a32b1f4c1a98079230e01028c9c801106a45dc2d951918f4a0a343d0518f9fe62c542b28ab0a31b2bfc6ee8ac2a3171de441951899dca27ca53cca7916e1461e3e9823706a546165958b971651460e3e98e9d22453b5e76b8a7ea303172c585508d8c3642328bfcfaf0405107e20f8ac0a2fb02c401f50538b962ca27cfc713057a1c6a51ec013147936be59d8f9f1b5d28f604b801520a63fc2411c013002a16245de8a3c8b13004c04b801512ce007c3998e0280c73abc33f858900c6187441184a71c6e0ae403e49e793ce44b6119834b06a60e34896517b95d63ffc57851799ffe2c0a82ed0cd20b945de26e8e10a2eb1a1c13e8e369a1f0d4c1a58d0f007d30365de8c0ca2e715643ea80fb0d0e00fa8b8c34d069600fc11b8e0aa2df07fc55b49e78026279c03c8352a2db1f8400789af09f225ac5868a4116214586597856f1561325e5ab90cd15992da659d8b491d1a2db46fc451b890e121432c443985c21eda134d0ff1655041664b8511087e04143529160827b04f43ad8755167904f659f8765168904164048c970872144428d843b020a09a42dc844d0dde1b745b4813ca2cf18142724c97820a1ba422d43ab9bea27144e38d13130a1a5459a8b371d1e2cca09eca5107a20eb2082c105027a1a944048511087e0eaa5b4c5111012459c7b1413d820a04f421cc43f08761444404871b21aa2da41de85b7033a325a09ec809020a144428d82690912121c242843f087210ec226813d22d90ee659c8b470cd20ee28b6c51110123d8a8b5ca5122d22c3471c8b38a2d31a545d7896b138e))) (q (q (ReplayFast.packedGroup 6 0x18e40482b500c611ec06f82430b7211346598fc308b6121c36c85110aaa37cc2eb806922ca0ee4528880b138a344c64f8ce720e50ad636980de820b38e458740df81be116c2888243020a0eb415a8801213237ca15ac06301be0eb437a86ef08b614442428fc3196611ec12185b9020a11344048df30b6e175c0a8806922ca1e54272801704e63ca43ca8a511bea2da42ed813d056a25d44cb86b704360b1416391690f462cda1d6c809020a018c06f845b0a22090c6f9847b075a175c0348cb30b6e3f0c2dc844d02a245941d98f29196a1f745b08f1f07710ece1d9883d194a005a1d6c06301be116c28882431be6175c0348cb31f8616e422691651bea192434f85af14a2176c5b4880b075a26bc09e89c50fc645ac68984090d2a3ca457e469f9e52018c06f86f31f8632cc22d8511048637cc2eb806922ca16e42268cb50c97453482d464980c6037c7e18cb308b614441218df30bae01a48b28487090a11ec2dc844d1d162fc42ad86490b5e176c4d787e3078e3ca464b46498a2216dc2198dd70de6428464890df196a42b486945979bd6469a06fc6e901bd162640487d30b4240a206fc0df0dca1a7c1218063020a1134243847b090a11643769157196a165c8ae8e83101238942dc85d700d245942d180ab20520c342c4459b9cce195c8ab40df8dd2018c06f802e8b1301fc2c440df820a018c34f86e508b2037c65a86ed0b2f16e479491548b133a5c71c8f7a887f38e45a3443b9002443a1d9c78310661ecc27240df901245942d184a10156037c81442dd808600fc2ad42438486041416e90991d06018a121c0631d0610ec1d982dd00c616642ee85b9089a116c21f82430e1a1b745b4905d0bb6274221dc6e905b90ece37782dd80c63a0c21d85dd00c616e422686070c060b742c483b916d238e45888b131f9e2c3216ec0630b121bcc1d982430c9619242eb806905ba1edc3c0843b0c0e180c2ce859b0b7204142269029078e3ca44768b688b1311641d9443b8766018c5c98279005d0ece0318105196a166c2cb85dd089a116c2c486e50da60c3418583b300fe4232055c30b04ea0efa031c063003a144421d843f187a02ac87047f18c2a186400b42438c0a182400b40ab9e52090c031843b181a10fc61e80ab08b21bd422686dd236d1a962e58ae88cc7172c595424380c610ec21f8c3d020a02ac6068f290dea144421d88091efa181400b90990b6a05342ee843f089a090c2428ce10f8e1fc43ec86a5180e4174331882299c320242ee8b610faa0bfc3528823180d1a9652889d313a2344c62a8ce10d4a2cda670cce118f22b6a352ce5d1669090e21f801d0d4a1b445b08795048601a413982970589338663c8f09158930f640282a6981b1bbc05548ed9bea0bbc18290df2152395447689688e1b20147cf40ab80c61444055801d1be243821dac7cd1e190eae56d8b01165630f455640ab80c61444404843b0b6a0eac055843f076a32d43ee87d4815710fc35280aa8757018c21d843f10120a9c28885b5029a1c341d58f29089a338421f80690dc2428465a88090a221f745b08c0c99c3202421f85110d4a1b545b08069196a30345a7903f226a44fc7394c0d8bba303456f8b4715922bcc5a58d3921ca0f0c5824c0d8bba434c4d68c190786208e40e88231a72102a1d5c70d00c610ec21f8809054e17742268e8d00c610ec4048511075616d25eacaf307ae2c125d3c23305892d6e5ad8b5d86c60d9c55c470d8db232d4031843b0a2220242da843f054e1c342ee844d0de639447948d2290472c045b28aee8e1b202428883ab876a1622153c5111efa44847cf801684d32b745968b1323662bc45d38aae80c70a9c1348809089a018c38685ad177e123c36e86ef0b1229441d58ec48e1b202413480631e0e16d41da858908b51b2641b88c48b6704f440c8b9513a11626352916284732b8456c8ddb15b5018e1538269101204140318bb10b5a16c47538bbf02a20edc14c8239106220d4386912a84731bbc25085890d0e08e48ce45898dde128404091331c6e1a7c5ae4063820a43242c482a7089a16cc0318bbd1312007c37489670cce33822d9c105219209a42d988231f221b245aec67f237d208e65985b3820a432415382690d4a1a7c368912101be373a2c4c6ef054f2f542d98269101232d4082844d16ba0a9c8648c0d08f6208c3888f911efa26944cf8081010637142c44823889a43243548607177a208a606c6f3020a2f545ae90c9054e09a465a8c0ca193202439385a92261303660687d10e223e444d2899f008200fc4ad896706a607fc71589a88e231f4440485a90e21303665986c897930f1403442a78dda0a9a354c8090d9216a489891210bba037c1df827904fe01a40b783b3219245121d9c9a5133e262400f89a31b8a1d6c77740df861a0ecc04080de854f1a7c3528b5d17aa09a44048cb5020a1aa415386c90b5244c42ee8dcf061a0c141d989a513463adc8e38e368d93202436442a784d21a7c3528779054e38da354c6a90d3e1a945ae8bd50b6609a465a8105089a44844048c0d238216a45e49131861647425e4c5dd10122f22864c19b0179303630e8bbd211a0c2c8984bbd8c3a0c340a98a6522892d765ea85b304d2202465a8105089a16b42d88ea70942432423d8487181a1bcc13c815110122ec45df83c30532) (ReplayFast.packedGroup 6 0x216c13881de9d1b212427a85750c060b8c745d14b0cb139863f189ad183226d45db89af18423bbc35a8fa51036133c0c48e4b818a095a708cdf51c222b0c56c90a7166538464048e109ba725d44d789d11a321f8c865821b06aa374a708c7651bea38447258d03135e27443f088190abe2d448c785dd09ea375a725c76514162a0c5608ad7161a0dcc7a18ed909f2158c77789b5135a0bd463f85fd176e346453a845f16dd38463b2850b1c2225d44d789d114ea1f8440c845d0abe392a708cc551c2233b471fd075101d384628587650aea180c2aa823908ba2b5c53a8c151e85192e0ff86888a372b046b38aea8473260462a8df904722f62242c0bd1cc20c1405e8eb920d626bc4b58c55196e3a2c4da8bb70c96346410d87651c22398424283d10a360d2c1a983a901f233b483b451b817a41ac4d78c551d7225ac65b8e8b0c9639844da8bb7090a0f4427a851b1a3229d410d845d06960d4c1d4812d1c7d3a2e6fa8b3515b62b1440790a91d0f07fc735c5270641192e6768b328a3702f422680df0c9642d43d785b90bba146a730d06b135e315424290df19da39aa05ec8090179395607d8469008539465ea86031ade2caa718c1bf00d1389604386091c2937164c289d49a4703c401f4ce199ce2c3a5eacce7162126ce33886b49333380426789991ac629d24cfd0ed133e08dc8ac44838aba120c2ab416782ce16da42cc18710b1267e0f390ec93230dcc1be8a9c931308847ce485982fa048205ec0bd0e3e1b9465a8f290dda1aa45a08b4b169e2b248338b048d57207440c840b0eb60d02354ceb922211a9e5ea8b4e8c93172c59843b387fe0fec1fe8013076516ae0a683ce87670f441fe83ff076516963249128876718d404b8e9718e60ecc7b345998c362f3a109c3f9201d05c618583bf058a054400a40bd80c61b9410986790b5616640b886a71346144c05e911f0b4a43540ce8ff08d4f144460145998b32447c35385a5996a1692353d0d5033a32422d5c67906161c9c1408cb3094238dc10680690f36053486a91308b33166428885131349166660180bd134905c665a82130cf21b940b8911f2382166425185a521aa067404b9145002a007c3ad86ed1321169688f91c1094616942cc86a882e305c410986790dca1f8c35385110a26470c25085ab13122162353c6e50fc21f8c109867900c6300c05e86ab0d4e2164106820b1d4e452c8698bf116a121664cf83730dda256a355c6792386128435587c71966267c03f8081007e010482b4171842619e43728063135a30644d981710a22144c8e184a10b5621644c4c281226238dc86a879a90b3144428991c309421f4c0f8899f010200fc4c4801f0f361d6c71b881b13c20f441338e2b10b105c603186e5042626cc33c80bd19c208340b840bd861a054c3188bb10b6e456c86a84a100d202f40094ce180c6300c04180810f3638dc13c8170936719e44d986aa9807128c2258e8709c247024d9c7c719661f144d68c19180626ca659c727050207bc2508e3705821e6a601c9af18aa30fc5d849b3936612840418e611d0d26ce8e084a3008601fc040803f1312007c840855d0eb609e44d98ea71a3a452c806421384261b945a7882316922d3433b89af0fc60dcc3768aca96f3300c40d492d925a2362109ccb504252dde234844a84271bb410948bfa17e2a821d5c45d1af908e62dc848f0b59084e372813d0756084c33287d10cfa08e40a98631077e40a42ee826b0506417415c89d3193e22fc5a58489168d22fe77790d306aa0d2a11cc2391d3518c60a98bb1205209ce8a58e82847319f433d87d10cca0eb44c4804112b60d4c634863084271b9403182730bba08e435589e107560a64109830b077e0534794847a847341744e88c55075608e45a58e5d168d08e63e3905d13a6327c6b1813d1dde434c1aa834b0436417c11c837315862e5c56242738dca0eac031827302a2329435589e11e0a0c2c1df43ab827a32cc1d5915284e709cc14c8213061627841df859f82ca01a226ad14b0cb9108e5bb808284e71b9403186ab04e63ca48a943ab87a20f9c2cf427384e622fc0064273827a32cc3e3879500c640a40a984d5011209cc794884b20d6384414b89af136a26dc1628c2118aa2edc655821b0846464c02083ab23a6455479181a10b72348c32ec65f091619721d5c7c508d20eac74544d58f8e04f4659902902a61f145bc827503de005410d83c3109641ac70889af136a26dc6108c55176e32ac67091d322aa3c8c0d085b90b5a135432f8d23a30a418a670c7c5188211b41d5c55f0afa15d42ae80db075634646fe4b798f8e09045bc8097002e382c63989a106a619bc634863496f32de40414cb387a2121440d83e721f532963e287c70b6240a401749918bba00540098f671322256a05ec199017932460098e9682e300bc75340bd82e202f261ec3051c6130363be827f1c6d301e0a88e830b612da63be8da091db12843bd8e86904732d4570478198b235ba386d053101d1a7e0f981df85e6087c0ef4649893a020a2edc49d002d121675c906b135a327c60c8484890f0b8c0344485a27612148658a87149e283c79c44859516294c5098f3888f70a641e743b9933e26a44c489a512b60ece1b39060875b19ec33e803e856b2d0453a8b4680c7037c36e80628487144400b81510b6d)) (q (ReplayFast.packedGroup 6 0x26d45db8c5503fe191c34c8b9910f221f4229891f1cc23bec834885a864f26b460c89b5176e11ac4d7896b19d226dc6558c9f0cce21dc79c8acf15c642fc55080cd17a50b3633389af12d6392c4d68c19136a2edc2358ce918aa205c0c48e0d0d6a00e426780a4857f29ac1b98f26814b3b0c12b4059817a03745998ac10bba0a944d68c19014a0162152c7e10fc6339c2af857106ce2c345548f6d15d502964d789b5137231545db886f014a38fc33283270ce619c43dc858b057e0b3415243278ee2206c1ec8f04859b177440284bf19120bac26984cf07a22c3435e850b0aea086c1118aeb05fa42dc35180ef0faa0d2c234804301fa0c9c8cd42bf8bba446c0c485fd10362c343a88b6f15fa0de420942a589ea18ac5258a831416177412b888910fe158c126891910b622d402b805b08ae003c0618aa90366160c6eb8afd06f2126a052c9af18aa38fc2ee84f5014a0de41be8afd1552094e2c18dd6814b162c5058a83149618ac052881b0ee232244dc886f135e1774129824d050a0b3457e88490519094e40d87710ea2322431589b910de26dc65589b5176e292c54185dd0b162c3412b857516de446c6e98afd082e2bac85f90b7155211742b886bb04a62162126cc5514962a0c50585631d86174c15f81498976202a052c9b5176e26bc610881703123e9435b86b50442133c4b68257122e3ccc2b18bed08be244c0528d311c22003a02cc7dd15ae3d0c4d78c5500b238fc7a189af18aa191c33986710f761ee433289b5176e318c65b8c2113720dcc5258a83141617742c5844f102e0624346824d07ba0884152898915d61af412c8bf103f62c3429f814910e621e402385d31ab905264538855029202ba346c2eb099e2c3435e8bf104462baa227cc9f06e6292c5418a0b1e72206c5c48afd0ea22bac424830507ce194c13c828d9c621352126c6730ce21eec0c488890d1a216a02ccf43135e315402c8e3e836b248473040599e8626b446689b5176e26bc65b8c55193e26dc1b98a4b1506282c2ee86f90b1618ac1468afd049a206c64487510ee22dbc58685fd0ac613e476c8889021e0bcc17a892f00b2216c02d81fb036a39ac40740598ac617f462a8c211d8601642e9844e96df212427a85751d1a19643a2914a849b205c0c486b70d6a0884126428d86e63ce440b83d903121ad4126cb6f099e117c12b40dd817a0374126828d17a9037e2268d7101bd2f565628b3d166a37d45ea4291852230b25eacbd5135a306474b4bd58fc21f8c7288bd49d2f207440c8771191a284c5298a8b135e25ac62a8f6b1c9610fc1e58b0093bb3f7c76c8185065e228a43bc6031d2d10fe32390a4851b093459e80bd166a03746fa843e818b0de42f785ed0bd20a3440d87711112248473080c5081e2772146c3790bde17b440b83d91f4a3a2444489dd03fa0a3443b82611a36011a21fcf0b135e26b460c843e9e17177456287e10fc62f562af836706fa2bbc5568f6d17a910fe21f8ac482e320240b84dd3935a2e144da8bb704461aec19d845d01b6156a21fc9b5176e11ac4b58f6b18aa17745098a531516392c21f835506ce0df45778aad05fa374c6448ec31f522c426e9ca1314a62a2c1e888171dd61ad458884cf1d8510fe4b58e4b136a2edc2358c631ed6315461085dd1426294c545879d0b16374c580843f19123b0c5888e97165617bc744807703ea087c46e8fe29d8717f45b8864717313a5e42484f512d63dac62a8e970aea1c7c81686589d1317bc062488b9712088c17b888a887f25ac7b58c550c8e10fa6e9c96b1c9626d45db846b137221bc7b58c550b16191c21f8dd29cc3002410f84630d75392e22a873d0d29374e6448c550c8e284c5298a8b17322a445b84bd38ae20472445c6bb067614fc0c38e4a887f284c5298a8b102e1ad4730900108aa174c21f424d81ba02f41268ac31666340c4d7874d07962bfa29dc5dd0fc21f8c2af836706fa2bb45558f6d19c1093606e80bd0eca222c126853b17973b0c40c453b8bba3a943f0855f1a0625d453a845d0a6e42dc55d424d8a760d9c1268bcb1ba629ba126c7651032376c4e9824d1a261a225e5c36706f21d946fa858b1a0625d44d789d114ea1f848658f1f12d22f4c26785371d120aac5e58f0b085e118c24b8927123d3a26267803b1d113c7e68c824d0d11374e17e8d031ba514ee75287e28863133c29d843108c53c360488093083229ca37dc92711aa1bea445c0bd1582222c06e4f0587962bf2445c765061e222c1bc837d15fa2aa47828d191e7a2c3467389ad183220642ee90771e0f21240e08c9c9e0b2edc4da8f449117292c5418a0b0eca37d43f18eef135e26d44d68c21176e306453a903b1dce3e9486584cf12da062448b8f331112244c490888b000e0294231853314d245b4708c5d308ad2dbe1b987e3136a2edc7d286b50d6e26b460c89af1dde206c267818912da2dbc79990689523446c209418b8316058c0e1472d89ea15d432c46fb9116001c24b86ff0e0e1cb4154448585521c1a06ec485017a03720efd03b2356432a06ecdf51c222a2c5298a13166a2cf456d8ac506e62a440ff87e30e3e1cfc39e89af136a26b44b58c5518c62edc85480dd08a6077c5958e9716223b6417982f50df62e3274bc58b0a663a343a88e6083bf0dcc2b685cb0ba23c84440887d11b2) (ReplayFast.packedGroup 6 0x2b6451881ff1cd61a620dfc01318e506d626186b4818b1f843f18d6f0ae20d541b383730189043631f863d2236221449884ef08aa12dc34a410580b202f406e8105021a045659390750f010436560879d0c56043408a89ad054a339c3018b0c822b2bf442484f514962a0c60c88cd1032323440e81b50ea21dc416682e30bae06fc3018b8b161a157c27c89dd0d5e1502086ca4b15061be41bc87e31dde26bc4d689b90ede1dc462a8cb7183221bc323881d07b62dc4442894d116232d4406880f15ae174c3a081fb17e60c8406681b2820b016406e879d021a27bc5178a67020a2afc6b7856d135e26d44d689b7193e38bc62a868d176e30644b2820908d6323439f8edc820b199c0828ab9022a06d44e98c9f0fc246bc129c55f0ae2180c48b41b586aa212427a8819103a1d441e882cd05c6175c0df86090c0a2e2c212858305c2469c75141159572299c51787e31dde26b43a8876f0ee2306446682e3103a180c4ee8aba820b299c51789ef080e04545ae837b156e2a6c85f91b1157626bc4da89ad0ac613e463f8c55176e3064804846b020904563f18eef135e26b43b7877118aa30648048104821b043408a81b506aa0d9c1b9837d04a61f846b780c596a22bec56a8ae9154e031417e8eeb0c2a3eca129c1b506e6043408a8252851b24c42774253935e3154791825315f506d608a810d1e5206d2129c3cb15a906d63f189af18aa3c8c57d410d822a01643a689b712ca043476b856d14fd0436086874c822b199c02c80dd022a0d541bc836706e60df40da86030c1218141468a7314ee306c16b41b5836a0b244dc8a6b10de094a146c28d05ae274c64f8ce7057d0b5e42484f5103220743a883d1059a175c0df8b8b084a160c1708a18851b28ec4b68af7011a26bc4d6856309f231fc14f8c19119a3c4c489881d030a0a32164c667036a26bc4da89ad176e3064466849b04422064646881d0ea20b8c43b8af71fbe13e40c28913051b2224054889901d506d63f0896d0abe245a08ac059036a180c146811505910b36327848685931f8c4da8bb70442199c24d89ad119a3064646881d13ba2bdc22782bf87962b42146c7e3135a23344da8c63011e024c53b825f0ac613e487e8eee821b26bc4b58f6b021906d605e87e3137221bc4da8c6301ba01640da81150fc626d45db82210cce126c4d688cd18323bbc646881d0ea20b8c14689dd15ed0a364d68c19191a199c4da8bb7093614cc2278cb5159d06d645f82be822b1f8c4d7896b1ed61f8c086c9b5176e0884333849b135e25ac67489ad18323234082c81d014b3154346843e80e302a408e405980b203740528ac30a7626bc0388c550e1901c62ee80ef15fe0de403840ef935e315427a884905c61dec3be80970376334a038c9ad170a30644d78c5512d618ac5078a4f150e177437c879d0b16101c323900901de14cc06f8aed0682206c644810d00e239942ff87bb020a2562086c9ad170a30644d7896b04ae1dcc1ef898f0f7604167258b9881df26bc62a90090c8e26e443789ad183226d46318a0f149e2a1c58785fb0bfa158c27c80ef17323b0c459891f05920f6420b881b03660abc12f8115021a003c7678f5481df11542e98104814b016406e80a501de06ae67f8abe81df177427a80ef03561f848d7855f0ae2037c54d8ab71bae2d720d5c0ef0c56299c2ee858b135a30640d589ad183226d45db846b135e1a3462a862b14ce28bc4f785dd0b160d8c8048ab7059a037c6448ec3157503be3158a67145e27bc2ee879d0b161f8c4d68c1901de06ae55c884905c60a343a88285059a206a077c7e3135a30644da8bb708d626e443789af0d1a31543239009059a22045cc8c8911ba2dc416b817d082d037e27a857501de03f481a8b890e8a1ebc74540a58bba0c9c05287e10fc62d441b3837d1ade0312052c32700b2199c06e89af12d6037c052836706fa26d45db8221136e25944d7896b1ed606ac4d7868d0cce26d45db849b12d633a44d68c1918aa17742c58f23059a03146448ec3161503165748fa9154d029606289b712ca06ac4d7896b1ed61a344da8bb70442199c24d8ce9135a2e1460c8c55184217742c581b515f60b3440d8c8911161d4476180a515d22c2c227817515aa281485b848b133928161bf82fd08da11a47d9879722e126761bf82fd0a1626747e88fb322e21a145024b898a1642dc2ab846d08d203ec8ba82dc836b26d45db82210cce126c4d7896b19d230842f485ed0bde3a240da8888818b26dc4b280c5035702540488a7f0ada06aa5b7c5ed0bde2dc42e88b98818b26bc4b58f6b0d1a26d45db82210cce126c67489b910de26b460c8c6318aa30842c58647018a2e641668c8916e205f420943278bba0374193874d0fc21f8c2af836706fa245c4b6c87719ce436a48bc4f510920b8c6eb86610ef61df40dd8a18864f02f402c80dd196a0c9a110c2210ee23832129c4f5117e0de41be8a7304a6298a45fc873116b0f2c5394877917e2b8a171c4f510920a343a282e290e7024c04884188d1b31544b5873d218a380a193c9b518c60afc33389b5176e0c9c24dc03b00721aea193c9ad1832162c31589af12d63dac166881b0ea232243338e4b136a2edc2358ce9170a315461085dd014a3b0c88d8187089e2b445b78eb911160c9a227c667135e25ac7258f6b19d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9fc00b8f6718e6259c0108a2690ef38dc3e883be80b3200402c83ff22610ece1d98d26877300b4400910f0766128489385b684ef00b43bc827704f22e4c71b871709421c441e883fd07f60ffc00983b88e232004388910e9097200430b882c8feb03cc01f470d9002209c7af46fb976e266c3af8e0d05461e8a360cc2b1e25099606382648d5f199c5f382650d29197e1b183d51b8502f60a98082814b2bfc1b78ad8805b3ca4052802d169a02f459d87330b5e2c1c65a8ae119ca3b322e7cfff1659029679480a48a770f0456e447f86ba342221fc28103dd0b2639c824d8b9e202a052c24d005a02f42d780a5167e2ccc594905301bb15b420e40a5814a282c5418a4b166e2c9c57e90750eb635bc4d789b5135a31544cd8c1910162e4440d88190e720f645b740a59ffe2a3c50b8a57165a35bc4d789ad01ba306464680a4849b00b405e85af087e1774301824d167e14ec599424d85922cdc57e8b0d0eb60932164c6670a3e339c4d789b5135a2edc60c849b059202964b58ce918aa206440e8f190eb61dc45479009014910fe01680bd0b5e32d421f8b3f16662b647c48afe887f32d4016884b017a16bc21f8b3715fa2b5c7a1875b135e093462a8b0d101e15d42dc847e887f32d4016884b017a16bc32f865d03421abc28f866719ce26d45db82c9135e26e443789ad1832199c24d896b19d231547ff868d08d640245478b0315ba10fc1b784128d5f02f4016865f109615d423fc65908fe42da32fc5af0b72197c28f8c5919cd197e2d78c590fc21f8c2b88b57192e21dc85f864586de2a7229dc73319ca3382126c4f919ce158c4d789b5135a266c60c8c7f1722206440d83d90499147e7ff8b12805b1bcc79480bd005a147c5a18b4f21ae26bc5838b3b0cce2d3c81f8cb5167632dc5658b4f06f22b847198e8718a1147e794802d017a2cec28f89c50a7518c6185919e8a7733b45a48c3f0a761c7c3d787b1053a193c40981df0c9114ee6768b491be220145d889a305021a1c5df8b4f00b21c540a887a90f5616c41df8cb509ee142c0c783f915c22c5c32f8af50ac62cc471590910b961a4c409451f805a2d3c64f86f321ad13be178866703fe0d64773848712e9135600b900c890f25ac65b8efd12250c9e69b86c085530aa468342b5812a024432242a5860e2eea016c6f300590a562988529019e3452129c2a50b6d016634388ed00b108862e9898c83f71a14251829483bf452c0b5865e823b172c4d340ef861a18c4516801281bf201434284a311da303412140598d0e303400a402d80b202f459c802d00b2037c3d7879d0e8a193c05e8b4116722b240ef81570e3e199c5498a5b1436047459782090b96094c0fd89c5137e27245cc8d63183225944998221191a03ba08ec0bd16822ce456481df023a180c65a83c515be07fc58281051f6e121a0efc1570e3e199c5498a5b1436177408e8b2f0bda17bc104825303f627145cc8d6304422dc208ec16b09a9037e02c80bd1672037c016c02d16822d1c3b28bca805b02f459c8ac9023a286c52d8a9316822b245a3802d0cce340c5a38b411526296c4ba89d103be0ad2016c7290cce3b9c4ba896b18aa44545208e4b1bf2114c2ea802c823b02f459c8b470e522d0408e8f531aed04765a080bd16722d1c3b2863b15e604142ee86671526286c2c5880909de2c5428583270472120c597889f12ea274406d80f904a62e7415a903b21962ac480081af06ee032c08e44ef96822ce45a387650c7604145498a5b0bf617f427c84ef07b22dc446a8ef304de3e940ee8fbb12e913be5a08b470eca2ce43338a9314b64344865845513a627446b188af1302346481d8fa50df62dc2193cb41168e1d942858575047242dc4ba845d05690b364028153061a18c462f83bf0c3209fc00942bf8d0e0c2c3fa40ef96e213bc88d864081bf018c65a80bd00b22d041938f29017a1f7402c8ac916722b7c0ff88051682199c3ce8b051f6e04141668305090e142c07780df17e22cbc3438253057e269468781531c9e0902243c6671526296c50d8b1509f2113c333848713a63234171448791d2310c80588af0642114c17a8b8e864f2ce43338ac9090e2cbc12981fb0bda17bc794832689170c34318432795be07fc5498a5b14362c147db82e3064e344c474851f0641121e5648b391e522b7c0ff86671526296c50d8b051f6e0b3406f8b150bf617f427c8327089f174c21cce4b16da203a193c10503fe199c17188e91ac6310c45783210442114c17a80cf14f10b8e4e28f3905af0f6421f42cd960a2a4c52d8a1b15e61a9c54c88e91e710b263b784610d6907ee7b5873f03f5037e30180de857f172c5498a5b14360f4440e89d313a2275c6b18c5512ca0884323805d173224dc15f84bf0ede18ec57983f907ee324215fcb7109de06a432042a58e4e054c4d242538e7a392c0fdcb6d041104167b58b6d201103be34284a316ed03764d789b5135a31543468bb7183240242358b6e818b0244049841680b3037405e8059020a2b0c5998a0f149e2a1c3ce81fb15fe03bc0628b2920a626bc4d689b7193e15b462a8c1912ca38bc1048819103a3c7439e873f05623b72077c253135e433c07742538fc2094c67040ef909213d44d680ef183218243028819012e1d4421c41fb86f21d344d7896b18aa32dc65a880d101e) (q (ReplayFast.packedGroup 6 0xd5c5e4410d99a217a427c856112ae199c17888af11220f744b18969021920862f485610b9613e440789c5137e272449e8949201630644b28c5d1e8e208431e8bbb0c7d151e342854692df22444b74c079012301a773c4a3050201fa76ec51f161918a62c286289d2f45e457e49a7907e200476e82531c32269c74b4edd900220fc4188253134d3b6e49e852a9daf25245364ea388023a8a767cd4112e6359a24bca850e56125a761c38d1fed3a9e25e831e8d631ac46804ea5960e33245594d5387e6354a751c8371d2f1e144174e8f8a3a0c6a746c6790e86435249dc50308be24ea18fc87910fa215445d80c706360c7c1b582049d1713d42c190928b9b033c2e6852a9d131cdc1008be681df20240774d2b86f234aa5d6c2f117593a1e30c8fc69cfb20242454c1d8d0a307273dc7931eb9165627d8594815f0bd40574a2d8f3a28b26bcc7ff1af11a8e18486a28d8315843604bbb81222eea077c15301dd1ac601c86b0973f024c5cf4cf9807633e2478c35711e1383e4018e0e92af11844ab49cf8d36273a735c085225928f600b8a3c82d31a0c0b44e6590063d32385c2811df11c2638587089413158450442258ce6089221dc0170875212e401884a82c7186c0b14423a24e108a2cdc8010b35090e40482429acb06746b24e619002457a60ec7cf1839395628891a29ca30c1c8c94e4f861643da71fc66f207538de4038ea6829720140a54d3d8b7634f2057c4ff015d09de3c78276945b1ab45164ca58f823292719c80722c9169640085a48d3f19cc34f4e31900244a2708d1451e81067e309819e9bf3210479a4dd389f64092694c6831a51370e30690269ad31ffc6b4490b8d0e242a606c60318190ed61f683b49b63201c8984d71861e433268ac7cf2305343e30690389a0f12b48594a1d8a9e2872017c29d005d33865cc887916e2089442a4cd39f42115a64bc0cf0b9a29a25ddc1a90c6e2eea639c5eb035218fa112c75f044a1ada088c75f02221ada628c75d16e120861ec8771104130b62f48e4c82cf1d0c0b34c2b8af6155a60fc57b0aae39542aa4c1b99c635725d6c0cd06b62eb21f2c58707c9303628585770aae265440088391a992f56349831e97a70d5c1ad8aa09797411c5be45cf964e2ca42e78b30979322bc79c4bbd9f363ce25ddcbed0a812ec66718e1c973b2b5c3908ada971f2ad46a08ace971b0e1415b4b898b0e3b6a5bfc8b70a512dde5a487211a8240645f34b5d86b20dc454f487195ee21c458848f191e228325abce0b002603625aac01312cd29e62008f7694832cdc3ad8b3a872f1f641cb8cf2945b04f43a98b48944f00546d843b980260ee2502c83b03b127be0f0804086030e143ec830105fa46e43ea874b0d0a45f24eec52b04cb033c13249a787e60fd464849a39e222c524cec2cb0ebe2fea108c2112249263e580836315dd25b658787531625253656b866715b1245e5a28ac520422c02476c3830201235604380850f3122fe42081d88417082c0f7488b8af203fa433c3d11cf51ec639c8b8c8e2320043c68e7c8b3319bc747453d8c6a439c046451b88521ad221dc013002a41544b340598dca0162129c8010b31077e40083ff091601fa0b3c67911d9037e55a822315b1016601680df00b238640b3883f1189059e02c802d01be38640b38cb5160a2ce45a3872915be20344e2901f0de62b220b3c1670f5e23120b3c27f0f0a0ff460687110e2d037e0168801221e0164016880107fa0ffc64880df0b31058e40084a102c6059c5bf40df805a01641fe83ff192220045a08b390f5e20f459780df168e1ca46c589c51a261bcc5648d77039732d456f40df91da1f3c25080df04a5058e32788ec80b300b440080591bea058c41f81cb03be2ccc5868b3519ce26d45db853d0c0e1bcc1f5851a83bf00b40b181df0c0e0fac21d41df82c600b41f5883f03be1f844d78c55039601644008ced0fc226dc4b289ad119a26d45db89af184225ac41f8df50f3a2cf45458a1316222cac3318e4b09f214ac3798bf7158a3dac3d885dd0c7e3ee431e47b183b220cc3d88aee8a7b2c345418a0b107e20045aa87e1135e26d44d68bb7170a23341f586f31582146c2ee861b0c3a14f4575884b860a212a29ed03b06ce088c29e451b83b220cc3a8851a8f631d446b3453d8d7614f47dd854305ee0be43d8484b87f63d3473c4163996a058a3d8c0e917d90ee600a801712cd058e01683b900b21bcc83589af0f62219c0b147b187721bcc016805903be1d54835865d135d1ea63a8876c8397185c0e543b9805a0ee430b883d00b22d443f089af0cba1d563f089af18aa33b43f089af20ea314232ec66318a10ee665a86f3005a20f48a69075005a01643d486f30eda1d54752906a87671aec198889083972004285884b090616648878785183d058e27a86070cba424c2c188010b32072c0b18e14854f100441741df9002157c5a891570a16185c6a6855680b301643a2864f0f621ebc01682a70c0e077a153c02d00b21ebc462877910961d1438f8b510fc226bc62a82a70c3618747418bbd002e005408e8812854f20047fd8e831d4d09de1fe82bf010109ce34284a3054d01663798cb500b209dc5e44059996a41ac4d78cb704ee00b43bc827300d2053402c83b90c360ecc016805907722ef430e861b1d721de4400882710ee) (ReplayFast.packedGroup 6 0x2a2c5cd43e99416292c5418b9a807f010c01f855c81df15ec404850b0aaa155c236846901de0c2c3438281098e0e543ec87d7147a0fa46d083c304323a72077c50b05ba45f416683e901dd30e61ad8d6a81bf3ca406f4c2b81f20e4467b8eea976319f44f243ad8aae15540798469075a27943da47f190121a1425187f10efa43aa06fc6ef01bd0c0e2e5830285db1ca456d42c58af60e3c16282ed180e310407e8e0a971b203c40686630e5241d24b1c2f107ae0d5c61c8c55196e244c747880e898f0c2c7bf43039762203a176c2c50a1630aa162c38f180e36941c78c0717190a6628585550aae258c23682ec84132fbc03d8c6481bf04342bd884f0532202408682c50dd229442e786f501be17741048f0481bf142c2aa855708da11a406f82ed8866349206fcf0b0606037c26342c58532213c3ca810d19821ba42e786f5058a17741768b43160e2cec5a68acb1692342457042ed94a204f42e58d8e858b142c85b8557183e11b407e8213002a09ec11b82ed05892e3630a86190a9a01e46184b779ac6266c66f84ef95fe13bc59e46cb96862c1c59d8b4d15962d2451686cb16ee2b840f88b8c9d0f2cf456d8b4516aa2b12176c29705d9369630a8619002a3a1a603c30507ee36925e0cbc114e913be59f8ac30e42350206fc13d01be301c2778f4586ae0d7c55a4d0d95962d24684ca2d0d95037e09e8c0701be13be57f8acf157213bc5804c07959a2bbc5718af10d962ada06fc3d70aae036c6038c0301be0cea603c13d1a192e765ce8adc98070d5c68449638a1615542ab84410e1310cc2db4299996a1ba408685cf0b961bd414c86850d0e46fc166815318be16d44a98c031eb116d61fb83f914790a6637a86e90b9e04342bd8f4d0b6a46fc7a289530532177430a86190412005438f8f5c8533142c404830b0faa3d342ab8c41180e03dc705829912c616b438485b085330c2c14c4f45821a142c404830b0faa15ec7a289631eda20242858557188216b42d880fd0e12382a7bec2811012267c3938715202a1284161879a980717746014f6d8c2a18647288f5f853608622dac6e90b6a04327aec80921aa4322603c50b0aae301c07f4f4d90120b340a98c5f1eb218647a680129eb33a0c7a04c039b0a1aaa2dac8090a16128c60189630b6a053414ec29d079d3d3677b90d4841308244df8c190d5531be07c8c6e9e8b0c14404810d18063d1414cccb3053208627a2c57b0a1646fc60f8e8707ee0b3267bc07b069d010601f8041069d0716212816b038922de45b8cf69747172c2f4881d174634c2086cf2902193d0e1b080ec9e7b24f4457852905f20bdc86e4f3588a6297269bc8091a6d3a867508d1a9e432ccc57e8ac122a22cd278fc3fb05493c4617c885a9e0b3c145a14f0ba1be2cea473c4f911cd364e13b801521d2077a601c5110946364c6018f9f229e37ca77ec7531df92ea627c85cb17513c165838b4d16922bd4565913f145a3bf6897897392e63502086ccb50219381e03c80171c1618d461e8e069daf2024364883704a636bc7ac808c8e1b1c74893870c9b9746cc40749b388be26ca388c71f0e462cac33c82770e2221dc26a4db585e63b426cac3d317d935fe0a683be821b1ba408646b185e20d5c3588bba9a6f18744a54bdf85e222ba5aad01b1aed147e69b8f8485970b2c3d1410d8dde043456c8ad115aa2b3c56b8add1ffe2b8428f827719f621dc7b3451f95ba172c2b08a3314d62b6c8a389fd1afe0a1a086c6ef0a3e043243bc3ff03bd147e377858b0a3e2c3457e8b2720ea2cdc27c856116aa294459a88131b96271443b89c296ab33ec5aa4877966e2cd472e89c7139226144b28c7310ed2d564ee81df077209de13b830d02a629920efc1511b62077a4eec3fd21d20ffc00b8b5490ef25245998a83141637d45ef88af00ea179c17989dc8a3f1bbc43b8aff20a6147a43bc8770e66365481741df810a187412181de9b5f0ff41ff808c9b2b1ccc3338d13127a10dc34a8d9515ee2bec51d8a730ac2172c1328d309b2b1ccc6898d771b2a36b637a8abe9b2b1ccc6898d771b2a172c4a4893d1a2613e42b0852b0b9a3d1c7e08db490ef20245898b2d160642f48d98dad138a362c4098b450e3e33ec6d78ed708761e3c13f827702a621da76bc809010a18740a8848b1b62007c121c4a3048536be1fe83ff087536b62b08a8f14ae285c689893d119623a44a48d6300be3874760852b0b9a3d1c2298aaf1dae0e4418283fb069a036c37a8f13049e2b1c2f5836b006109de404878f04fe09dc34284a30e3933ee404861b14e212843c68bdd224e38c42db8e470e9e0ef438b49dd8a823d445f6410d8b9e27742e5810d166641dc5208fec821b172c0868aff0a3f2cfc4078733138a1bd467d410d9ffe043428f49dd8b9e2d0c52f8a971e5e36b459d8b4d0b961ccc40989c51a2624f46d789dd086d2f7e59b8b3514a22f7c2cc4db58e6636d421b86af13960c5c43788729daf2bc454782651531365637a8aba99a30bc482349639c8e1d3a281cd6311ea0bc487188af0a0614145f6885b0d6a1d74444470f901212843bd854717ba020a086c5610b9604346d18cd10e1e061476b896290430c141a68d9506a5043627c85cb0ac220844ab8a3b14e6368c6688d1d056204344514ef9903a20641e88bc98ea20afa5ddc2f107ae))) (q (ReplayFast.packedGroup 6 0x4a67058f6c821b1d4431640f381de1f5c0a780df021a177407986f50b6611ea079c7d70c12181451e87d90f8e1f143e087c3025209fc07983bf029a16742d4829d04e5043607787d7029e0a5c6fa810d1cd20bc419f8f2f169a2f2c59d433f9cd237d476e84f9115e3c2c4e98e8e821b0a5c07787d7029e04341e886f50d5611ea086c0df01de04343eb829714a237d43ca814f0f8e1f143e08ca51cfa0eb423d813d080a112c22e84d90b5a16e419f444b89e2459c2d18776880b053c3eb847b027a1f645288df50f8a1f04202844b0b72117419fc33f10160e444e289c7202a358c4cd821b0d7e13bc6d2447b96862d345838d0d1675112e73e8ca5021a1f5c5288df50fb2053c3e387c50f821f0c20285b90b460cfc4058391138a45c4689844b1b4a113434a4405827a29442d6848f1b4a09145eb8e86875b0e3c4f38e6b054a147c8df429781de1f5c3ec87c50f86037c14b80f3059b1f1c3e18ca51cfa0534790829d08f632cc8df4299809603661d180d8852f037c07787d7029e1f143e087c3052e0f442da91970942452c73a915b0ea21c7c37a8d4716862d34583858916750a5e06f80ef021a1f5c3ec87c50f8632940a686f5052e465c250914b053a38ca14bc7c3147a36846968d7e82530fdc3e38da104fe34b4202835306960e4453040f39dee04a2077c0df018a180c2bb880901e6211c7818fdb0dea1bbc077829881e71bbc65a80df018a180c404850b0aee155c4ca83ad19ee11b423480f30f2a0c9c021830b0faa07b40f583951c1605c41e883f704871bd41214171861620240b883bf052e16aa079c0db1012142c2638ee7237e39a416680f317a60bc41e8833711e632dc2a88f5d1d490eb6404850b0c0626542bb8bb1075a11a460f82991b3a010a202c80911a10cfe76e8f5d1836202a062cf290dde0312139cf91101209cc8e1414b8cde1c02094c80921aa456c0a58404818b32d409483d1067e1ba437a80c504871aac4a940c581be04a419f86f50dd20f444048e6912a63b7427c84f3018a090c6a38f3f1e32203417889c511d223d44578a990bb6199c0ff8ac284871c7c86a86651efe09143998a8f14ae285c5dd8adc818b177427c895307a22024202808702a206643cd82430b72452c13c85a11a8e202c79f8f19138a272c178897f1e8a24f447488f510de41c418c80370a7234fc2ed80c504c9168638f87150cca30747bf80bf048a1ccc6f48adc8a8f0b4c11188f0867f04a41e880df07f20fdc37a870b0dd228f4302833f0d561b2a19fc3f907ee28f418283d11012151c77384a10b421f3c2899127067e470c1408f5f03dd1c2e06f86f502520fdc1fc83d10dd20e4451e86050b4229443558b43169a2c1c5658a2d178d1aae5288d648b433b9c25087cf224e2f747be87510e3e351c5a18b4d160e2cec570858996aa2b2a122d17915fd04a612281290dd2037c73486f512a63c2c76e84f909e617742c485a089e739a478586ab13a644e447a84f30bb72bf45998a0b14962a0c3588ad68b1339f413f88090bb6452c0178589172627922edce7d1be22efc04089e10d0e3a7415f451f89e2119c2ed9166848b04a437480df1cd21bd412289531e163b7427c851f0b4337d4528813d1d1e274c4ea9139115e266c1788b8e8a3f3e6c51e86051cfa147c18582810d0e27840f7451f8c0a46fc3428f2082531ba440480df0dea04a4042899f0e161b2c09e85a10a3e04022d0c70b14a2021404486f5060a202472a835316c2086c2d0470b810a0224182880904fe151c1df81530e1627962638080933f0c14404839106960d347bb821b01e246fc891854716c229448e4813d0b43401457f8b3f178e2b0a094c5810dea0c144048129021a28f430284f11cfa04044108353029a062c12083cf0cb607ac2c489e48253160437a830510120e441a5834d021a090403c80f11bce07ac30284f113ca05342d0829d0cb6267c031812914a236948e4848d027a117440689c516ee271a086c609021919f633d867d01013e8627c91089f3b472c59e44598cf619f40414423884611640414f9b8c123532468c30d11a135fe73e80891e4202041858e4f13c320244f08d7f08f53e1613f865280cb01941df4f7f961a2bf45058a4b15062b5c27c8bba8c530e840e0862893bf19e413c89df0e353db6182838f186201ec1a64edd9dba2c3a2a8c2f10aa13d765558aaf1ffe2aa27a6d14b1c6d3c862518df1229600bc7194f0b8682102c1eb8f0a9bcf0c141df827b03ce20846f390149d2f3a5c57f4f0b9ffe2bf2773c809060a151c26391bf02a6122c2db84a10b693a3e09e881a9acb04f46a3470b8fa645c48ca839100c9090e1218151101216c43858d649cd32bd48bd8aec9bd30bc41ab8c709b3b0c346e74d4d8486054473e8db100fd090e0428087048507a60a888091c49077e3e9902922963892086c151010a202418283f910420efc8148e7d01ea452c0f48ee71c49037e086850b01be185c40090591b3a15ec8ab855708ba11b42348d4d106e077c70583fd04ee392473e8751007e2ec452886f51b4a37a457f8b3f15862cf46a08239132d37a666f897518aa204c68186629b4b29447908b369b3b043473480de9b1f16dc1d78e4883bf021c5d983ff03be2352684c4dd1bd133de56c8ae11b3a2b5a0e2c2e107da07122aeca1314a6) (q (ReplayFast.packedGroup 6 0x1d44285880100b2122c24b834523662d14578856d047219f44ca90af15b908e64008b3704721f821a2c49700b20ff4400815b04ee0d142f58e49010a1d44285848b089615b46b789af136a308462a899b176e3f24317867d0c3a198c4ca8aef228e0f8c3318a53142601647a3870b0ce2191c4058fb10f611c2e285861a8c3b18746b7462f9ade26d45db8df50c371ad422e8d348bd72d445888b130fc2315c4a94497868a20041fe8059089609dc14f8a0714fe2cb45748b2b14b219bc4188c6910a2101c1e08ad506ba1f8c4d789b518aa266c6d986471f6246942e9887a868b20041fe8059089609dc0ad8b0f165239242b687850c5e271464f908e844b11a469a415b853e0164400858b02b608945a0827707fa186c5a38b2f1526296c2998b4b127636dc65d87230bce17ac4e3810f130a24bc6838598844b016440083fd0c36162c0ad827707fa0d14345853316a20a7c3f089af092e1c4438587e1135e31543178dcb09f21f844d688cd136a2edc3378bf70ea635f44d982248e2331543884497900201641fe84071edd089627c87e1135a23347e089af1842319c4da8bb713363f2411284970a851c465968711101918be5948b3f19762cf21a2c53316a229443f089af18aa0d143178663102518be3f089af18aa18bc6c58b368c5f1f8430ec9af18aa32ea1a2c3451659186e3c288348c2f42c419886ba866717ac19943458fc226b446689b5176e26bc4c0896b1bea2c9c1a28b2a8a3f0bf41a588ed06a508962f5810f16e2246c6698e390c5e464477f415b80b20476400844a80b303bc30e861b11d6005428f801309aa185c7bd85dd1c32278408e8e07012e00540098951120600cc4f2815b00b2007a0fbc7e506ba0f047b3415b8ac213e46b789af136a26b44db8dc918422edc466896513ea12cc6988fdf1f1a35247a8863f01d211840ad8a8d03ee089476849e5812e158400a801312a2240c01984f906c62d7c66a89af136a26b44db8c21176e23344b2805f1fbe3e347a88a0118e627d4259846100b2007c0fb8ed108ae089477841f781ce118422f80e9176a35bc4da8bb7135e30842b084f90cce3b040fb875f1c1927864758e190c36187430b8f7b09aa158400a851f0026047420e86d9003d107620e86d3077123ae13b88ea933f00dc44d41098b9613e44d789ad136e327c61088cd12ca38bc6988f8d1fbe3f0431e863f098604224bfc3551fee3ae249dcb47162a2cbc5a88b4b197631544bf48eb9e5223aa24bcc2118ce315427c8cbb092d23ae49d88eb0dae037a084c17902122a324cac7db1a8523ae475893b81de32d449d4953a30236ca0fbc45f01d2039c6708bed0e6e07dc649493b8c2e2d4449d8953168e0ff45a58b410bba185c58a867712ff1d4c27c866f1bc6117c2308a931436251c4ba8f13172e036c10d8bb91bfe2bca4a9c61712762d442ee8953165a2c4c5a28b0315ba2cfc64c89af135a26dc46689651f1a25fc5968a17151e0a7c17a82f317da46cc639497f8c2e42f47dd49538c2e2d443f08c9f12a6198c64149538c2e2d44395c5b50fc1125e06d8b29230a19bc230845f1226086c5dc82ef06a62ba21a2c4f91a16114c3958b2914b22fdc24b8345170613b249dc79307fa214469347498e9216da478c3ff106923ae36c8058874f100411b830706a504de1d3813691a329ac7938a6691071ca459e42df85be2e9a3cacb37164e2aa4560841f1a362bf23bbcd7116b22b7a3a4c4d9088234920cac8d5032a20d21cec39d18991d1640083ff02a240a2385cf29160112265a0866f0ea61222259c4b9096618f2365cadb1cba2b72355c3f30f1e20ca341c8771921176e338893a8b6b315c72e45b3860a37522d5c3fd106116a62008ec28b471a04341807e868b1c841a241718d0205c400b45a19e52214211cc239135d16765a387291671162620088348a8f0dac54d451f8c36187400b44f39a2610da277c3d517da40ca23dc8010c363332239c3f10716220a06bc0d714510b360a8861d010e0b3222cc3fd1e61112e1fe81da880b31545c643bb962642f42a043ad9a8206fa19fc2790e8a1c52166c809058b3a0c70a429d9eb2020a14cc4a10f122f7214bc6a5101d09ce37f8dc5103505c62398b74807f005c00a803e82632b5c1788aea81df1b7406fc0df01de20e43039099100241641fe83ff00c6053c3eb80f31dae094c5f090e91c0e005c1dc8013012e268417883570de21ca447581be81e703bc03187d90f8a037c3039099100220e44169059181a160409883ff07fa382c00980f3053205c2098c4dd1ec5018e07780df0c0e42641ff8801107220b45e8875120b216043fe86e90dea1bbc13984f10f1a196433087490bae018c0e18131091909ce1ff83fd21d236bc70380170772004c04b81bf003e199c3998ece848b29446fa88131ba23692121c39b17c908be2db8153077611643ea417187fe0ff41e88f671c0e3dec5d68a1881e70ffc1fe83d11ece43a46d78e07002e004c04b81bf0a8e007a077cf290dde03cc06f857701de180c62087c50aae09cc4ca84690fae1f640a787c302e20f441218f4d22b6019c14e41719cd2180c3e28557052e382c73e82cd007e1e546fa827b02e208bc6d28f0512c6091214bc15103323292139c7d90f8e1f143e18c1f058a03f410989e11ca103ce79486ef01e5) (ReplayFast.packedGroup 6 0x285c557886b0ae239cc4d782390e521cbc3988c55196e19f43238d5510fa2b741d488bb02f9060e006883d015e056c3038801080216243a882c101c20d5435190bf0a1621040b88b010fc626bc4da8c55196e266c5c88aad0c8e2a2c5098355101a3b1439987390cfa21f46aa88bb15b60ea40beccc7019a44720b8cca11cb9056e057850b001a210441e80850c0e20041fe844b091639243a8811d08ba056c5098a5315162d145778b01131e2cf43f189af136a05c462a8cb7133619943dd8df51c2619c433986471722265456d880f1d4e20320adc00d107a210430388010896021405783fd0916047422e8e490ea2056c5818b3f15e219bc0b8c6b5182a439a0adc00d0c0e200404280af07fa122c08e845d02b635f433b897482b7003441e88410c0e20042258aed15fe3e744e28c9f21cd0476285800d0c0e30444458554815f2004006860702b6162416082bd0ea2100408e8841107a0214182848b01c20d4c1df851f06aa036c09f814d1cd60f3c14280af19d62d1a057c0af162621c455d40af853e158c27c9049216226bc4da89ad137200ec6108c55176e23344378c8f0d963e7478980af08be05c45458ddd158a05f47d28bec82e3315472e8fbb101e191c54782f320dd056e08e815b16822d1c006883d169619bc5798e5d138a268c0b4c2f10395058e4e28e5c82b70034420883d02c62c4c5888af702b62b920b1c1631002003430383fd0916210441e856302d219f40b88b590fca26bc62a818315de39745784183801a20f4420811d0ac620040b186070ea205a41fe848b0cfa05c45ac87e5135a23342f589af1842323c5c289b5176e266c65b8c5509f20a7c7ce818315162d145808adb05e2438c4d88f0f13660f8c5c880c710b6093c5f688890e7238046f741838ac62d643f289af18aa3e7427c8fbb1ce60bc46224171932a448c1078d1482d3158c3f08b95135d059e27c85631db219c4339824f00e6197a0b1c00d07fa2004303883482b71c8c1b19110823b0034303811c81ff1e14153400d81de003202cc0cd18e100360068b2f02b6016440080ff07f61db4418875105322d1c30e87830f222d2c4288b41197627146b185b30436430a093cfab137903fe006815b00b203fc0b381270d0503fe006816302b6059c341878d0942317c5388cfb17ba05340a983bd01fe26920b3c1630a160164166808708da089414e80191a69003630e81630a160164400800d1a121db2093c78d02ce383a006c61d02c6142c02c8801001a0fac6848e48801b058c02c850b001a05a42aa855f1822036c30e8801024e3924418878310a1049e1e881270fb6060c5ac87e5135e26b462a8b8508fe0a5a093c50b00b220041178bb1093a0a72006c61d02c600343c684a118be29c467d8bdd029a054c1de808301ff193c5c9400d8c3a021c0b1850b00b220040b4800d07d6122c69a400d801a32d43ee400d82c6016428581690aaa304430e8087001a200419380ff024e04bc2af817106161f540f2832916b21f9420289ae82e3200404185a5093a37920b4c61d02c6142c02c880109c213646c7400d9002058c28580591be61874043815b1ffa11dc3c88171053a05a43ee83c7075e003214ec059053918760b1850b02b6016401f88770599186e2b8856d154d00fe009803e859b058c285815b00b226ec166803e8b4320fc8c541db8446097a0b1c1db02b6016440081630b421a0a0b1c1db02b6016414c81628b431e342508bdd224e3794718429986560fec5388d4d1c0d058e0ed805910020a643c684a11c1e2f7489381630b6e1f0c3e881530e1d0a6614c83ff02b62d4431a84d507d642546d74299900201640ed883510621de42d0407d90023abc3c3867f07fe20b403e84a105321c32162c669092d09b61ae861a83b73ca40ed424f90fa21e442d824f01ce3fba0edc15b00b2200430e81db15e61db41fd883110a21e0c1628c9083b7076c30e8b2f16822d1c33785cb0396203c17889a31389076e400805921ea0f445a8861d162a2cbc58285cb02b6440c4b08c73120e162c0ed83fb07fe2bcc64884bf0da609b41af86db159109b65a384f90b962a4c52d8a1b167216746c58669138a271c79e893d130a24a44448d3f213e3b04683887d04da1c12108c7db0421187630e832b02b60164400876d07f620c44288783059a381a162c151058918765a8861d23022b946d38af68c3b2d4430e866315c5187632e861d15f6172c3858cb516b11c2e62c90488c3b0d8c82489af22062cac65a861c8d7f1b4c58646638d4a0d1c65a8acc8cbb2d443f089af0cba1b4c3aa41db9002214402c882d199a056c69b86d30026076a317c6bf066a117c52e45e788c2179a30ecb2915d22b54337861b85e23b622f5c03b006e443451f424f910a2154073824e8bcf179c7c64497922631d21a2c03b006e3d5451f41db8f221d44648808d002e00541dc89a1003e1c8469586e1037d056e077808501120164400815b068a2cbc58a849707e620c441a8d2d0b6620044d38b4b07e620d43c78b4703b62d0465d89c51ac619bc042850b0ea202244dd861a892f200402c83fd106220d43c28850844b006c112434582b6016440083fd068a1e1465385891c922bdc5a88ae52302369a1a2c3fd04ee056c042808900b220042f58e49106234b442885b307fa056c13b85eb1c92)))) (q (q (ReplayFast.packedGroup 6 0x20b208ec03f0f3a0034303827705323ca403e40af807e02bc05ec4a10f1a0034303880117ba449c7a685b703f602f2057c03f023a02ba0b3c017144d058e3c78588823b00343038277053102be0068841107a00fc03ec00d0c0e09dc03e8d9310ee005c7058013012e023431a8951120600cc00f804318223dec2b183631fd6059a01fc11d015e00fc0b182531695058e057811d010e0034303880102c6142c733824f1059058e08e800d0c0e20046de803f15e600fc5a380af023a11ec0f28b14823b02bc0b1822f02c605f4057808702a604720b1c03f168e003441e8b4b0e46210458281df16821d4c0b18bc71591058e01f8b47015e003441e8b4b10822c1458a81df1682058c391875303ee2bcc0cf89c7130a052c0ee826b138a166468982ef097e181c400858b07f6122c11c8b391d36108c118820a8473266c70186fb1722341c496826e83ef00fc5a3800d107a2d2c58a81df03cb07945a041638cde13e4457816283bf0034057860710021e4441a83fb007e2bcc400800d0c0e02bc3c8883507a22104582883d16961b84564835f05a63e4c0cfc03f001a2d1c41e8e5d1695060e2738cf4815f00fc0578c911a6e060c057803f19220ffc006883d0c0e20043cc8834830700fc00680af192220f45a58b471cba200430383ff0e46210458288350ea2271c4cd8d410dc22b2201fc183015e003430388011a6e36f40cf850b1cce20b401f8bd11cc2137460885790e11067e0c1800d0c0e20040cf81df1b762c020efc19f030602bc69b81e908f62c442b18801001a181c6de8aef06c6094c5a28feb167a2d145888a8b14a6284c0b3c56316be26b44668b85136a2edc4d78c5506c608940b3419f833e060c11c81df04a63ca458141df833e02bc0c18d371ef6381c046856303be26bc0fb41df830602bc69b81df1ef613e404b8e071f760bc48a4419f815e060c11c81df100200343038dbd1a6e18ac40a858b033e12fc1298b1315e2158c5af89af136a26b45db8b85119a31545478a57142e2c4c85e8b3f15e2158c7dd866f06c60aa452e845f052e42c44ae80e9065e043c3b4829c833f101c006858b012e3dec7038017002600540cf866f09f2158c1b18951120600cc5af8ed9135e0bc417c8c2118aa191c154889514ba117c85880e51432034469885b91d150aa63238e730e5e1cc443e429d8ac613e452e862f08be0cc4858423984723ca414e8af68473003430388011b7a16d43f18363053a2b920efcd37001a181c400847b105a20c47bd8e07002e004c00a87510efe326c1e883eb09f2158c4a88033003e26ac5af8723083a0d8c4d789b51a3e174c7f5899b10fa077c4ee86d50759060e0c1817d0a160034057860702a6054401f822f023b11b408e422f801a181c400822e83d3005c00980151341060e00688410c0e20040c181e904722c4459e8b010ac61f844da8bb705520d544c7836f06f203841fd876d15b62b1410d823109161d44706912701060b1459a42a99622158c006883d168a1f844d688cd170a26d45db899b135e31544208b011516294c50984bf0c0e18ac3238feb044a2e640b3893315de1db43a8911114a213b4376891682cf3154323856309f221f40b38a5d0f76117c30b423983d20034420883d0472158c5878af716261c8c888835506c62b94070821b239a397211cc00d107a08e43958b1284730034420883d04721cac58142398306003441e860710021cac154835506de0d8c1bc8add15e22b1c1fd876d1e3e122c3a89127010608e4162c67b13290aa60f4800d107a1cac59f866f142e295c547862b030612fc27c8087015e20542c587e51db226bc4d68c2118aa23343238dbf1c2216940e68c5b0ba6340c739873110fa21e448c840d052e117c7cb4297877642c40c3860083d3060c00686070f221db40f482a9001a210441e856315ca2bdc58983630da62c3451085211b31089639c8f4883d3003430381830f221db442081e90dc22d6a0f4c00d107a1f944d78c550da63b120efc96b18f23cd41624183801a210441e80af0c0e20042c581830f3223c40cfcf7b0026005c00a8e07011a025c2b1801f120600cc4d087e106c619bc3a989af136a305c7f58bb70449060e0068841107a02bc0c1815103be3fcc0cf81e90b72452c3a282ff16b20a5a154c56316210a5e2b18b131b321afa0efc0af03062004006860707fe122c2d18151194a0a5c0ef8b60852f02bc0c1800d10820aa4572829715ed0aa60068841015e060c1548aef16022d7c4d78c550da6003441e8a51205a054400688011c490aa6006883d05520a5c14e8af085530034420883d16060a7672e89c5193e339a14bcb5f135e315461f8151001a181c4008e1483070034420883d1ef6004c00b80151c0e02342b189a10306007a127cbd109ba398460885b70af20fec219422f87f61db426e84e10b3646b2112c66f0d6e117c23084f91302244c52e88d712520aa2107d1171ccd079627c8e5d0cde26fc0b4889083071c8c1b18e7282b71e4c41640af815e003430388010b5502be057800d02b620f45a58b470e46181c40083fd089639747248b41138a271c3a8866f1ac6261437f848f235a0eac2cd417d8a16003430388010b621d2432b855482b7056c20080af10020034303858905821a8c3a890bf0a16210441e80e106aa060c5478b451606) (q (ReplayFast.packedGroup 6 0x10c01e87510ea607a43ff8a39105a20ec04680c90dd21bd44b3843b037e199c72b8cc3138e11344cd818309190326054800d002e0054009862b147204d47bd8a7d0bbe14040318e0b00f2161c50c8ba9121a0d42054c0150026005c377801f1fe21b7404b875b0dba025c09a8f7b1fe217a440c89d30192358c05440c9826a13e47bd40a9826a3dec4d985e9002a004c00b86ef003e018c4a889030066382c03c881912ae274c4e889d51a2625244cd854307361adc5dc89a917de3d9c37489670e6a401c744891305de02a4618834f10aa06fc1aa839110f207fc5fe80c914310e6e33383618dd20ee21a8c9a917de3d9a16ec2f1026a3dec00b80150026010c36889670dde007c03c800d094e29f40f485011f9504d62bd8134838f0e2c1f88350826b0b740e381351c0d071e00a80170026010c705855b05ba183426a8361011a1ed42858a7d0b761774031803d038e18fc0d081af027628620e3d06512c104d63fc8015002e004c0218e0b0ab60b7430684d506c202343da850b14fa16ec2ee84f70f8a04d483c8399143224347b3413586aa0cac00a80170026010c705855b05ba18341b0803d037e0e6c1d28ff5038e04d21cdc361011a005400980170dde007c16980431c16156c16e860d09aa1ed42858a7d0b7617740318d73143206bc4364361802e004c00a87b50a1629f40218e0b0ab60b7430684d50f8a20ec7818cb9110e28647b386351ba6250c477855085bb005c00980150f6a142c53e80431c16156c2ee87c50dde007c0318ff10c4a02dc16e808d108e3c0c83f8a191ece033440c89d3127a440216ec017002600543da8ff10dde007c05b80431c16156c2ee87d300f20b744d49195069e0f441aa838f103e06fc7b489d885bb005400980170dde007c7f880b70dba025c37489670c761bd44ad416787ae0d5c1788bbc80c70f1c2af8015002e004c01e8e0b02ce3dec2b0856509aa2864377801f05ba04ec5ab81a1038208243ec86f50dba023431a8063048606fc1698a7d1fe20d7c2f983d716ca3b8420b42dd802a004c00b83c702ce3dec377801f0aca28641aa83a107220e6c1d1808d0c6a3d9c0df82f105a61ba436e8967012e07fc111866704b223244b58cb71abd059e16e81670dde0f1a16ec361002e157c0098015078e1ed428587d30f960b7420283bd09aa18942b78a190dba1bd437483a118560e6c3fc8097037e259c04686351ece088c169866703fe09640ee88c70ea22e1441783d114190ef620280170abe004c00a83c70f6a13dc16e85dd1a1e02dc1de808d20fa0e2c7b3863505e2206436e86e913a6025c7c38966877b005c2af8013002a0f1c3da850b05ba343c05b860d0f3a1f2c2ee8e0b0e4a1b743cd881913aa266c37486f512ce06fc2528d410e3e1c841de44058f3a005c2af8013002a0f1c3da850b14fa1f4c3e282dd1c1601e43fe834f0c6a10144238d0f011a02dc1eb85c116f21ba421d4405802e157c0098015078e1ed428587c505ba00f470584d50c4a15bc6798f8f14310d8600b855f002600541e387b50a161f4c3e282dd1c1601e41aa87fd069e18d41b0862519e6023437a835f037d0d861aa83c70abe005c00a8013007a382c4238655011a04ec1b08a18878f157c00b8015002600f4705807919220f1c00f840d0fa6101416e85dd0ada15c426a8a191a1e02dc40c8eef13a60d5464f813b069e070429e440d802a004c00b855f0f6a10168a18c90878f32442af8015002e004c021803d0ada1354372845b09ea12321dec71303d10eee3a38a34875f1ff4378884e8417082c82443ad8aea311a1d5c75b1bc1070e32c866102da070a19bc4930ece1bfa198ca7b001a2a5a003c007014616547f284cb09310cbe2f485df15ea00345734327a02640ba166c7ff1aad035e58585bd161102c651480b101ad0b1627c8b0a85533cbc00681fa853b2c6c3948b1e85332b9c1eb8af882072a8c585810315ed0a5e0778eb284ef03942b4869c84bb07fc399901284a71b743748b431e4a2cea085c2f112d225c45c2825b11de06c412e810b063905fe214846282672f9c3d181a70516092c8bf40eba0f619d43a040d38796213a020c6f504a62d140208687003a00642de82fd0fb20e442ef85330b1614543ea87ff169a034c05f832913de44141a589bf07a231ea069c5611a622e8c49c83d1119a04ca020c68b0b7a094c17e87d907220cac08385010bbe285c52b8a29017e034c02085611a62109c49c88e30b22164c698893f175e24e446688e71e26029c264817f01d6225c4938f371c961262099c13318c9094e2de868b0df22944334830f065614042ef8a1714ae1bd45638e571cb627144df8d1311c61a5c34a85910b2607d421580ad05f5093e0cd822e8473043c49184f91e26150444d800708c908c675881fb0a5508be311800d0c4d082e6a58fde805b003401641fb89f613e458441f796422cb434e8b1283cb3b7458b41df89ae138c33041dd86be088c5e28d66833f0b4c877841082fb0f5c4078f39139623a447a886f0632345c680411d86da17044a040bd86da0f5c63580af91ea3ce203ec17b02f20cda01fc56315ed0036077803f017a003401f82770d05003601f80bd007e02bc08e800d0c0e01f40be83eb0b4105f600686070d5621dc0b3407d807e02bc0068607100209dc14c807d0ef2) (ReplayFast.packedGroup 6 0x340c2a48b4508ba201c18081ef1452007c06a8125087a055424683c709e228f20f7c9d11a062d144e98d63167e07bc10d8349179238320f7c01d060a2cfc4e989d11a26340c5a28807148a0a0420e8cef03dd0ec61828391069a0d3c3a581eb076203cc28a912a8b6b1f6418283910b0e03e409a874b07f6084c6278dfa81e30064078874a883b0c14522807f22560a0420e87150f36084c7bb45b385e207fc79645a586b2365a23bc2f11b2d11d68328b20841307fc7378f38833b0e4407c819d0fa6312c202419d872215fc77a8b6308ee11d40ce82090fa230aa23ac79708e908262bf8b6308ee3bd40ce8c2b17a20c1c184820888eb11d42a98e228b47200c18045a18ffe124a1fccef507f23e020acc1591ba5094e37a8b4d19ee094c565459b959e0f5c570432f95d20cbc572415b906233340ad859587fe004a2c4cc43190505f61b5817c8b0b0dac5be825d138915be1788c2281d303a42c9450f8a16143c202827d1fc23ad46d845699eba2aca2b2c73b2099151e2b28aa10a8e2a722b2c56506e20db455c4565959e0ddc55a440d8c3e2f3a13ec4050f9609f420645518f1a1e3c009445b9076143c20287cb0f8a39147fc85770c1a37e44bb845a842302fc108454195562c74594902515b1147e1a6834b0a3e298229ec1010582147e00c82408a27066c732451189f62c6a286cb0f0be62c72277cfe716351376401883b191513662858c84838b02140e240ff81fe127226acac50e522b0225fc47b105d12c67948eb8893b0764722849c894f1d442df449d8c22004a249cd691af2386c009448b95a23af42f4800d15c1112e308844a88ff20c441788d508f7138c117445b97a2156a225c61300250c36186807e888f066c009443b8ef61df400941b58eba06d43d044338af610142ab442390ae11445cc441d8f961f3c38a84dd0e3510363e7850d0a162922202c50f0a1a01fa1e3c80707ee43ca099ce890e6e04ca1dec75b09610ee61ff83fd00250e8e1788c38873f37c47a0807e8737210c82e880710860c1440e88191df20f443a8834b069a03c403f86852256194c22382b904821bac73a43618b7a3f5c72b43519c3e1c5a16ec61b22c10a6e14d874e84b31e243c58012841f1704584420988ea1b34040807a8107144c288807e8103067470b407f80fe020c040801283d3170459241c98b822c8a0e3cacd156a3adc1118e26837f12d467a4191801a2c220c2cfed169d060e5908b13155e2cb42b485df035e289209ac3831dd504a62e084fb1cb50476583800d15f1042e7eb8d2e81d3238c4df40e780963bd407c89450322072206cc6210c3e004a064c037007206c451b40bd8f8e1ff205bc81905622072054c5670c7d026e00986111ac1023637a8ac680f3100c00940638e66395a021c60d041d00ce646876f099e1af200bc7531a8100564d68b8504460d9c4da8bb70d6e1eec19c8335030a19c435e8fa518c603940738bed10aa3ef44c4401380263fc40068a7d00423244031910a80273ca40468017002a004c7058079008600ca01ec4bd10f20a3c3714033807a327c0108c911e52023400a80170026254448180332292025e1b78f3880870f441eb89a9187a0d4a01ec0211922018c3f040218dd2010c0df80211fe2026c0468e0b007a3d9c104863507ae005400980170dde007c21d80b71399010e01086ef002e005400986eb0dbe46fa01ec1351ef600847f8809b011a010c26a8017002a004c4a8803d120600cc7058097025218d41788167017a02fc50c83a30b0a04e204bc0211fe2026c04680150026005c377801f1c1601e40df82d306d6025c1eb90e5016e206a04bc9a9187a0d4c05b83d11036428c4ec40218136023402184d5026a3dec00b80150026003453e80970b0a28648a480210239025e02184d51072026c00b80150026025c4ad80a91ece053c1cc87fc8153005c00a8013007a382c18780a901b22862054c017002a004c010800d14fa023409a811d1ef5025e70380150026005c377801f0dba025c09a8f7b01360234169800d14fa140402184d51072018c4a8890306be088c05480e501ce03a450c88a51ece032450683d107a6200c69388310ea217740858bed0ce607cc0ee410b9c0a1af2064c22311ee318c12c81ff06c102a636e80970446026c046835f002a004c00b86ef003e04d47bd82d3001a29f4280804309aa20e40318951120602a446f85450a8617742fa80c911ee23d44cd8bb712122e5c0f487ff106220b41e88751082e1e940d08fcc81930ce419d82f905ee3652054c22306be233c47c825906720cec0e987bb05f20f4c277409b808613547058017002a01e400980a901360e5c7b380c90dbe06fc16e81c7135103263748135012e0e5c7b380150026005c377801f007a382c4b386f5037e11cc0ff86350c520d641118a19021610da04dc1351ef63fc4054804309aa005400980170dde007c83e80b701923d9c1aa839f07160e840df86351432039400b801500261b74374809712ce088c04d8e0c8193211c37787fd0fae1b7451e40a98086160426a404380861b7404b4043826a02a4315822f00861fdc06490b90119010e00b801500261ba44b38667030602a4006862b0dde005c00a801312ce007c021803d147210ec6ec8e411985060e054800d14fa04d4315822f002a004c00b86ef003e))) (q (q (ReplayFast.packedGroup 6 0x10c00688150f8e053c1548a51101a27144df88af11c60bc403283bf15ce04fc2e08fe48333344c45785a705e22bba0b6c0bb121d021e1cc85811072003404382c307fe004c27881df0cb205b42ec418f95ee2f1c55d408790722272021c3990b0220e43068d510ffa010c043846d09e20ba40ef85550256116c0e140438c1a160441c8043190e10cc874883080871b7441c85810732063c0cc80131006010a0ccc8d5033211da0c7c60d0f0a1e0c3d580130cc2063c0c68c871ccd0e6641c81259006349c41683fd0895026e04d80659072200c1fd81251b7a349c73383910c26112c30882bd00c9026e04d86c90e6a1e0c4ee409b873200340988459013637d476289c50a2222ba1ccc58110721f6483e8cc10ffa2bf4575839915821bbc59b845901362ccc59a829d1df90196401830500ca39e2385cb5d153a0d9456646c99072200c364865c88b320e4401815b08b2112a2cac5771fb513564df880c838b1b5c422838b038a0fc423984d50f9a0d2c28f8241106604043d6911289ab28144fc84e3049d132e10d82ed87ce4052172c59510610a76528870d037706ec748800d053a0b9488382ec85cb1bcc52841bb9e52473c3ef81bb0e4237d4528870b135e26d44d68c55176e306401686f30dc60a7426a82e7142a0b92242c4cb090a328a385ca510de60bb617687e28e13183c69042af8d760abc35a455d87b62a421daccbf101d0e4e41b86c91006103401042e58e4237d40dd849b18921cac2ae870b1c7e2cd20ddc7210e21064e27d8d5a81ff0e4c17283f101fe0ed417e870903260d2c0dd8f728e6f1dfc39ac83d10062314225882c8e571cf43978b348e531fbc1a647258c16183c00947218db229422b3c5671866347238dc6190c2a004a388c88316651c3e2ce86ef14a115763878b350e7e1572387c7310e520fa2385c7290e7e2a2c33e8b3c883717f420d42ed8e16294426a82ed06e61c36377859c87df0fb41f780128e170f2c26a870d0e162bf2386c4d50e522c04385c36b196a0bb61768ad68327112c41940b5816a064c00c40b5816a064c00d47099082332a371cc8d0ede43c236dc1d304051b363f08c570c8d1afe1ae82f107bd17e61eb809685cf17e417346ab8d224222351c4ed0f4d17ee2fd8c7c875f0e3c1d742178bbe170410b8062890f07e424390068d0707041c4842480e710141918657046627b2003c4fb0b261644003814700e612621e6c83f07e230dc42e818d07990c362ea80cb19a9052682489af18aa174c0a4830c8cfb1a342358b9a8cef0f6c71643f98ec60f6440d419d8f8e1f141c8819d0afe03e477580df07f2156223ec5dd0aa611f440c4675a1060d4a331c38d0afa039a32fc2f5018e0c72243c7b90f7a121a32ec44b1061108e79b86970d2a07e421146578af23bd2099c49b19c103ae02d8132815f0d5c0574003800603aa0dac667036908c65a882308c9f199c767463b81f645ca0cfc36b033d06560cb819488e30cac238463586da1b8a19bc66f066d179e2b085e6878f25fc5ac4309860e31ba062c00d01890b3618283c6826b0bf409a41558f0e0b3207dc30702a901fe07d807e82a7054c03f40bb817601fa0aac30900fd02e605c807e813f027c03f401b8036055200cc01902a9040600c81008c5f100c03d46298b822af2313c5c115f1189617e83fb0269188e236857d0ab518762b880cd001d09f62ad85590c42187c13e461b8c1a21420b1c7ff011202141178162893b1ffc4208d790939185e0258b668307007c0c14607803e2aba300cf2915f116de2e08d448b37166c566402181b2252c01045a58ffe20ec6a983f51ad2188401043f58ffe20ec6a9882d10621e341fa8020827302fc06d81388a7720ec443418383062c0a04dc7ff107211dc1ff83fd013511de41c87ff106220bc3c7844a88eb1e5c152807e883b130c35e43b189f2158c6179048874313e42b18c7e8737174c4dc886f135e32dc64f82e3110a2fcc458803d03650c362b184f91b8e412217fc30b06190ba62ba8c4e811b14cc31585df011a418a121c7d1069e07ac3a54209817e4212084c567135a042460c80b683df0bfc6e640bd8c1a1552046c00d164101064038b60803f1b74020801f0dba2cfc05e8af103de0bc41218209011a1ba47818359166e2c4c33381ff0a022e02104c209003e211c59685bd03de02f457882f10dea1694563424385e21f5c59b866701c713ec45780e283df14ec00f40bd803e161c05e8105874233cc41d83f10f821f1c1a58831105e37ac2718d2c817b007c1d0858b169a041405e8cd701b62cb45898a6d08ea251a05ec587003e1bd41d08847038202f41f3834b084a0f0c1744105874230d200fc6f503de003459085c1158e1ba459b8b03003e2bc4082835f08ed08263748b3683df2b1c36e8b3f003e2bc41118b0306be2a3c52b8a17169a102c08280af815e2832082ccb515b903c61af82f10411007e5638b030dba2cfc5478a57142e1ba459b801f15ba0dac0ff810501e603c45904125900603841fd88391062349c30986111a5903c627d91050b8227146d588e92016310c17a80d5a0a20c82020c0f31641007e3748b370dba16d458980f31642007c0208b2c803f1b742da8b130722161c0798b210a0222941d880f501b61f643748b37060a03c41218b4d0be60e6c4e989d11292) (ReplayFast.packedGroup 6 0x20fc07c81d901b6422c53b451383b629ac4dc886f136a318c54b806b00da0144037804f00a617245448093011e097c10d822314de3c34045c2fd0115076e4dc886f136a318c2238a8f152e17645498093011e0dcc0ed825f14de086c1fd830506a621cc539883f0a2642e2223ca9700d601b4028806f009e014c2e48a890bb22a4c04980950cfe29ac1b9865d0c9215dc3f18a830436088c54589b50cf229bc40183fb060a266c3d287a706a61d4438f87150e261db413f84db088d19fe45a85d915260de42dfc5bf0fc517662ec86ef151e19743748a828cbb01ac036805100de013c02985c91512024c04a81ff0e6610dc80c87a683b701ac036805100de013c02985c91512024c047835903b515de04980950e4615da32cc37d0cb232b43f34659811e02441be8122884b024c04a84248aef15dc3f146498126023c1b98c0b0fc5184e1b987e28bb332d453545c98b92176454985f786f20dcc53983cb14d51766028805300d601b4037804f0da60fa404980950bb11726028805300d601b4037804f0da60fa404980950b922a4c2ecc6d7151e1ccc71d87a68b931b4c12487e3136a318c65a88d08b7f325443942d59c120b522dbcfa5043e3374268846283e7203c2e385c51101000e0138881131621e40f98efb018e244c0018f4a8b4f441459043f38ffe21043c383f28b2f199c586447394b6286c5b943f3905e20b41f9844a83b30e241f88ca703b220cc3e687830b2d11961478faf03a9093e41784730f1a093a1adc30f0e162adc1ad8a9a884b1ccc2d341d58d1e0752170c2e110920704212802f102110b621685911f1a12b421a84c908ae3ba423245b5880a32ba2d9c56d1ade26bc6108f471b92173482744e989d2178431e45a78fc215de60987a68a3f2d3c598856d169e1924667451188c61324267859084df19a4440887d11b2216c2158a850e0a1d64137450d90c621f4456885b085630a2277c4ef15522bac7d08b0c89e713bc7ff850c89bb3ffc3998719101511de3ad8fec888b1ccc40589bf1832271449e8819103a02dc3b0818116e2249c22284ad08a61262222ccc30a5e028c79b43979ab202c463243778c0e2c8457885b716250dae2e08b1e8503275c4b289d3129224f4714856118ce28244fa8f471b6a3b4a13bc27700c503560ff836b101e2f346d589c50e7e0bd417988e901aa310a13bc4f3138902c62e480b0808319fc020425384a6208a12ac2810b7d094e3748b3b061e1bbc5a686dd04a61ccc5d789c701be34bc59241a59cba2c7a08dc7231cad043e2de8af8808b1d4436e86e90dea04f46fa8a51008a2cdc00f8b45169a2b1c59f804d0ed21d9c00680431642046c578822309ba2cb42de8607151e295c581880b035e27144e48d131292358c4b2869504ee33742268b1308ba10a4231857b091a248c273810f0bca190208dc0450dba04f45a68043165a003459085bd0dea2b1c3748b450c0e007c59b8a510ea211dc0fe8b0310162f340d78377138a272c56e8d13114221bc1c2868903e244dc05f8d1b082609541e881a5023507f6021853b07160fc441d857b105e20cc3e6851f069a022412740458dd2294436e8df5027a1bd43a881fd16922cd459e8ac5001a010c58f8a5900c627144e58d1310de1a5c6bb81f115b6053c02282fd070a0e5c29d8c370b0e11121cbc385226e02fc37a8ac50dba2c041698d1b155a270c2da8b10808b1b7459e86f5158a1ba459a800d163e018c4e289cb10de271c4cd8d631196010c7498df51986113457782230d76117426e8b0106be33d41698eed04be139c1e880451a4e1fdc24641fd8dd2294436e813d0dea1d4c3ac8b4316662b0c0068043163a296403189c5138e272c689899b10de192c34489fd029e07c40fe851115da15dc1cb855f0af6161c4b68217155515de5618a4f141e2bfc1af82d319ea34147ca81ad2319144636e800d163a1ba45998063139621bc37a8ac30a222c3c2bd839715fe0b4c68d85b51555144617e8385065202fc4e1447788ee1d443e087eb19f911de5a68a2d0dba2d0a078caff149e2a1c5078aed068203c2121c30501f23bac3a582430502084c3118fe109b61c7222dc57701de37da22ccfad202110ce4208be90cb904762ef85e902390e963b085f71ddd0e6640183be83bf20241df41dd905a20bc1fe80d88387112c172419987262b7204dcb210c0e374c56e40879ffe01ce2c28ac280cb0c2403940438dd2010a023c75f18a1010e65a8399010e112c3c9806500861bd4794878f0f0a1d4404d8acd159e2b6456e8ab5173a193a021c043001a07ec04d81df03fe3ca41cc808708961e3c3c98df50f0a1d440068047163a2c8457c82d303ba0194573404783be06644c1830f107216040e187fd06aa1bd47948399010e112c3c787931bea1e143a8809b00ca0e94083801f14a207fc2d9869713ee28dc5718aef12e20b4c7e58a8504b6098417a82f3092a236c02341df83be1bd41cc808708961e3c3c28ac51cba2b1a0ccc09b0dea0e64043844b0f1e1e4c6fa87850086003421981ff15762af4280819883bf1bd41cc808708961e3c3c98df50f0a010c04d800d138a10cc0ff8abb157a14040ef44339a26294434b41df938a026c37a8399010e112c3c787931bea1e140ccc0650331070e1cc808708961e3c3c98df5057a1e14414882b0bba)) (q (ReplayFast.packedGroup 6 0x1a0a03dc3ef00f628ec19181da84e700ec01c8e26823f28ac08f8a2f06fa15c4110c03900761f9c4da8bb7082e337452b86e51495047e515811f146615c41ba8035006e33c44db8cab1fb9047e2b8811f04421f9208fc9b71956047c110c37b04230f2c51d411f807200d401b803b1c4e047c1088a4a813b0df41b3827280a7027402983cb1465027651d80531466027452d80f3147e00e401d82210cce389c35d835506f60de41b18bb7145628bc51b89b500ca0cc66b78a46844328ec0298a33013a296c0798a3f04420d541bd837906c628ac5178a370c4a01944264221813a296c110800d0386290a110c0531466292c1108a3705fa03cc51f87db013a296c01c803b14be1f8c4d789b518aa2edc24d8ca30cca294c26c83308443027452d8039006e1f8c0cec9b5135a2edc5c28e590935014e0298a5f001a290c04e8a5b033a28ec1b781c3a20e1f8a0cec19d00a6297c0068a431082314c523419d80a6297c4208a47013a35bc52d4053813a296c0798a3f033a1f143e381c3176e26d43f187e106aa0dbc1ba835d0abe28ec5158a371dd63bd40298b628387070c65b8c55013a296c20b8a57007600e465189db19ba126c1108a3b10923c8c5234221809e191c1b7880f101a116411041c3813a296c20b8a57007200ec4d787e319ba0dcc52586e7145d067604e8a5b01e628fc0ce8a3b03860d541ba835d145630d451b4417807200ec8de437f88d203ea0e1c19d1476027452d80f3147e00e401d8e27082e292c52b8849148e070c4da89ad176e30645c28ca301920c14529837f1b9d070e04e8f1b14b5067604e8a5b007200ec1b7819d0386294c8208ca2882f027452d83af807200ec3ad8f710fc5070e01d8039013a296c1b78e27149619e40798a3f038626bc62a8bf10663441452141c3813a1f8c52d419d813a296c1b78a37019223ec4dc90e6813b1ba4525833114be02747ff8a56813b070c1988a5f0dd2292c33380f3147e21144218a3b148e02743e287ed0606258c515819d146d027651d8a5f01e628fc01c8035007633744ba897d18aa096c47d880f208a027422d8a2f075e28da1bfc4050a163be42f18a4286631ba452580390076003402188371486291c52b8063138a358c66e42b5807200d401d875b0d7a2f0c6a74273945604d451b421f9e5228ea0edc36f1465070e65a8a3281e7070c52d80f30dde295a079c21f1496070c52d81db0f3a00ec01c821f149633745db89d512f6237c0e18a5b0d5a00dc13985490bbe03cc52142738a02290c00686cf14bd087e0e186e914b5076e52380431ffe297a0ecc6ef14ae292c7928a2e8387158c35687df005a290c2808ddf1f81048617b8f1081431d945e0842f04e502562458ad4812732d456940918ba63afa047c04f00463e8c02440519b0a0ef2027c04f1526023c37a8a66809f023c533804f00a101ae06d83ac809f01ac027406d900620f439a88c50f06070a027ca73009e16fa035c04f0126024404a806d151e1f8c4da89b7133625943d287510eb62a5c198880307d6349c41a88410bba29fc2de864080a7137c1f7404f80da2a3c0278a7f0ada01ac3f08331136a266c0298fc880df036423d406d811e1bcc533406b8b7a076c3f04053811e299c3ad80518dc22a1a027c0a1011e299c037806d00d6014c02780510dda0fa421286f3151d02861aa808f14ce3ca4539837b06c60dbc5318a6f14d601942b18a76811f176454985f70bb22a4c3f189b910de3c3410f8a6300d601b4028806f009e014c2e48a890126023c2ec8a930fc626d4631825f044629bc10d89b7195602440508a770ad6048406d81d905fa0dfc1a741d98bb22a4c53b821f14c615ac32c80cd14d502860ec806b00da0144037804f00a6172454480a10eca2a2c3a88093011e176454982b50fc626d4631825f044629bc10d8249082e0dfc46887430cf2201c18283e7057e194c389900306a601fc13f849f0025105e035806d00a201bc02780530b922a24049808f0bb22a4c3f189b518c6097c11184cb14dd087e035806d00a201bc02780530b922a24049808f0bb22a4c3f189b518c6097c1118a6f137221bc048821f082e29cc1c48447186a29da223c1d90bb22a4c15a87e3135a306410f881d0bba024404989b910de105c53985e91e0e29fa10fc06b00da0144037804f00a617245448093011e176454981d90fc626d4631825f01421acc1118a6f043626e443783d1102e144c1d88a768143176454981d9056a1f8c4dc886f1dde1774223856714fe028453188731e0e29ca050c06b00da0144037804f00a6172454485d91526076415a87e3136a2edc22389b31dde024c0478c6304be087c4db8cab0f3a288c04889e30ad6196409080a10a7e215435a8a75130e199c3a08e72888f0764035806d00a201bc02780530b922a242ec8a930fc626b460c881b07a2024c04789b518c6097c1118a6f043626e44378a770a26298c2b884468a274074786444780d601b4028806f009e014c2e48a890126023c2ec8a930fc626d4631825f044629bc10d89b71956024432c8121019a036c53582fd06a50ad60ec806b00da0144037804f00a6172454485d915262a3c3ad90231f91076e4db8965056907662ec8a9303b217dc3f141d9888e2a3c54b85d9152626b446681db14d6144c1b3837906fa29bc5398a63186e) (ReplayFast.packedGroup 6 0x140e07c85a91d010b2e3af82ca8287248c48f8e8903f201740a1821e89e71cc4397811c89bf2cbc58a90870bbe003459142938526265a26dc7f50aad1366804864702390ece1d985448443088445641079756041a265cad10a022b4a25ac597161d126e01d8b3289270d5c1a288f506d1122e0ed811c890306ec08e40e781ce2cca239c6671d8d07ce5618fff158104860f285f309e62c8201ac0350241013e02781f2800700d4027800288e3013c2394465809e119222dc04f1319111e01a804f0b6509be027803504dd111601a804f0a1910ce01a804f0bf10a0601a8280884b00d402790d881ab013c01a80d4808f00d402780468737013c01a839a8847013c01a8422882f00d402788a287df013c01a867c815f00d402780ae81d7013c0754015806a013c00a4097809e00d404b4239806a013c11c43cd806a013c8274167806a013c0b3403d809e00f21e5c04f133d0c7e01a804f063d04ce0278132878f00d476843af809e21ea1d6c035009e140a1bec0351e790da601a804f0d610996027803504c90d9e02780350d5d0b8e01a804f05c5095e027803504ad0b5e01a804f05ad0d76027803516dd0a56027803505290d1602780351e710d0e01a907a867700d4027876a850f013c01a8286866300d42834309806a2e7a018c04f006a00c217dc03506850b860278bec858f013c80042b3806a3cca139c0351df5097e01a804f1d95096e01a8860801700d40054221806a217a10fc03510ad084601a885a83b700d442a41d9806a013c5b841c1806a013c44441bb809e00d444241b1806a013c43f4077806a013c03b419d809e220202ec04f00b905f6027887c823f013c5cc411d809e21e2083c03510a503fe57d811d15ed03ce47089c9101d03c6027803515ae2bac0988a0b15fa05f456040e795b203c456140c9806a0bea01cc1c10afa00e45c5409d8ac62c4a029c4b509d900ee02780350b8213ec399810b101626fc60c88e31a7211142c9403989ea375c1708724806f06ec72b4035806a03fc517403580a6296c1a2805314b600ec527803506ce0df41b98a37145628cc191823b0b6900d60298a5b0fc626bc4db8c55195600e451b8cb5146600d45158f23220a291c85f8a42806b014c52d8035006e15c47ee4039807226b45c2809d14be00dc0d8409d80a6296c07f8a2f013a28dc1b380e7147e00ec52780c9148e18345bd87cb0db2295c3f1805314b60d9c01c8035006e26d44d68c63170a353c19d8a3b07a23fe2064c03b149e041c0298a5b0ada03fc517809d146e0d9c079800d148613ec01c80350fd226bc5fc8c210a521a4c6c4409d819228cc07f8a2f01ce28fc0298a5b0076293c04e811f148e15b43f480e7147e00ec527811f148e1b4c525800d148626bc62a86d900c6295a04ec05314b602741bc83f11475047e306846f16f60eb473d840501fa39fa064c0ff145e039c51f805314b600ec527830f06e6047c064880308e1047e07f8a2f00a6296c1b988fb13721f8a083c6d3149503fe01d86e1149d03ce00685c11485039e299805314b6158c6ef85ea80f70fc4401843280a700ec36e8a4e807700ec02986670dd2292a029c03b093625d44b5807b00a6076437a803a80a700ec37a803b1466126c4be805301e628fc51780e7146e15ec66040e780a603cc51f803b1ae628ac47d825b007200d401b836506760f0451d8d4f07ae295c1c98a5e80f71ba401dcf2901ce28ac52d807b14be03cc51f8a3b00760d8c1b78a370c4a28ca01dca5b01e628fc03d8a5f00a600ec5238f1b136a2edc0ce8a37093619bc2d08a528077296c01d807b00da297a073ca5b007601ec52f805301ce3ca451d80ff00da291a07fc035006e15cc0d78e430fc9039e083836906ea0dec1be8a37146628ec51780ff079900ee03d8a5f14ae00ec0738a2b10d6087a073c07b14be295c01d80f3147e039c51787e306e60de41b38a331476344451b403b81e628fc0298039006e00ec4da89ad176e2e146be86bb0d7a294c3dd87510ffe124c4178a3707a20cf2073c0390076039c4da8bb719ba1bb452540e781e628fc2be807b14be014c3f18355023e28dc07c82b51b8610142ab80e708f203620cec039006e067203dc07b146e076c52b825f075d076e03d8a3703b6291c12f803900f628dc01b822103630cec0d883d70421088647d89b91e35076e03d8a3709ea08840ed425f86ba0d8c108c211146508860298039006a00ec6318bb71946337435e8a5314961d443a187b7058e1b9c517836704bd076e4da811fa1ce087a03dc1db01e628fc08f857d04e601ec110427381e628fc08f80f905661f4c20282b5145e09cc31180f3147e101401c85dd1bb6136c2718bdd14a50ad61c683088567047c0798a3f0afa2d8c234846d01f609cc517838d1d5a0fbc073427383b6047c0798a3f04420d541bc8eeb07de28ea0edc1db0ada291a0edc11f0abe03cc51f80f900a60ba403d81db00261c240dc860f0fa6185c64e8deb145e295c15a8a3a83b7047c0798a3f0abe076c03d80f9007200ec13987e30bba26d477a8c87176e101420b8ca3230e295c7468a5284e73bbc3ad86e514ad076e525803b007233745db89b50abe047c139833100f70d540798a3f01f2014c174807b0372183c09d86610902156a03dc0f3147e03e4029801300f604d41e3901d0566))))) (q (q (q (ReplayFast.packedGroup 6 0x1bbc04540d38bc613ec2e5880f138a26fc7f6893d1832238c40e80b705ce16442c983d1099a04fc0dd81d920522454454892700d209540ab852f028e10ac25682f508ae3f1424c408b806a022c79189bf11c6094c3e087d71b461f0c2e580ef052613ec2f18591091e093c40c87511ce9022e01a808b01a6001465a86dd0dd2037c0fd829304a60cac67b81e50ac20a0405b8f23138a26fc49e894918fe026c6e9841b077a08e2140c0df04a6172c4e989d1127a315404d84dd0501034e045828d0af6034a146c6dd051226fc60c89c5127a022c01a825301be0a4c04d84fb0bc60a346cd8540851b3cac860884e85133c8c01a425581463702127c0451b1a144a045c0350dea1b74377808a840f0d940ff856e8117094c06f82930bc6172c3748cb519ee022c00f84770163283c24d408b9cd20bc42e5856906b6016201ac6e90dde2cb459387330dea1b7455f85cf040e00d4574838501162bec1698bfb0ea229643ff83010f9e0f241a4825501c20ae4120408b870a0bf43ec883b186e022c5c480b0806b081c36e80df052613ec5938b291bee0f0401a42078dba037c5938b291bee081a01ac6ef165a199c3998a0715f6202c6618e5b138a271c229845505ee0be401a8d131ac6266c0ed8935036a22e42768cf50f4e0b444e742078dde2cb43998bf515aa344c6bb8dac83c321940f041fd86861a620f0c1bb05190716276805d126d06c64ba899719be0f8c0da821f1f15063e0fe818f049e0fd20c7c3f11076010c0e287cd08fd05be00682fd031e0ca40b783fb01c2319412080b51b61063e2d187cf0ffe0a440c78d59104a0a6c38a418f83c209020adcb4709122d2a050c803010a0ffc3614005852e00142ee90ba811b06c447f40058dd200140c780ef01423acc41b808d01fe3b540ad87ff0bba081c3a8883507a20ecc1af876d065d081e0778005031e02847598837011a46d407f415b814203bc7598837011a00140c7829301fe01140ad87230dd23b546a08669132e31544c08c05101502360468b2c800b03bc00286eb1da903160b280b4800b1b7c062824901de0a4c0508eb3106e03fc3338005030602543998b7d138a271c4df899d1a26358c4cd8e03086e33a470081f9040e2c2c2f281c103b20cc41448bdf018a177419781d70f521ae2144c429043e0bd444842079ac614042fa83ad115e075c17a82e10d75069e58582771625001636f80c5049203bc14980a11d6620dc07f85dd000a177c28085f50be2281c59681a7065e1ccc333880d133a27144e381c10376344c457899b117600d44988e03086e273c228828b0d45069e399830f0cce092426a8891101a26744e289c70382344c4cd88bb086e081c36d4005861e1b7c06286670d160924077829301423acc41b80ff0bba2c2c58980d70bca17840c8873304ee27144e389bf1a26358c4cd88e30596070445d8921000a0cbc10382030012069c3b687510d7210c428842078f522e42002c0ef05262c2c2f085e501423acc41b8b130e661b7c06280ff0d1606444e3899b0596070445d8899139621bc4e28d6311ea344c13b866704921774103815b0ffe0a243a8883507a2001414587a70c6e1052002c203139e39c4002833d1e860cd2144c6b7172239c2103c96d07c6080c10382891de515de06380cf091514f64018dbc818b2ca40628b0e831f2afc0628aba82b72cac58880c58bd2177c129800d0525028629e80a11d66094c377808d02b61ccc83b87d70da203120adc08d04a617a436e8b0f03ca1d6c04682530bd21bac0c740a18a7a03fc00682930bbe17740ad8803161e20c44168dbd07fe1d4457280a10f061e340468b110e461ba437a8b0d0c9e2aea29ec0ff0dde0a5c59686dd0bba200c418882d1b7a0ffc3a880a10f1a2cac39186f5165a2afc4b9914082b7200c0ad41c597120e2c37a81c506960d3446a853c83232c3458981e500c606422b9c573164a0a4c59183790fca26e443783db135a3064548457385262c8c1bc87e50c562c944d68c190736095c74f856b8db22c721cdc29316460de43f28b25135a306450180b701261f944d78c550c8e0d1c1cd880c8a932fcc7394097a09226b460c8677135e315432384f90ac631fc64f8347012e20341ec839a895f1bcc55e42558d0e0952253cea110190a4e7948af90dea2af43748b1b196a2b4c2c2829287671ccc1698ea88693201c1e484a71c790cb61e08af885471d840ec42938dde2c82128c3fb1a4e138c751884b0336065c41040218f1e0082127c5a50ffe354c02183f1049d08be0448085045d075e0e088c3045506363de8beb119a0eca069c0d3198105ae03c8825104e1392055c18d02d60f3c00c8631069202aa046c08d1625028611785ab002501e6200807880a7014c337875b133220644e989d11ac6260435a84c90b31014e3ad80a1095e34e40eb8983130a260464f89c7132e1f8440587a10c66014a0ebc293054606240e088c30eb6052c40689c5138e358c64f899b1a321f8c3d1832d03ae094411544af93a627444ea8c9f18aa26044cd87e1101616643d084af0c7213b2050c2930eb624c4050892a85471d6c6a340a18cde24740dd81890bfa2f040508462852719bc3ad82a313aa3efc70482ab05264692151c75b13362edc3d182a31a3114fe14e880c8a270a74405450d99da2ce2283c2f122dd) (q (ReplayFast.packedGroup 6 0x22c0068293008a1b740028533006201e4010883b0146172c04d8aed141e2cfc57f82f100c61ccc2c283571bd22a0405389c5139236ac56180bf019e031c555866d0cd6344c47a896504020f942118577034201cc78a409b806a022c0068293008a1b740028533006201e4010883b01461bd404d40a78116003414984fb006a172c45b8e5b0e66181a051c4fb0b962ccc5058aeb02622bf440783571bd22a044e289bf1396031c47a88af11c621bc3388673043e084445580730b26095403ec07d018101ce44b85e10bca07640768fee80431bd40398005006201e4022808b001a0a4c27d809b15d604c45608b3718762cd43ff8d690042077204dc0450116003414984fb006a172c04d8af1003e2b1c1038aae8137199c39982770a0e396a039c005006201e436e80450116003414984fb006a172c5768b33167e0bc43998e5b1bea169437a807315fd01e604583930009017e462840d01b20b92018c0050a661b74022808b001a0a4c01a8acd15b227cc4a68ad7033213ec2e580630e6609dc4e289c718aa396c66181d31ac6266c37d82f908a61154005821f036a06c449781d90ea6179424c8360800b1b74022808b001a0a4c27d80350b96001437480310f3a026c2b0805f159a2b644f9894d15ae018c3998e63138a271c4df836112920df437d818d09920ccc0e0405f8ac213ec2e58079138a26fc4e4893d1292238c4b28c5d0a56017c7a3869d0b22164c31f89f5014605e4457825505e60882051c5611f1a3d1c21a80c880f3018c03c409b95ca2b440c884b519a100c601886ef003d01e62b081048063011436e80050116003414984fb006a172c836803100f22b3456c89f315a23e840728947129e308448888fb0a5614a42c880c3085612b404d868b0dd62ad41b28223078e0bdc19c409b8116003414980350b96001427d8031008a01e45668ad11f42251c488859120da308429484ad0a56032c0618c5512d627cc36e8ad9129a2b5c489806305ee09a422286f11ed62ad203cc08b001a0a4c0188159006900c602286dd0116003414984fb006a172c54f8aab153a0bc40188aa90cce25ba018c6eb15461b74022906d000a022c01a85cb001a0a4c27d8a9f155627ac54e8a9b06b600c43748aa880630bc42ed8667142207fc489888d0f7e22445bf84611192251c4ba8baf11de24e422a83330cbe173401840458dba0cac045800d052613ec01a85cb008a0014053855f028604cc03c883701360a244e289c7137e272449e894911c6259429585930c7e040c06f84e9014605dc5d08f1307962aac55487330df5026e34580a7011601142af8005001a0a4c082803480f301e4374838f070a022c02281430266051c04d407981160fec0458045028604cc03c86f50dd21bbc04d82fd072d04ce1f8838b107601e409941438b0e029a099c83b0dea1bbc0c7410589f6172c8828d83138a26fc4e4893d11c6259429585290b22164c259842b02ee115c0b58914814f1ba405340c98ac23e346338cf91a79029e01a85cb008a00140ab808b028a003414991051392259406f89c5129224f40a180a7019225346fa84b505fa0e1466081630ac23c4c698816f01b602fc89282631a65037e3038d6d16050326045800d0526011400284fb006a172c0ab8145220a26fc4718593112202b40538591138a344c0a1832b02660e1406f8561161e27fc58686f5034e1ccc7018abb03ea10ac06440df89f6172c88289bf11c6164c4e2893d1b0614ac0bb80bf226e07c408280df112605ae4538254826744144e48965138a25242e58ad1159e2b5c56c85611e26085c639899d0bce0f2a053c08b001a0a4c022800509f600d42e58157028a44144df88e30b2616444e48965138a252449e830f0306029c44882ef07f605ac09940a7896a15847c68c671a7a029c21a8cf88287055c0458045028a00140068293006a1f1c3eb814f030607441fd813389f6172c88289bf11c6164c2c889c51ac6344c1a6834b01b6086c0998561096a2c3c4ff8b0d19ba392c13b842f02861442099c4fb0b9644146c189c5137e2724689893d1292358c471896518ba14a47a385cd0d3a16442c984e9096610ac25a8b0f161a05dc744813283a31f5c3ec808b008a05140ab816b87220e3c04d414587e20e2c41d853b00f344643e08e77097d0116045814700f2022c2bd853b008a1ba401a85cb0dea026c1c28cc1056e07c412285a302de29e4202410596062bf413b8afe8137022c0068293006a026c5818afd15fe2b3c55c81ff04ed026e2a3808b001a00d42e5880f138a272c49e886f0136041470e879504ba2a6a082ca9d156a2b5c1698733094d01e62bd808b05421fcc045810501fa1f1c3e0861f01b201e41a58d2d0fd60a9a082c7c70f8a1f042ab861f0c4201e43948e78808b022c1c8857f01f201143e287c71dea3bac1a7861f0c5d01160458f2b106e007c1c8857f020a03e437486f5008a1ffc1214045811620dc006829309f600d42e580451bea144c14e89c5138e26fc6ec8d131ac6266c4c288e309ce13ac5ff87a3083e1a5c661828b02d635045618ac502960a1c0e885e50b2605140a0826e82d720dc0228aff15722c046bb824b17b22b3c35c848f18ca11740b541578116051e41b880304a214f206fc4fb138a26fc4e4893d11c6259429585931ada280405180d08117) (ReplayFast.packedGroup 6 0xa4c59185631612050c1498b230ac62c247948af90ae22a9408189ad183218ac1eb8b650db22c7474f8425030e01e425740039e522be41498b2306c62c840438a030006158c584814307ae10cc08288f5163a01ac60140039e522be4178829316460d8c3f283471ce626bc2ea85d3196e35ec54c851d051e000c04d4087812601947948af905262c8c0458b25010e2c243158a03012d039e10e81d6811701b41498b23010e2c242b1808b028a2c94225829316462c8404380e702c601943f289af18aa0c140d280bf01de2c6a05fc27f0cf2194a045cf2915f22b9c0a28b2508962c840738163028e26d45db8131163602fc3e787d301161b4c55e8b1d225e3e1458f40bf828a2b9c1498b2316423ca457c8363164a058c0a38e21135a23344d78c551842021c58485dd03f6158c7d0820b154a036c2c181250caa022c55e802301de36cc2958b1b163e02fc33c8995026d022e7948af901da022a0a2c2931646021c5848065209201941498b231e522be459080871612177450189af135a315460c881d0bf6158c0a48feb05ad021e07381630bba3ca4392860f0c1a182c59280871642051c4d68c191a72207440c8b1f05321d6c0b783050a1e36845d28b1c810f01941498b230c1a2c947948af90e4a039c2ee87e31dde05ac4d789ad05320f6c62a8c1902de0514407880d02e205e413f8b1f0676021a0bcc30502ef03141df41718c1a2c941498b2300ca3ca43f189af18aa203438f80e70e4a17740b58299060a058c80b8353069a0ea410d823d057208dc2bc8b1d080a15646ed8351163d051607387250c1a2c947948af905262c8c03285dd1dde05ac14c830507b618ac2e18135157a2a940a28353047a2c743b785710735051607387250c1a2c947948293164601942ee8eef02d60a643f189ad183205bc2a9854d0a9e05145b481ef0d0a18ea0a2cb1f0eca2c746f6814482df0c143e48807163e1d9458e823d08fa0d4a073c0e707fa17740738f2915f20a4c5918b2507a20fdc573836302d70a4c0b58b2281cf0f442ee8f2915f20a4c591844b164a039c55e837902d5039e7948af9164a177464080e682d732043f1416385262c8c0b18b2508961e143c78b21163e01940b840af815e0bc4116416385262c8c3a885dd00ca3bba0acc5051225053e0c48416828f019414987e3164505161498b2300ca1f8c4d78b1b18aa33b458f4065828a058c045814505262c8c0a3814505262c8c0a7814502b2058c1aa806501de1bcc590416385262c8c55e8379065905661498b23163215b40abcdf7199d053e57383630659051e552837b06590516569829316460dbc3004143964a388441e805e82770f540ec413388962142098c2931646397c873412180da2c92082c43311d223d46bd851906d1040e1498b230fc60a4c591835506f20d8c55e806515cd03c61498b230ba632d41a38ad281df1ccc58482931646339467340ed9cbe039e1498b230fc21f8c873835506de0dec5738ad3154a01942b18b0881cb2c6c0068b3a81bf1f944d68c7f02921202065c30b087d03263338cdd055e075a060c4bb08b502c611483d3066902a62e08a03014f174c08f407d937221bc4d68b8500f9028e1498b2300462af4399808b8dda2c6a023c79f008e022c208409b8baa174c62a8a031226119440640878b82175450184f280f30de411187e3170e3312011c3790fc60b4c4dc886f08220de416987e3137221bc8d489b51336021c6318023135a23342e58df70b7201e41679021023e139c4598933083206840bd81b301463bbc0f485c10ae213b42618f8d01362c22051c933098a13b204dc60d1c6901e61bc87e3136a266c04382d318c6008c4dc886f00f2022e0bd8418810f1ce40df40238046009c130407985620f441bc87e3135e31542e0807903763ec408e40799bee134c3ae876109a21d5c38c81e907620dac757860d161101ce3c780d880c7177c054405980ee2372028c663008b0ad42024043900e277a01ac2d10ac9007e0dc80f502750016374800501de00d43778cb5008a1bd400f804300a21bd42c08fdb060a016436e80628087010c36e8cf680a3001402182930b82094c1bb8051138a202c3998b0d15d6351455440518b8213ec49e88e9129200c4277803b0be62a8c55d8ae503fe0e8a00fc005008600d437780ef05261704129801f0dba048476e80510161011637a80050086094c01a86ef196a03bc14985c10c561b7467b8e97008a007c2a38add1606203c4e2893d11d201cc6ae8635161a07fc55d40738c0e2a6c12e8aa8806b1bbc37a86dd006a053c07782930b82001402182530c563ca474b8045142e2cdc06a8ac680c70e2c1f3834d06960f1405a8db1059a090202cc7c70f820e2c1f3834d06960f0c1e280b5077e0ae46cf40358dba001465a80ef0526170402182530c5633dc01a85951d2e203c4e288e9008a007c5578b37158e07fc31a4045901e26fc60c89c7133607cc1698087033e2ccc52083db07b235047f481bb0f4a1ce47e94035800a32d40218cf701de0a4c27d82531cd200d40f980451666039c26e81ff108e271478188e9074615a2022c359000a010c12982f1196a14cc07782930b823ffc078884700b23c5a01ac2f1167e007c5578b37158e07fc3338c61074500c601480250a5d008626084cd1bb1001665a86e9006a))) (q (ReplayFast.packedGroup 6 0x200c006817905720af4070876d06aa008c30680651bee0a746c44065800a008400c800d10060fec0bc827b05720c1401182151bea0af43b6860d01f217741358003168e16745a08ab1165e3ac472b8d3b138e25844c287010ea62d2c4fc8d6d1609008e0028019001a200c1fd8179057a1db413d826b00420c14117806d14a201bc3ea8023162a32d456f815b101a1a044e28d23127a07246ae8ab08047001400c8021001a200c1fd8179057a1db4117806d14a20ae4070835500460e348c78e728047200c00c800d07f605e415e876d045e01b40328841057203841aa802280df003440183fb02f20af43b6822f00ca193432882b901c209ec05c843d08862874096848c80cb021404483fb060a200c00690f91cf20af40bc40198032019487c853d0336112c0374065860a00341fd80191006031409880e101ae07b43ea8065004202ac1c18a1d0eda02d403c8012816b001428487830ded02ae0028305001a0fec00c8803018a04c4070842101ae07b43ea8065075203e428a408d800a416a032c3fb054a0e3450e853d0eda0e04182800d026232c440180d703da078c13a80ab026e019403cc0fd0a2901960028e4f0202152c3c1814310a100660328018803705b40b2801a80330c141fd8353100600643ea81eb0d8a090201bc005168e2ce45648b2f15be046c5b6864a8033001418283fb069a0d541a9821b0042200c006800300f209040f38019077e06540cb806d0eda1d4401b8b4716722b2428689c51a26192c0e540379bea1f8c4d789b518aa2edc35b8037165101e618283fb1006388c36180bb0b3e0fec711830506a60034033801b00f21b1c3b64021860a0fec0108353100602340f382b9076e1b0a046c6e50042023418283fb069a0d4c40186c7047a43e42108132811b0084372830507f6099c0468803077e04fc1a6835506a6003440a81950032090404482c11cf21db421085dd0552008c074408d860a0fec40183bf06a6003405a8019011a02247fe8240816b0c144018195024e2eca046c005060a0fec1a68353100634b473c876d0842186a032c30507f6099a010c3fb060a200c006817700ca0fec1828803001a02d404482bd0eda008439a822f00fe153c2a9867b095239b2010c005060a003440183fb00ca02d415e90f90572375407083550eda177413580db102a214430680210daa0e340ad82a9231e1f944d789ad18aa23344078543041d00860028355053e0cac0068003102a040c1c182a900462d1c5a58ac915be2c140e480e90e46067c085802103020232011c7e3135e315440780230b4d040e002835501b6003400186d302b6463c3f189af135a3154466880f1d76083a011c6290046189a074c005001a000c5a38b4b039203a472e40b58d860a0c03380b480cb0fec1828803001a035c13d806481af0e5400c4065996a200c1358065089622fc3b68275060a00341fd813101c2035c07a812b025e05c400940d7800a09ac0328803089622fc182800d07f604c407086ed075102b64d78c55001a44140014065800a0c1400683fb026203840b9876d0a7a02b407e80130f060192056c1730eda05ec182800d07f604c40708355039a036c05687e5135e26b462a8981119a040c06b880e82071d4406d800d00063aec34e8b2b101e163438387030cde1c8c594877f03ed02b6002800d0006286c5a38b151d62137c59785011d76251c4a489111a76164c2c887310dfa244c71780ad020505ee0028b5082e70c1400683fb02620384401819b01b211ec08083890dca04ca00cc019077d05c609b814282df0c141fd816b817e04ce0028d27026620d20b1c27f07ee0b7a0acc00d0005051e62a853e828b16ec57d414389c6135c32d40c5818a1b0a09bc173079d04c60f380c50731032e343821901950496263807e824300940138320820b094c5a74103892a124424540f1823e3dd2077c687197903b617082f502b1024e4bc824c8007000c04940a98f721a4400740a388da004a050c441047d026e044827f0e2e112438a406185ea0842001c2931646000c58c8f2915f237dc0304097992e1b02047c6b70d7a19c4231408b855a105a043c4eb1f3100660b2801880f3065c050406588422142001c29316463ca457c8003196a2b4c1b787e3135e315440780a31019000e0018b1b0dca2c82022c0450cad000e0328f2905262c8c57c8a03012e1f944d789b5135a31545db8c190c8e000c0458b2520120e8404380791639022e0368b20810f19dc1f740798db22c82001cb210ad6199c1498b231612000c55280971e522be40788b2100ca1f944d78c550c8e26dc65589ad183226d45db8a030286205480484d90dc63a7c16b81bb0ae620740478858800701e456980650526000c573808716460c8c32b80f90af2086c202855b0476022a04bc07915a601941498b2100062b9c0438b230abe158c2b88b09154a0c8c07c86d90436156c045d04b163901e603282931642000c573808716460c1403c855f0ac615c45848aa50cae03e436c840505d2156c58e821308ba19d203ccf2915f201941498b2314061f941a38e73135e17542e9873f12d632dc08e8a31090e09cc24b82f5079a003c035c3150d31000e7948af91642000c569812107ae0a4c591836300d61f944dc886f135a30644d78c550c8e104c4068411101e103c054830880d7) (q (ReplayFast.packedGroup 6 0x41e3dd8106828b1a6c21141438ae20c3209fc1c700dd0226044817a826f00942bb413580520f32098c029078d017e183805e825f009c232412d900e0cfa087c88f016903fe14781d4807f00fc05940a5814a016a070d1990209025e25880b8805b323c05a400d82160c140858eb9159e0dd455080951606003407d8af70466036c05283551eb6466478c834b07a21a8401686ed000611cc57e400d9d72042c1198acf06ea2a8404b845d001a2bdc1bf810e801b036c0528b011afa2edc4ea8eb9021608cc14f835501c200340018401069614041778da881c3036c0528b0102160cac07f409781b60294580829f159e0dd455080951d72042c195810d15ee025c6be8bb7136a27543f080e101ff46645e08e4d05d6053a04bc10b1d72025456783751542043457b80db014a2c04119829f06560d5407f87e1135a025c60c84611c9a432c2fe841681ff042c75c8095159e0dd4550810d15ee2c0414f80db014a27ec124832b01c2466429b80ff1bb5043615a8405215503fe22f85350a6e3b7c17a82f304b63a12070c401021a00fa06dc6e11d71025675c806306de02543708afe812f038458340958d5a018c1b7837515423ae4085805116a62bdc07f802d0de61bb40018b0315fa1f844d789ad136e25ac61088cd12ca3a2457d89fb028a025a031ceb9025e2d4c04a806323321b840968f3f1bc1018e097800d0996042c5688063012a2d4c1aa87e1135a23342a180db181104be567837b153a3ae4028810a80c73ae40858235014a14cc04a8b53025a2b7403183ab2331018e299800d00063ae4567837b153a012c56a8b5306aa1f844d789ad136e308446689650d3a036c2dd8a690412018a096c6f31d7104ae095810b08961db2095ceb90236049e0298acf06f62a7408583550aa2100c07a8c7682371bcc3768cf681f703e415a84050cae42ac39282331d86043c15d82c30fa21f3407d84410e39014e0528eb90216014c00c8ae080a72b6c3798add188a014a087c0f9071a0d3a086c0f91d8500160028f4e821700143bb4103800a137a080c0050a0503ce002847081e3001428f40ef800a3e0a074c0050309035e00282dc81ab00144d1402d800a00b2069c0050d4d034600285ae818b00147db40bb800a0ea205cc005159102de0028b2e816b001450d40b3800a2c12055c005168d027e0028af2810b00145a54081800a1f7203cc00510a101de0028b1480df001456f4065800a2ac202dc0051681013e0028b38805f00140278b2f00b6001c16e855f0b9604142038807005e36140028b2f0006178c6ba881d15e60f44182813501a62b7a017c005165e172c00381050a16203c4df8c1900ca3bd401786a7021901962ee871b0fe23be440e827f02a60bfc1e881de80b700140278b2f0b96001c082805b0bba178c00180650ea210ec3218d4c80cb00140038407165e013c02d81050bc6000c2ee802e80bf03f4625402f8a1632d402f88050d0e03bc19f802f1c6d017e1cf8e47026d016e00285cb000e041437c879d1b462d944348819103a02dc57983d1060a017c03b81d911b2264c3b9806500b609c400285cb1436203c6c189c5137e27240d7893d12ca2ac42598ead026a14a45648adf0d3e0aca032c0b710d2203c4e4896503c218f202fcd811e39013e0028b2f000e04145a88b1509be006e27c85cb101e360c4e289bf035e06a449e8949183231fc29585431ea22d9405b83ca800f1e743bc86e500da019402f86d9009e1bcc0028b51102a0aa40068df70ffe000c37c80ab14362cbc59c8b41162a137c00d8ac90102199c04280d500f204740be88a7124a2254077809f000e24e46108beb119a25845fb806e800f001426f8b2f16a208c481880d108a635b44af8006815700340028b5102ad006e00287ff0d0a006a04dc5bd15a902160d68d8281031cf469d836112c212ac31e4079a06e2db47b5404f996a001404080850db201b403284070dca1e743bb804f135e01e43f2404f800a101c3bb800d0006315404d804f181e2ca204dcc0f15d1013e006800318aa203465b88150df2203c2de85c70b8a29345038ad50e7e28c4178804f02fa264c3f189ad170a26d45db891301620cc411383e31c4e13443ba4089800a014416e4085800a1b6403686e5001a000c59c8eb1196a0204002880f138a2b7c5a0866715e60bc427d88ae810302043bc876d02c60362040c05f0ef21ffc006809b0ef21ffc06c8835010211b41dc40818ffe1de406c882d00be01b403287b301de1ffc06c883507a2003420284830aaa02042af857d002637dc272849f00fe333c0028a55165e2ac40d783b480f315b48738ae880bf1ffc02f807900da2d4c38f8e5280f300143728b39010a01e433386d91681017e3d7805e810b003427d800280f31de403c87af21f101e6002871f00da00347588e5b02d22bca032c00500ca02cc5824065801a0194059810f0f0101be078863c80cb01b40598afa80371c4c247800d00363ac4079401b800a00340018b150a02137c75885908033001401080190fba0c1400683fb0036200c03280c502620384192801880cb006c00c83fb100600340bc82b901c20c94002801900421f72011c147135d006e0028021060a0fec1a68019064a1f7200cc02107f60c14401800d003202140118353074e0ae411e801b077d008e00c802107f6) (ReplayFast.packedGroup 6 0x1bcc54d40118fc226bc62a900918421b34243800f0f721eec3338091207a0044555400f8fc226bc62a900912d61b34725811d04e6125c17a8135001e045a006cad715c21b6456c81b30102018c0b187e3135e26b462a8c19009a008c882857509ea2b840b68f07001a166c40d875100d1008e62a896b129a2b5c14e85130046148434a404d8db22b6456b81b3153a15c401186f30db2058c3f189b5176e26bc4b5857509ea2b644a68ad7009a04fc8dd845d0ea21234403844d1c061c7c74c40638aea2b644a68ae115ae27cc03180f9032201c401c8acf030617043f18d89135e26d44d6873f18aa2edc60c86e305ce191c1f740718b82253414e8c01025236245bc82ef00a60f447b040638aea2a742b8802300c613dc27d8199032203ac234812480c72b8408d80628047008c3f04063953a15c44a684970fc226d45db8ad9135a306437189b719562b5c4d7868d12d615d429989f3012e2ad40a18f6b023a0fbc48e8175223600240bf843b02ee018c038813482ef1f844d7896b1c06372438f85c102ee055c0c880eb024905fe4a687e1136a2edc56c89ad18321b8c4d7896b15ae0a74600869502fe305a0d9c9f315a206b42b18ce712ae26bc4da89ad18aa2edc60c88cd0c8e106c80483ee83631bcc55d41af83fe184c4d7896b18aa32dc24390090c8e431c32f811d026a07f206fc7e5135a233460c841b01bd064e2198afc832305b40ab855680cf05b40c84011823a1f944d78cb71842033400882730a5a019c0c9814305e60bd409a41938ae22daa01cc38900710596336869680bf01dc28080b702f63b8a013c5b500be009a0a8c1571f4d03de553819315a9017e02f8258814703e40a880f708f2028a0a8c2b50afa10145b140a182ae02840b2817902a2004a04bc991012d06b627c8ad080e709f4039855a801f0c5400740a9826e02a418e41a98af20192014c56d15d1009e2378d290b6900960148025004e3aac4f9410f821e27ca016c02d13fd069e069881a833f2bec87387e10e9a067c57441a58ada2bea0cfc089157d05ce0a8817302f1066e56c8cc71555012e1828ead07ee012a07dc0b306da031403280fb0171060e0c180fb1d7106660ab816d0aa9065e0628194831f007c0c741958dc202e2045c4f91036106c136808a8323055c5bd418f838a1e92095c083025501861798060831b3cec567418380160dec322418186de002a09dc3d3027505960b2800282ef03ac0ad86850e2501a60ab806881ef06dc07b41719202206417d881a82d3201c7cf87270026020c0b980028087201c0b280430e4e05a20b7c0750bfd04b63b182a280d3242c034868509b501a6096806881ef03dc2be839c829b049c034814d02f105a6093808300b305940b8800280af17bc2f688170f4a4644704805900ad058e794810a82ab0c3c1b9809682a70b5c40d41398cde133c242412b829e054c0bc412782d201a208cc0cf18e104362e5835d1ad9026e04d804f0dca0152061c2f10032027a050c17702c6004a04dc68b0e1d018e061813480ab02ac3918084803b008402a8ad500c61a0409c810d0ffe00744aa809b0e3e0554220849f1ef2004a00ec09b024e2b74086813900c60074010871f0e66055408c80a115ad026e095809a821b04ac794812700de0434835413982563ca40938add00421d443c38adb159e2ad4169806f1b2241aa095c6e10041049e01080550e6e2b52031c05515aa018c0368adc80c7018c56b81270daa0082093c06f1e522b3c55a8eb90fc626e4437809b0e3e00843ce805515aa05646228155030218444338f6481373ca4354806e80c7026c0108f2901b601ba02acf2900de18ac04a80550272056202acf1b00dd00860378f2900420d5408580631d72301c095402180422b5c02a800715ba026e399911100dd015603780211e522b3c0ac809b00aa0a740b7405595b601bc56c8ad7129a2b744fe8b9d0fc6410c4f489af136a073c4b5898113361bec02a8bdb1a82080c76488b881373ca4029806e8043049c0038f29159e01bc0ac8021159a01b404d81831b4d05be6c4806d0135049e7948add024e063456d412780de3ca40ac81270216070a093c80300de3ca40b78127015b02b43f1418d80de1be472e80531941060e56a856d00dd04e66298ad4821b26bc62a86ca803f1e8c25b87a480173ae4379800a801b06f40b4865a80172b3c1ba8aa11d72042c06d809506aa002c006801f15ee012e3928044803f160c025801f002614cc086844d030600fc7aa8139001d060e29987b90f7a060a086c53309e2123427084671d2a1bb474b876d160d002e06d8aff1d72002c33386ed15f9002e581810b012a2b3c1ba8aa11d72002c22e810d0305002e06d8aff02163ae404a8acf06ea2a8422e810d007e1f844d78c2112d62bdc27c845f13f60bd417983110626002c295800f123612e421b8456830b3a5c583418395ee00fc27c849680af0b5416d405580ae0152084c5e90211019e3dd86aa8087019c02141818b161292001c5ad000505e62d8800282a7054c001414d829a000a0a8c151000505de30c800282e7182400141718c0a000a0b6c603000505a62eb800282cb128400141638c2a000a0adc4a30005020e041800282af142c001414f9012000a075c8050005015602a80ea807b048401e414787ae124a004c0090b6d)))) (q (q (ReplayFast.packedGroup 6 0x44042403f83fe3c2432f8134804b0804809401d83b204b44328fd880232df44e2802b04ba02e2007c009009e001c4e080848013007408a800700120074012800f012a058c0aa801102b213ec2e0803f135e35bc3f080f7014605ea01fc96b18aa401c08990091016111c3998b2c80230dd40aa836f0b9e03c42b48d6f0212028c0f2400f804a010400781590ada173a004c01d007e41d45938ad70ada0d1c57e8009002100fe003801d004a00fc0048094807f001c00e8025007e003a020c5c11b322cb48838f1a807f15b43708a070099009656a8add0b96037200ec00701023ca400e8a0b15ae2cdc57e8181004a2ccc6c387e30ba617042ea89af136a26b464f815901ca31544cd8bb718320d142198a411d3e00d4017c2d7023e1b8c4328033118219cc810822a804b00940e180e4804b2cdc57e8a0b1b0e1f8c2e985c1135e26b464f8c5518320d14219853f1f620b5c57580410bf6055c586401d800e3ca4012802f02b200740c081c2805f33dc0c087e3135e26d44d68c9f12d62edc60c8113005e3e240c2402f98aa40245818b4d167e1a3433386e305c500960038f29004a060400787e3135e31540178f891b3200fc2e08066805f158c589910500cd009679480db000e3d5c56e402380ea38240c7400982c600ac0aa40078012001c0378f29016600bc04d80ef004605640618128804700240598007016e01bc2e5880f138a24f470e8065137e3064689802f0156026c02781050db2016c0028d77185a069c05c805100ed006e08280b70206006c03b400f8fca26bc6108cb718aa4024011896b004a003a011c7bb009100260048007004633fc56a4009800e0024008d07521362c9a004c00700123ca4008856d00ba02b4598405d8ada281c0d281af157e1b840448b290052199c178805d02cd004600387e5135e32dc62a8c210012402400891890092003a008c7e5135e1eec3de8010809b06bc55f40498f7219b433580910151002687f8ad4800f0024003806f1e52031402640098db20024003804f00b6199c024806f00ba0c6c63888e50a2e224202ec5230a3225ba024c0090db2001c027806f0092016c031852500ba2f8c5f340638a4214943498cd8809301bc02d8667009201745f1869880bb07fc026c6f30171012629183150b11002603686d9000e016c037804f00120d540b18049009a13dc27c84fb00ee15d40b687090332064477a846908da019403f801306da3ddc1f680b2809b199c44888e5137e25a4037804d1faa2f54406404d8cce0c5c34c8527101d012602d831306220bd417987bd0cce309c02481350e7e3d4c1b340498f7a0c4c0344009800e1b64082805b00de013c031804d00de0174333844f00de00e405a80090166012427f84fd02fa084424381f912ea274418c86e311d20b8a024c66712262244457897513a225a44df83450dc6392c16b40398baa0462004c8490aea14cc27a8667016a00e427d84ff09fa05b43968f070cc216e403281a10872033408f817d10ea247c1088487113e25d40918009009100e633380b51226224444f88f312ea27444b488e50dc611ac725811f10ea076488d83df013e00e403280cd1ad6048c0ff8048809b01bc027804d00bb1cfc1008326809b013c02d866700de1ef400889d1020a25d437182f505e6018c05a804d016601742298455026a04dc17185d51db50176027806f00b6199c178809f05e602d4046880700ba10e44078ce3052901762dc85c102da054402e404d85e2027c17a82f30f7a00e403280cd009a04d4034c6470baa336a026c04d0a59018e03b84f9020a016c33380b512ae00444a3897513a2106c23581bb00c6035444889c512d240243238e4b0239018e27c8667016a0bc417982f505c203cc2a280c908a60f2c0ff8c251f69013649f8baf0de61a640ff80b8802325ac6108c55090e244c804864705ea04d4035852c801b361c0af89b0800f00340ac85c1000e0a7400e80231b1100360088b3b0db20034505804d161a018c2b88aa900461f8c4d78c9f18aa01a4575843315fa3c1c882816c80d315d407c91050321018e50587e1193e018c885816d02a23c1c0c98aea80c71f844d78c5518421b34505879d15520dd40669101029e01742dc81271b12144c29882850df2030202ec15702da15d427a872d0cb605e4424818a809b2ccc50584f90ac6339c36689af1842315465b804d0ce219cc011814908b2017409b891b08ae14b2026c4f919ce26b446685631832106c4da8bb71666255c505804d00c63a7c3b8808b0d6d018e2b184f9092e0bd4179826d19ce26bc07683cb1ea901362b184f9092e0bd4179826d19ce26b44668c19083626bc4da8bb718421b34599895706ea03346ad861d029244042dc8131084e10a44fa89b3055e1aec2ee909707d2086c0eb812b050a092406540118db200340088063004601345a18667143e1f8c4d7896b18aa121c72590090c8e0474139891305e20bd457a8135009640ac34c404d80461b643f189af136a26b464f896b18aa2edc60c8b850226402432381af009a199c34686e305c60fbc35f86f31572430455b4063801a008c36c8062801f1f9c4d78487001d018e3f189af12d6121c08981af009a199c0078563036101363798ac280471bcc0aa4011801a1b6400886f3012d00463f189af12d6044c0d780110ae2) (q (ReplayFast.packedGroup 6 0x2edc4cd8cb70eb632a401d880f101a048425e82d70c8e2194011c6e32042008a01dc32b0c56006a014c7e30492003c003868b00023ca44d78c55196e3ec40148a0f15fe0894323804b033605f455582f31176081431a4029935e31547d889ad183226d45db8cb704920cac3158ca90036203c4068121097a0b5c32386e3004704bc808401b99523ca44d78c551f6226b460c89b5133627ec3238022801f1f8c01f8f291606285c59f80070d1600044d789b5135a26e464f8c55196e26045db8c1910de0d143239105101e203474f855d07a2013c2e98305155e003c31a803d10320a3c46981bb0272116a000c03f1e5203c400080b500de02cc042805b0eb6006c00ec09f01a6051c0b3851d0c59006e01f80f10002021402d875b016e3ca4059806f00360c0c2e5806501d217742f18150800303c47948095000200a4503819f193e0072014c0f11e520254000802d005200ec124856d0fca043c64f802b0866013457f402d9e5200fc56c859b19522b72015cf29007e102c1a28b02800300b4078805104923ca404a803f01ae1f944d789ad18320c144db8cab0002259462a8c211bfa00ac56a8acf15ba06340498247006a0b5c654402b9e5202ec06b80950fca26dc6558001135a30644da8bb7135e3154195805f101a3ec43ad8ca907561ce41e8834b04361adc35e87bb001a0b1c1fc802b15f501460788f29012a00fc06b87e5135e26b460c89b7195600044b289b5133631546108dfd00a22b545678add1e7e2a747d8808707f20432028c0d71e5202543f289b7195600044d68c19136a2edc4d78c55193e017c4068fb10e72013457d8aa7152a0b8c3dd86e2809b32a41d581890fca26bc62a8fb1135a30642e8804d07f2014a016c02d007703c40d58f29012a00fc3f189af136a327c62a899b101a017c7d8873921fe281c57d8f0120423bbc26282e2805b03c40288f29012a00fc5a987e5135a306402e8f29012a2d4c3f2803b1e520254016405f807e372a02ecad51e7e347456840519e52014202cc8070775015e403815702da0532018c5c109f61f8c1d289af135a308462a8c19170a00c401b89010d7e0762029cfb10ba202640ec82c9023d013e0ab816d0cad003e3a8813d057e02fc33c80830ca6003c13c8126804700dc3ad8819031223f40114033833a05f445e80611db219cc09b8205063900963f189af18aa3ec44d68c19136a266c65b804e802732a43ad8eef03121f8c4d78c551f6226b460c89b5176e266c65b82250c8e009417883dd1dca095c00982230065013e1788ee5002500964fb8025006f3ec41128647023d00960c488fd12b205bc1f0402380460f82009c75b12020092007c00f006e004a026c7e5135a30644da899b0eb632a4027808707ba0092015c0970eb6159c04b87e30eb632a44d789b5135a26dc7778c5513362edc60c8cab0bde17b40158fb10ba2021c000804c809f1f944d68c19013226d45db899b0eb60eac04385670bde013608f8417123e0ab4047402b8bda17bc3ad86330ff6015c0e08417044600aa012c11f075e0092016c03f16a61f944d78c21005a315432389ad183226d44cd8f0116162cb41628fb10046037a024c16303060604029404580a202e2014cae30d4a00a41a3400580b602d4055809b000a19bc40689c7137e261460c814b066e1bfc1738e4d21960aac24a858d038201842c7404187420b8a01fc6e5000d00ee2e5834702122bda01bc0eb00b100ae490808e804f0fec7358a64804b05c43d2401d95f62ba41eb8344802330641eb8b65103632240c3853904bd003e0a7817280130f5c0574007800e0024027806f010a003c068801102c60d540ac85c1009e016c333873310162714689893d086e35dc188831701720354880801d01660db40328101008a014200ec55f07e2028c152847501ae101423480bc802302140ac85c100b6199c399806f1986202c22989c5138e272c689893d1ac6266c21b8d7703f2099405c801d002202cc165907105ea06d41b380f3034605040b0401d813e0bc4094401187d60564880855f070e0064603849d00be035c06c8c6c801f00240278007010a1ccc03780b50d5a003c05b85cb101627144df8d13127a2524471801106aa058c00e815909f6374c03286e1017200dc0ff8f09004e1a5c081817b00ee3d1c216401d803a0046004804f000e021403780410012003c0278007010a01bc008809f05e200e439980b70b96202c4e280250056065200dc17b003500ae4748d1303fe059401f400f801e058c015807b003b0074015c009032e01ba00ec00902c6013c003808501022df44e28d13003a00ac0b1835500de02e4325814f05da0c140558ba50476020a00ec009009e001c0b1802b020a058c1aa808500de02d405c803b06e2335c2f9806501f201da007c009009e01bc00380850e66003c0ac85c1101626fc27d801d07e6010605985850329007607780c31121003e0048105009e001c042873300de02d40078907132e274402480b316fa0c9c4e281f90402344c49e804107f2157400e4041856601042ea80cf007214bc17a8453043d0106053811f028a11540204049801e27444cb88f3001204140278007010a1ccc03780b516fa2714689893d004a004404f82f107be240401c801d023e05142e9845509fe0106063852e80230024027806f000e) (ReplayFast.packedGroup 5 0x1e92002c00900de3ca4059800306da0194082800101f6001402740038012041401f805b01a20004001800900ee041401f808500b61d6c79480b300de02d400589c5137e23a46b18c1913660fe416c85fb0382018406a831b0ce6031c108400b80123ca4059805b007e0214082803500ee1d6c7ff806f016a191c112803702fa002c4e988e91ac626cc03080d50ce60c7a005c3f905b217ec0ec4003860a3ca40598003138a26fc4e5893d11d2358c60c886f0aba00fc79480850eb6206405983f90a660cac03780b5006a002c2e084fb1fd207640e0800d023e3c3c06787bb00c2146c297400d8382248439c8bc701ce023a005c5330c56013c12b80650dc61eec6644003807e2034407910500aa16e40a7816d02ae006c0ad8002801300fc794800b0216001c345800915c22d0c5a68a1f160e2bd476682f1135e26d44d689b900fa361c715800d18aa266c5db8b8510de3ec440680b10e72003c0be811f07c622ec0ec82050446107481040099e52002c08580010c5600fc016802300122bfc4fd8ae31e32004c3f182f1002a052401c80248013008c0058f29021600b4003868b0052283c576834105e210cc0b38a9511d223d464f80c70012300c3f28011120900a6794810b0eb63b3401a8ca91dde361c4d789b507ae0f642e985d518aa32dc4cd8bb713ee05f408f82c7101a22ec17d86b5204203fc80840139e52042c57f8ae30062004a011c00b1e52042c016803f167e285c5818af10056051c0b38c9f0a321f92005c001007e3ca400580e115c22d0c5a68a1f160e001c7c48ecd135e26d44dc8d8718aa32dc5db886f0b723ec4406871f227e1ce41828679001e17042ea804302fa05a40ad801b162e26cc01980611f4a0c7a00dc8070cf205b402b80a1025601641068e9c801f27c4023815d023d002e000803f1e52003c02480a50302002c56889f315ba3cfc0d6856319ce00d44ab89af135a315460c822502a5003e1958029001e1f8c014802f000218ac79489af135a327c62a8fb10036283c57f8b0f044a010200dc9af18aa3ec44d68c19136a2edc4cd8cb7193e1d6c65488190036203c4068e9f024212f4323803705c60bec011402f800218ac01f8f29167e285c58190bd162602744ab904902920d1c73989af135a26e464f85d5196e306443782e30cee3a7c2a4828f037618d46dc4029807e3ca44f98ad9159e2b7479f87e3006a32a41ec89af136a26b462a899b176e30641128647005d003e0008f29001e00a43f189af136a26b44dc8c9f18aa266c60c886f1f6200ec5078aff15860d142ae8225006e0b4c16b812d10ca1e9201dc9af18aa3ec44d68c19136a))) (q (q (ReplayFast.packedGroup 3 0x2e440ba80f5001a0d340718c71071a19cc09b80b905a6007a006c9b30f760bcc17a81110d6a1184079400b8ffe3ca401f816a8013006400040058002006400080050c1a3ca400180210166056488289c51ac623a402d83050eda1d442a889bd01fa086c35b86bd0f76117466481a900e5001601f8f290006000401080b302b244144e3899b138a24f402d808500f202dc2d08dd300aa02ac03280170089000e7948001004206040564001807e3ca400480b500de02cc042805b020a1d6c00e8009000a01dc0018105007e021402d875b1e5202cc000862b0016271c4df899b18320fe416c881b0bf610240dd801f1fa6) (ReplayFast.packedGroup 2 0x42745c8800b8eba04ea004c7390e7604da002c00100423ca400180b3000a00240058355018a0db405c80650ffe3ca401f83fb060a009c1a6813301ea1542005c0090006001403b805b007e021479480b3000200840ac8007220a17044e289c7139624f46b1899b10de357403283fb060a002c3a885511366)) (q (ReplayFast.packedGroup 1 0x2cc042805b013e0bc4003868b220a170407189c5138e272c6f48dab0ce219cc47a899b10de031c0ed821f11720024339800d040a041c0058bc6801b) (ReplayFast.packedGroup 0 0xcb500021b4c0034001807e3ca40008159004200140858003016a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398580 : (runProg 6 (evenMask 217) (s2398580,get4 s2398580 0) p2398580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z869 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h42 h58 h59 h61 h62 h64 h93 h94 h100 h102 h106 h116 h123 h126
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u30 := (R u94 Z1481 94)
  have u36 := (R u100 Z1799 100)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398580 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z3143 121),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z863,Z3920,Z863,Z863⟩,Z1578,Z2406⟩,⟨⟨(R u71 Z309 71),Z3378,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u93 Z1048 93),Z4000,(R u93 Z1048 93),(R u93 Z1048 93)⟩,(R u100 Z1832 100),(R u121 Z2528 121)⟩,⟨⟨Z522,Z3611,Z522,Z522⟩,⟨(R u121 Z1251 121),Z4097,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u57 Z2076 57),(R Z2722 u61 61)⟩,⟨⟨(R u7 Z700 7),Z3803,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1403,(R u100 Z2266 100),Z2839⟩⟩,⟨⟨⟨Z35,(R (R Z3236 u59 59) u64 64),Z35,Z35⟩,⟨Z905,Z3938,Z905,Z905⟩,(R u94 Z1626 94),Z2427⟩,⟨⟨(R u1 Z370 1),Z3434,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1113 7),Z4019,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1892,(R u116 Z2571 116)⟩,⟨⟨Z552,Z3645,Z552,Z552⟩,⟨(R (R Z1295 u30 30) u58 58),Z4136,(R (R Z1295 u30 30) u58 58),(R (R Z1295 u30 30) u58 58)⟩,(R u42 Z2128 42),Z2754⟩,⟨⟨Z739,Z3835,Z739,Z739⟩,Z1420,Z2309,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3300,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z947,Z3960,Z947,Z947⟩,(R u65 Z1679 65),(R Z2459 u64 64)⟩,⟨⟨Z424,Z3500,Z424,Z424⟩,⟨(R u71 Z1155 71),Z4041,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1962 7),(R u116 Z2621 116)⟩,⟨⟨Z584,Z3713,Z584,Z584⟩,⟨Z1354,Z4155,Z1354,Z1354⟩,(R Z2191 u59 59),Z2776⟩,⟨⟨Z784,Z3874,Z784,Z784⟩,(R u94 (R u93 Z1508 93) 94),(R u62 (R u42 Z2335 42) 62),(R u121 Z2931 121)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3325,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z977 u52 52),Z3978,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1763,Z2486⟩,⟨⟨Z480,Z3559,Z480,Z480⟩,⟨Z1198,Z4062,Z1198,Z1198⟩,(R u71 Z2003 71),(R u116 (R u100 Z2683 100) 116)⟩,⟨⟨(R Z656 u30 30),Z3759,(R Z656 u30 30),(R Z656 u30 30)⟩,Z1381,(R u42 Z2224 42),Z2814⟩,⟨⟨(R u65 Z821 65),Z3898,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1555 u29 29),Z2384,(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 (R u93 Z3150 93) 121),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,Z3924,Z873,Z873⟩,Z1592,Z2412⟩,⟨⟨(R u71 Z313 71),Z3385,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1063 6),Z4004,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u116 (R u100 Z1841 100) 116),Z2537⟩,⟨⟨Z528,Z3616,Z528,Z528⟩,⟨(R u121 Z1258 121),Z4123,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u57 Z2083 57),Z2729⟩,⟨⟨(R u7 Z706 7),Z3811,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1407,(R Z2272 u106 106),Z2844⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3251,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z916,Z3942,Z916,Z916⟩,(R u1 Z1644 1),Z2434⟩,⟨⟨(R u1 Z382 1),Z3443,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1122 7),Z4025,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1902 u69 69) u102 102),(R u116 Z2583 116)⟩,⟨⟨Z558,Z3665,Z558,Z558⟩,⟨Z1319,Z4141,Z1319,Z1319⟩,(R (R u42 Z2138 42) u58 58),(R u62 Z2758 62)⟩,⟨⟨Z749,Z3841,Z749,Z749⟩,Z1427,Z2317,(R u116 Z2890 116)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3310,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z951,Z3964,Z951,Z951⟩,(R u65 Z1685 65),Z2463⟩,⟨⟨Z433,Z3509,Z433,Z433⟩,⟨Z1168,Z4045,Z1168,Z1168⟩,(R u7 Z1971 7),(R u116 Z2630 116)⟩,⟨⟨(R (R Z604 u5 5) u29 29),Z3719,(R (R Z604 u5 5) u29 29),(R (R Z604 u5 5) u29 29)⟩,⟨Z1365,Z4161,Z1365,Z1365⟩,(R Z2196 u59 59),(R (R Z2800 u102 102) u126 126)⟩,⟨⟨Z790,Z3878,Z790,Z790⟩,(R u94 (R u93 Z1513 93) 94),(R u42 Z2340 42),(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u102 102),Z3333,(R (R u70 (R Z280 u69 69) 70) u102 102),(R (R u70 (R Z280 u69 69) 70) u102 102)⟩,⟨Z998,Z3982,Z998,Z998⟩,(R u100 Z1774 100),(R u57 Z2493 57)⟩,⟨⟨Z493,Z3566,Z493,Z493⟩,⟨Z1212,Z4069,Z1212,Z1212⟩,Z2019,(R u116 (R u100 Z2687 100) 116)⟩,⟨⟨(R u70 Z670 70),Z3775,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1385,Z2230,Z2819⟩,⟨⟨(R u65 Z832 65),Z3902,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u93 Z1562 93),Z2388,(R (R (R Z3078 u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z886,Z3928,Z886,Z886⟩,(R (R Z1609 u30 30) u64 64),Z2416⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3410,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1089 70),Z4008,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1860,Z2551⟩,⟨⟨Z534,Z3620,Z534,Z534⟩,⟨Z1271,Z4127,Z1271,Z1271⟩,(R u121 Z2107 121),Z2745⟩,⟨⟨(R u71 Z721 71),Z3823,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1411,(R Z2297 u61 61),Z2849⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3260 u123 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z926,Z3946,Z926,Z926⟩,(R u1 Z1655 1),Z2439⟩,⟨⟨(R u65 Z396 65),Z3469,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1130 7),Z4029,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1915 6),Z2607⟩,⟨⟨Z570,Z3689,Z570,Z570⟩,⟨Z1336,Z4146,Z1336,Z1336⟩,(R (R u42 Z2143 42) u58 58),(R u62 Z2762 62)⟩,⟨⟨Z760,Z3860,Z760,Z760⟩,(R u94 (R u93 Z1458 93) 94),Z2325,(R u116 Z2897 116)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3316 u126 126),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z956,Z3968,Z956,Z956⟩,Z1699,Z2469⟩,⟨⟨Z442,Z3515,Z442,Z442⟩,⟨Z1178,Z4053,Z1178,Z1178⟩,(R u7 Z1977 7),(R u116 Z2675 116)⟩,⟨⟨(R u93 Z622 93),Z3733,(R u93 Z622 93),(R u93 Z622 93)⟩,(R Z1373 u123 123),Z2211,Z2806⟩,⟨⟨(R u1 Z798 1),Z3882,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1534,(R u62 Z2345 62),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3341,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z1028 u5 5) u29 29),Z3986,(R (R Z1028 u5 5) u29 29),(R (R Z1028 u5 5) u29 29)⟩,Z1783,(R u57 Z2502 57)⟩,⟨⟨Z503,Z3572,Z503,Z503⟩,⟨(R u57 Z1220 57),Z4073,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u100 Z2042 100),(R u116 Z2691 116)⟩,⟨⟨(R u70 Z677 70),Z3783,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1389,(R u42 Z2239 42),Z2824⟩,⟨⟨Z845,Z3906,Z845,Z845⟩,Z1567,Z2393,(R u116 Z3092 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,Z3932,Z897,Z897⟩,(R (R Z1613 u30 30) u64 64),Z2421⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3425,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u94 (R u70 Z1100 70) 94),Z4014,(R u94 (R u70 Z1100 70) 94),(R u94 (R u70 Z1100 70) 94)⟩,(R Z1875 u5 5),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z540,Z3635,Z540,Z540⟩,⟨(R (R Z1291 u30 30) u58 58),Z4132,(R (R Z1291 u30 30) u58 58),(R (R Z1291 u30 30) u58 58)⟩,(R u42 Z2121 42),Z2750⟩,⟨⟨(R u71 Z729 71),Z3828,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1416,Z2304,Z2855⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3296,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z937,Z3950,Z937,Z937⟩,(R u65 Z1670 65),Z2446⟩,⟨⟨(R u65 Z409 65),Z3488,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1148 71),Z4035,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1923 6),(R Z2617 u52 52)⟩,⟨⟨Z577,Z3707,Z577,Z577⟩,⟨(R Z1346 u59 59),Z4150,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2177,(R u62 Z2767 62)⟩,⟨⟨Z772,Z3864,Z772,Z772⟩,(R u93 Z1465 93),Z2329,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3320,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z973 u52 52),Z3972,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u100 Z1722 100),Z2482⟩,⟨⟨(R Z472 u106 106),Z3524,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1187,Z4057,Z1187,Z1187⟩,(R u71 Z1997 71),(R u116 (R u100 Z2679 100) 116)⟩,⟨⟨(R u6 Z638 6),Z3752,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1377,(R Z2220 u123 123),Z2810⟩,⟨⟨(R u1 Z806 1),Z3886,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1543,(R (R (R Z2380 u102 102) u106 106) u126 126),(R u121 Z2976 121)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3372,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u93 Z1039 93),Z3996,(R u93 Z1039 93),(R u93 Z1039 93)⟩,Z1798,(R u121 Z2519 121)⟩,⟨⟨Z510,Z3578,Z510,Z510⟩,⟨(R u57 Z1232 57),Z4093,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u57 (R u42 Z2067 42) 57),Z2700⟩,⟨⟨(R u7 Z691 7),Z3789,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1393,Z2256,Z2834⟩,⟨⟨Z854,Z3910,Z854,Z854⟩,(R u93 Z1572 93),Z2398,(R u116 Z3096 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 (R u93 Z3144 93) 121),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z866,Z3921,Z866,Z866⟩,Z1579,Z2409⟩,⟨⟨(R u71 Z310 71),Z3380,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1053 u69 69),Z4001,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u116 (R u100 Z1833 100) 116),(R u121 Z2529 121)⟩,⟨⟨Z525,Z3613,Z525,Z525⟩,⟨(R u121 Z1252 121),Z4098,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u57 Z2078 57),(R Z2724 u61 61)⟩,⟨⟨(R u7 Z701 7),Z3805,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1404,(R u100 Z2267 100),Z2840⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3245,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z907,Z3939,Z907,Z907⟩,(R u94 Z1629 94),Z2430⟩,⟨⟨(R u1 Z373 1),Z3436,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1116 7),Z4022,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1895,(R u116 Z2578 116)⟩,⟨⟨Z553,Z3651,Z553,Z553⟩,⟨(R u94 Z1301 94),Z4137,(R u94 Z1301 94),(R u94 Z1301 94)⟩,(R u42 Z2130 42),(R u62 Z2755 62)⟩,⟨⟨Z742,Z3837,Z742,Z742⟩,Z1421,Z2311,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3307,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z948,Z3961,Z948,Z948⟩,(R u65 Z1681 65),(R Z2460 u64 64)⟩,⟨⟨(R u42 Z425 42),Z3501,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u71 Z1156 71),Z4042,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1965 7),(R u116 Z2623 116)⟩,⟨⟨Z587,Z3715,Z587,Z587⟩,⟨Z1356,Z4157,Z1356,Z1356⟩,(R Z2193 u59 59),Z2780⟩,⟨⟨Z786,Z3875,Z786,Z786⟩,(R u94 (R u93 Z1509 93) 94),(R u42 Z2336 42),(R u121 Z2932 121)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3327,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u116 Z981 116),Z3979,(R u116 Z981 116),(R u116 Z981 116)⟩,(R Z1768 u36 36),Z2487⟩,⟨⟨Z481,Z3560,Z481,Z481⟩,⟨Z1204,Z4064,Z1204,Z1204⟩,(R u71 Z2004 71),(R u116 Z2684 116)⟩,⟨⟨(R u70 Z661 70),Z3760,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1382,(R u42 Z2226 42),Z2815⟩,⟨⟨(R u65 Z824 65),Z3899,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1558 u29 29),Z2385,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z3925,Z875,Z875⟩,Z1593,Z2413⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3386,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1069 6),Z4005,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u116 (R u100 Z1842 100) 116),Z2541⟩,⟨⟨Z529,Z3617,Z529,Z529⟩,⟨(R u121 (R u93 Z1260 93) 121),Z4124,(R u121 (R u93 Z1260 93) 121),(R u121 (R u93 Z1260 93) 121)⟩,(R u121 Z2102 121),Z2736⟩,⟨⟨(R u71 Z714 71),Z3816,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1408,Z2276,Z2845⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3257,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z919,Z3943,Z919,Z919⟩,(R u1 Z1647 1),Z2435⟩,⟨⟨(R u1 Z383 1),Z3445,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1124 7),Z4026,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1909 6),Z2592⟩,⟨⟨Z559,Z3666,Z559,Z559⟩,⟨Z1322,Z4142,Z1322,Z1322⟩,(R (R u42 Z2140 42) u58 58),Z2759⟩,⟨⟨Z751,Z3854,Z751,Z751⟩,(R u94 (R u93 Z1455 93) 94),Z2320,(R u116 Z2891 116)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z3312 u126 126),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z952,Z3965,Z952,Z952⟩,Z1687,Z2464⟩,⟨⟨(R u42 Z434 42),Z3510,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨Z1172,Z4047,Z1172,Z1172⟩,(R u7 Z1973 7),Z2639⟩,⟨⟨Z610,Z3721,Z610,Z610⟩,⟨(R Z1370 u123 123),Z4162,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z2200,(R (R Z2803 u102 102) u126 126)⟩,⟨⟨Z791,Z3879,Z791,Z791⟩,(R u94 Z1518 94),(R u62 (R u42 Z2341 42) 62),(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3335,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z3983,Z1004,Z1004⟩,(R u100 Z1775 100),(R u57 Z2496 57)⟩,⟨⟨Z495,Z3568,Z495,Z495⟩,⟨Z1213,Z4070,Z1213,Z1213⟩,Z2025,(R u116 Z2688 116)⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z3776,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,Z1386,Z2233,Z2820⟩,⟨⟨(R u65 Z834 65),Z3903,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u93 Z1564 93),Z2389,(R u116 Z3089 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z892,Z3929,Z892,Z892⟩,(R (R Z1610 u30 30) u64 64),Z2418⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3412,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u94 (R u70 Z1091 70) 94),Z4009,(R u94 (R u70 Z1091 70) 94),(R u94 (R u70 Z1091 70) 94)⟩,Z1866,Z2560⟩,⟨⟨Z537,Z3629,Z537,Z537⟩,⟨Z1272,Z4128,Z1272,Z1272⟩,(R u121 Z2109 121),Z2747⟩,⟨⟨(R u71 Z723 71),Z3824,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1412,(R Z2299 u61 61),Z2850⟩⟩,⟨⟨⟨Z88,(R Z3262 u123 123),Z88,Z88⟩,⟨Z929,Z3947,Z929,Z929⟩,(R u1 Z1656 1),Z2440⟩,⟨⟨(R u65 Z403 65),Z3470,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1142 71),Z4031,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1918 6),Z2613⟩,⟨⟨Z574,Z3690,Z574,Z574⟩,⟨Z1339,Z4147,Z1339,Z1339⟩,Z2170,(R u62 Z2764 62)⟩,⟨⟨Z761,Z3861,Z761,Z761⟩,(R u94 (R u93 Z1459 93) 94),Z2326,(R u116 Z2902 116)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3317,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z957,Z3969,Z957,Z957⟩,(R u42 Z1701 42),Z2470⟩,⟨⟨Z450,Z3517,Z450,Z450⟩,⟨Z1181,Z4054,Z1181,Z1181⟩,(R u7 Z1978 7),(R u116 (R u100 Z2676 100) 116)⟩,⟨⟨(R u93 Z625 93),Z3735,(R u93 Z625 93),(R u93 Z625 93)⟩,(R Z1374 u123 123),Z2214,Z2807⟩,⟨⟨(R u1 Z800 1),Z3883,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1539,(R u62 (R u42 Z2346 42) 62),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3351,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u93 Z1032 93),Z3989,(R u93 Z1032 93),(R u93 Z1032 93)⟩,Z1784,(R u57 Z2503 57)⟩,⟨⟨Z504,Z3574,Z504,Z504⟩,⟨(R u57 Z1225 57),Z4074,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z2045,(R u116 (R u100 Z2692 100) 116)⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z3784,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,Z1390,Z2242,Z2829⟩,⟨⟨Z847,Z3907,Z847,Z847⟩,Z1569,Z2394,(R u116 Z3093 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z3933,Z898,Z898⟩,(R u94 Z1614 94),Z2422⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3427,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1102 70),Z4015,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1876 u5 5),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z548,Z3641,Z548,Z548⟩,⟨(R (R Z1292 u30 30) u58 58),Z4133,(R (R Z1292 u30 30) u58 58),(R (R Z1292 u30 30) u58 58)⟩,(R u42 Z2122 42),Z2751⟩,⟨⟨(R u71 Z730 71),Z3829,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1417,Z2305,Z2857⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3297,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z939,Z3953,Z939,Z939⟩,(R u65 Z1673 65),Z2450⟩,⟨⟨(R u65 Z412 65),Z3491,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1150 71),Z4038,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1924 6),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z578,Z3708,Z578,Z578⟩,⟨(R Z1347 u59 59),Z4152,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2181,(R u62 Z2768 62)⟩,⟨⟨Z775,Z3866,Z775,Z775⟩,(R u93 Z1466 93),(R u42 Z2330 42),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3321,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z974 u52 52),Z3973,(R Z974 u52 52),(R Z974 u52 52)⟩,(R (R Z1744 u102 102) u106 106),Z2483⟩,⟨⟨Z474,Z3546,Z474,Z474⟩,⟨Z1189,Z4058,Z1189,Z1189⟩,(R u71 Z1999 71),(R u116 Z2680 116)⟩,⟨⟨(R u6 Z644 6),Z3756,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1378,(R Z2221 u123 123),Z2811⟩,⟨⟨(R u1 Z808 1),Z3895,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1544,(R (R (R Z2381 u102 102) u106 106) u126 126),(R u121 Z2981 121)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3373,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u93 Z1041 93),Z3997,(R u93 Z1041 93),(R u93 Z1041 93)⟩,(R u116 (R u100 Z1828 100) 116),(R u121 Z2522 121)⟩,⟨⟨Z516,Z3579,Z516,Z516⟩,⟨(R Z1237 u29 29),Z4094,(R Z1237 u29 29),(R Z1237 u29 29)⟩,(R u57 (R u42 Z2070 42) 57),Z2703⟩,⟨⟨(R u7 Z694 7),Z3791,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1394,(R u100 Z2257 100),Z2835⟩,⟨⟨Z856,Z3913,Z856,Z856⟩,(R u93 Z1573 93),Z2399,(R u116 Z3098 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z3148 121),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z868,Z3922,Z868,Z868⟩,Z1585,Z2410⟩,⟨⟨(R u71 Z311 71),Z3382,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1057,Z4002,Z1057,Z1057⟩,(R u116 (R u100 Z1837 100) 116),(R u121 Z2531 121)⟩,⟨⟨Z526,Z3614,Z526,Z526⟩,⟨(R u121 (R u93 Z1255 93) 121),Z4099,(R u121 (R u93 Z1255 93) 121),(R u121 (R u93 Z1255 93) 121)⟩,(R u57 Z2080 57),(R Z2725 u61 61)⟩,⟨⟨(R u7 Z703 7),Z3806,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1405,Z2268,Z2841⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3246,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z911,Z3940,Z911,Z911⟩,Z1638,Z2432⟩,⟨⟨(R u1 Z376 1),Z3437,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1118 7),Z4023,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1900 u69 69) u102 102),(R u116 Z2581 116)⟩,⟨⟨Z555,Z3661,Z555,Z555⟩,⟨(R u94 Z1308 94),Z4139,(R u94 Z1308 94),(R u94 Z1308 94)⟩,(R u42 Z2132 42),Z2756⟩,⟨⟨Z745,Z3839,Z745,Z745⟩,Z1422,Z2313,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨Z141,Z3308,Z141,Z141⟩,⟨Z949,Z3962,Z949,Z949⟩,(R u65 Z1682 65),(R Z2461 u64 64)⟩,⟨⟨(R u42 Z428 42),Z3505,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨Z1158,Z4043,Z1158,Z1158⟩,(R u7 Z1967 7),(R u116 Z2624 116)⟩,⟨⟨Z593,Z3716,Z593,Z593⟩,⟨Z1360,Z4158,Z1360,Z1360⟩,(R Z2194 u59 59),Z2783⟩,⟨⟨Z787,Z3876,Z787,Z787⟩,(R u94 (R u93 Z1510 93) 94),(R u62 Z2337 62),(R u121 Z2933 121)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3328,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u116 Z984 116),Z3980,(R u116 Z984 116),(R u116 Z984 116)⟩,(R Z1769 u36 36),Z2488⟩,⟨⟨Z484,Z3563,Z484,Z484⟩,⟨Z1207,Z4067,Z1207,Z1207⟩,Z2005,(R u116 (R u100 Z2685 100) 116)⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z3762,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,Z1383,(R u42 Z2227 42),Z2817⟩,⟨⟨(R u65 Z828 65),Z3900,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1560 u29 29),Z2386,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z878,Z3926,Z878,Z878⟩,Z1595,Z2414⟩,⟨⟨Z315,Z3388,Z315,Z315⟩,⟨(R u6 Z1073 6),Z4006,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1847 100),Z2547⟩,⟨⟨Z532,Z3618,Z532,Z532⟩,⟨(R u121 (R u93 Z1261 93) 121),Z4125,(R u121 (R u93 Z1261 93) 121),(R u121 (R u93 Z1261 93) 121)⟩,(R u121 Z2104 121),Z2738⟩,⟨⟨(R u71 Z717 71),Z3817,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1409,Z2278,Z2846⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3258 u123 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z921,Z3944,Z921,Z921⟩,(R u1 Z1650 1),Z2436⟩,⟨⟨(R u1 Z385 1),Z3446,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1127 7),Z4027,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1912 6),Z2594⟩,⟨⟨Z561,Z3668,Z561,Z561⟩,⟨Z1327,Z4143,Z1327,Z1327⟩,(R (R u42 Z2141 42) u58 58),Z2760⟩,⟨⟨Z755,Z3858,Z755,Z755⟩,(R u94 (R u93 Z1456 93) 94),Z2323,(R u116 Z2892 116)⟩⟩,⟨⟨⟨Z188,(R Z3313 u126 126),Z188,Z188⟩,⟨Z953,Z3966,Z953,Z953⟩,Z1693,Z2467⟩,⟨⟨(R u42 Z437 42),Z3512,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨Z1174,Z4048,Z1174,Z1174⟩,(R u7 Z1974 7),(R Z2646 u123 123)⟩,⟨⟨(R u93 Z616 93),Z3722,(R u93 Z616 93),(R u93 Z616 93)⟩,⟨(R Z1371 u123 123),Z4164,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z2203,(R (R Z2804 u102 102) u126 126)⟩,⟨⟨Z792,Z3880,Z792,Z792⟩,(R u94 Z1519 94),(R u42 Z2342 42),(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3337,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1008,Z3984,Z1008,Z1008⟩,(R u100 Z1777 100),(R u57 Z2497 57)⟩,⟨⟨Z496,Z3569,Z496,Z496⟩,⟨Z1215,Z4071,Z1215,Z1215⟩,(R Z2033 u36 36),(R u116 (R u100 Z2689 100) 116)⟩,⟨⟨(R u70 Z674 70),Z3778,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1387,(R u42 Z2235 42),Z2821⟩,⟨⟨(R u65 Z837 65),Z3904,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1565,Z2390,Z3090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3211,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,Z3930,Z894,Z894⟩,(R (R Z1611 u30 30) u64 64),Z2419⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3415,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1093 70),Z4010,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1869,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z538,Z3632,Z538,Z538⟩,⟨Z1277,Z4129,Z1277,Z1277⟩,(R Z2112 u106 106),Z2748⟩,⟨⟨(R u71 Z726 71),Z3826,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1413,(R Z2301 u61 61),Z2853⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3263 u123 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z933,Z3948,Z933,Z933⟩,(R u1 Z1659 1),Z2442⟩,⟨⟨(R u65 Z405 65),Z3472,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1144 71),Z4032,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1920 6),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z575,Z3691,Z575,Z575⟩,⟨(R Z1344 u59 59),Z4148,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2172,Z2765⟩,⟨⟨Z763,Z3862,Z763,Z763⟩,(R u94 (R u93 Z1460 93) 94),Z2327,(R u116 Z2903 116)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3318,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z963,Z3970,Z963,Z963⟩,(R u42 Z1710 42),Z2471⟩,⟨⟨Z459,Z3519,Z459,Z459⟩,⟨Z1184,Z4055,Z1184,Z1184⟩,(R u71 Z1988 71),(R u116 Z2677 116)⟩,⟨⟨(R Z628 u69 69),Z3739,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1375,(R Z2217 u123 123),Z2808⟩,⟨⟨(R u1 Z802 1),Z3884,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1540,(R u62 (R u42 Z2348 42) 62),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3352,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u93 Z1035 93),Z3990,(R u93 Z1035 93),(R u93 Z1035 93)⟩,Z1786,(R u57 Z2505 57)⟩,⟨⟨Z506,Z3575,Z506,Z506⟩,⟨(R u57 Z1226 57),Z4076,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u100 Z2054 100),(R u116 (R u100 Z2693 100) 116)⟩,⟨⟨Z686,Z3786,Z686,Z686⟩,Z1391,(R u100 Z2254 100),Z2830⟩,⟨⟨Z849,Z3908,Z849,Z849⟩,Z1570,Z2395,Z3094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z900,Z3934,Z900,Z900⟩,(R u94 Z1617 94),Z2424⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3432,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u94 (R u70 Z1103 70) 94),Z4016,(R u94 (R u70 Z1103 70) 94),(R u94 (R u70 Z1103 70) 94)⟩,Z1889,(R u116 Z2568 116)⟩,⟨⟨Z550,Z3642,Z550,Z550⟩,⟨(R Z1293 u58 58),Z4134,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u42 Z2124 42),Z2752⟩,⟨⟨(R u71 Z732 71),Z3830,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1418,Z2306,Z2859⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3298,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z942,Z3954,Z942,Z942⟩,(R u65 Z1675 65),(R Z2456 u64 64)⟩,⟨⟨Z417,Z3495,Z417,Z417⟩,⟨(R u71 Z1152 71),Z4039,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1925 6),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z579,Z3710,Z579,Z579⟩,⟨(R Z1348 u59 59),Z4153,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2185,(R u62 Z2770 62)⟩,⟨⟨Z778,Z3868,Z778,Z778⟩,(R u93 Z1468 93),(R u62 Z2332 62),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3322,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z975 u52 52),Z3974,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1746,Z2484⟩,⟨⟨Z477,Z3550,Z477,Z477⟩,⟨Z1193,Z4059,Z1193,Z1193⟩,(R u71 Z2000 71),(R u116 (R u100 Z2681 100) 116)⟩,⟨⟨(R u6 Z648 6),Z3757,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1379,(R Z2222 u123 123),Z2812⟩,⟨⟨(R u1 Z809 1),Z3896,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1552,Z2382,(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3375,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1043,Z3998,Z1043,Z1043⟩,(R u100 Z1830 100),(R u121 Z2523 121)⟩,⟨⟨Z519,Z3608,Z519,Z519⟩,⟨(R u121 Z1246 121),Z4095,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u57 (R u42 Z2072 42) 57),Z2706⟩,⟨⟨(R u7 Z695 7),Z3792,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1395,(R u100 Z2258 100),Z2836⟩,⟨⟨Z858,Z3914,Z858,Z858⟩,(R u93 Z1575 93),Z2401,(R Z3101 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u121 (R u93 Z3149 93) 121),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z869,Z3923,Z869,Z869⟩,Z1587,Z2411⟩,⟨⟨(R u71 Z312 71),Z3384,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1060 6),Z4003,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u116 (R u100 Z1839 100) 116),(R u121 Z2532 121)⟩,⟨⟨Z527,Z3615,Z527,Z527⟩,⟨(R u121 Z1257 121),Z4101,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u57 Z2081 57),(R Z2726 u61 61)⟩,⟨⟨(R u7 Z704 7),Z3810,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1406,(R u100 Z2269 100),Z2843⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3247,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z913,Z3941,Z913,Z913⟩,Z1640,Z2433⟩,⟨⟨(R u1 Z379 1),Z3441,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1120 7),Z4024,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1901 u69 69) u102 102),(R u116 Z2582 116)⟩,⟨⟨Z557,Z3663,Z557,Z557⟩,⟨Z1310,Z4140,Z1310,Z1310⟩,(R u42 Z2135 42),Z2757⟩,⟨⟨Z746,Z3840,Z746,Z746⟩,Z1423,Z2315,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3309,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z950,Z3963,Z950,Z950⟩,(R u65 Z1684 65),Z2462⟩,⟨⟨(R u42 Z431 42),Z3508,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨Z1163,Z4044,Z1163,Z1163⟩,(R u7 Z1968 7),(R u116 Z2627 116)⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3718,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,⟨Z1362,Z4159,Z1362,Z1362⟩,(R Z2195 u59 59),Z2786⟩,⟨⟨Z789,Z3877,Z789,Z789⟩,(R u94 (R u93 Z1512 93) 94),(R u62 Z2339 62),(R u121 Z2934 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3331,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u116 Z986 116),Z3981,(R u116 Z986 116),(R u116 Z986 116)⟩,(R u100 Z1773 100),(R u57 Z2490 57)⟩,⟨⟨Z490,Z3564,Z490,Z490⟩,⟨Z1210,Z4068,Z1210,Z1210⟩,Z2011,(R u116 Z2686 116)⟩,⟨⟨(R u70 Z668 70),Z3763,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1384,Z2229,Z2818⟩,⟨⟨(R u65 Z830 65),Z3901,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u93 Z1561 93),Z2387,(R (R (R Z3076 u52 52) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z880,Z3927,Z880,Z880⟩,(R Z1608 u30 30),Z2415⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3390,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1076 6),Z4007,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1852,Z2548⟩,⟨⟨Z533,Z3619,Z533,Z533⟩,⟨Z1269,Z4126,Z1269,Z1269⟩,(R u121 Z2106 121),Z2742⟩,⟨⟨(R u71 Z720 71),Z3820,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1410,Z2287,Z2847⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3259 u123 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z925,Z3945,Z925,Z925⟩,(R u1 Z1653 1),Z2437⟩,⟨⟨Z391,Z3458,Z391,Z391⟩,⟨(R u7 Z1129 7),Z4028,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1914 6),Z2606⟩,⟨⟨Z563,Z3670,Z563,Z563⟩,⟨Z1334,Z4144,Z1334,Z1334⟩,(R (R u42 Z2142 42) u58 58),(R u62 Z2761 62)⟩,⟨⟨Z758,Z3859,Z758,Z758⟩,(R u94 (R u93 Z1457 93) 94),Z2324,(R u116 Z2896 116)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3314 u126 126),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z954,Z3967,Z954,Z954⟩,(R u42 Z1698 42),Z2468⟩,⟨⟨(R u42 Z440 42),Z3514,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨Z1176,Z4050,Z1176,Z1176⟩,(R u7 Z1976 7),(R u116 Z2674 116)⟩,⟨⟨Z619,Z3724,Z619,Z619⟩,⟨(R Z1372 u123 123),Z4166,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z2209,(R (R Z2805 u102 102) u126 126)⟩,⟨⟨(R u1 Z795 1),Z3881,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R u94 Z1533 94) u126 126),(R u62 Z2343 62),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3339,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z1025 u5 5) u29 29),Z3985,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,(R u100 Z1780 100),(R u57 Z2499 57)⟩,⟨⟨Z500,Z3570,Z500,Z500⟩,⟨Z1216,Z4072,Z1216,Z1216⟩,(R Z2034 u36 36),(R u116 (R u100 Z2690 100) 116)⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z3780,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,Z1388,(R u42 Z2236 42),Z2823⟩,⟨⟨Z840,Z3905,Z840,Z840⟩,Z1566,Z2392,Z3091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3231,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z896,Z3931,Z896,Z896⟩,(R Z1612 u64 64),Z2420⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3424,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u94 (R u70 Z1097 70) 94),Z4013,(R u94 (R u70 Z1097 70) 94),(R u94 (R u70 Z1097 70) 94)⟩,(R Z1874 u5 5),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z539,Z3633,Z539,Z539⟩,⟨Z1283,Z4131,Z1283,Z1283⟩,(R u42 Z2118 42),Z2749⟩,⟨⟨(R u71 Z727 71),Z3827,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1414,Z2303,Z2854⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3295,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,Z3949,Z935,Z935⟩,Z1661,Z2444⟩,⟨⟨(R u65 Z408 65),Z3477,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1146 71),Z4033,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1921 6),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z576,Z3696,Z576,Z576⟩,⟨(R Z1345 u59 59),Z4149,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2175,Z2766⟩,⟨⟨Z771,Z3863,Z771,Z771⟩,(R u94 (R u93 Z1462 93) 94),Z2328,Z2909⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3319,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z972,Z3971,Z972,Z972⟩,(R Z1716 u36 36),Z2473⟩,⟨⟨(R Z469 u106 106),Z3521,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨Z1186,Z4056,Z1186,Z1186⟩,(R u71 Z1994 71),(R u116 Z2678 116)⟩,⟨⟨Z633,Z3750,Z633,Z633⟩,Z1376,(R Z2219 u123 123),Z2809⟩,⟨⟨(R u1 Z804 1),Z3885,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1541,Z2359,(R u121 Z2974 121)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3353,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1037,Z3995,Z1037,Z1037⟩,Z1789,(R u121 Z2516 121)⟩,⟨⟨Z507,Z3577,Z507,Z507⟩,⟨(R u57 Z1231 57),Z4092,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z2064,(R u116 Z2695 116)⟩,⟨⟨(R u7 Z688 7),Z3787,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1392,Z2255,Z2833⟩,⟨⟨Z852,Z3909,Z852,Z852⟩,(R u93 Z1571 93),Z2396,(R u116 Z3095 116)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3235 u61 61) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z902,Z3937,Z902,Z902⟩,Z1623,Z2425⟩,⟨⟨Z368,Z3433,Z368,Z368⟩,⟨Z1110,Z4017,Z1110,Z1110⟩,Z1890,(R u116 Z2570 116)⟩,⟨⟨Z551,Z3644,Z551,Z551⟩,⟨(R (R Z1294 u30 30) u58 58),Z4135,(R (R Z1294 u30 30) u58 58),(R (R Z1294 u30 30) u58 58)⟩,(R u42 Z2126 42),Z2753⟩,⟨⟨Z735,Z3833,Z735,Z735⟩,Z1419,Z2307,Z2863⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3299,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z945,Z3959,Z945,Z945⟩,(R u65 Z1676 65),(R Z2458 u64 64)⟩,⟨⟨Z421,Z3498,Z421,Z421⟩,⟨(R u71 Z1153 71),Z4040,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1958,(R Z2620 u59 59)⟩,⟨⟨Z580,Z3712,Z580,Z580⟩,⟨Z1353,Z4154,Z1353,Z1353⟩,Z2188,(R u62 Z2771 62)⟩,⟨⟨Z781,Z3873,Z781,Z781⟩,(R u93 Z1480 93),(R u42 Z2334 42),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3323,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z976 u52 52),Z3977,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1760,Z2485⟩,⟨⟨Z478,Z3555,Z478,Z478⟩,⟨Z1196,Z4060,Z1196,Z1196⟩,(R u71 Z2002 71),(R u116 Z2682 116)⟩,⟨⟨(R u6 Z651 6),Z3758,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1380,Z2223,Z2813⟩,⟨⟨Z814,Z3897,Z814,Z814⟩,Z1553,Z2383,Z3052⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3376,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u93 Z1045 93),Z3999,(R u93 Z1045 93),(R u93 Z1045 93)⟩,(R u116 (R u100 Z1831 100) 116),(R u121 Z2525 121)⟩,⟨⟨Z521,Z3610,Z521,Z521⟩,⟨(R u121 (R u93 Z1249 93) 121),Z4096,(R u121 (R u93 Z1249 93) 121),(R u121 (R u93 Z1249 93) 121)⟩,(R u57 (R u42 Z2074 42) 57),(R Z2721 u61 61)⟩,⟨⟨(R u7 Z697 7),Z3801,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1402,Z2259,Z2837⟩,⟨⟨Z860,Z3919,Z860,Z860⟩,(R u93 Z1576 93),Z2404,(R u121 Z3142 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398580 ok2398580)
