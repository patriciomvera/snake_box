import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2472534 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 679987) (lf 155653) (lf 155653)) (node (lf 30239724216359) (lf 3424633) (lf 30239724216359) (lf 30239724216359)) (lf 105565935485086) (lf 16711885015)) (node (node (lf 253969) (lf 3449251) (lf 253969) (lf 253969)) (node (lf 128654538793122) (lf 12886007872) (lf 128654538793122) (lf 128654538793122)) (lf 97926681115943859833552900) (lf 1153043564894748832)) (node (node (lf 47830433718291) (lf 3309867) (lf 47830433718291) (lf 47830433718291)) (node (lf 132504104607913) (lf 16912449560) (lf 132504104607913) (lf 132504104607913)) (lf 7969930299079227113608) (lf 128108474212521)) (node (node (lf 6375596055) (lf 3490133) (lf 6375596055) (lf 6375596055)) (node (lf 1116994424628740264) (lf 14631485526) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 62127843418185) (lf 9298226494919463764140))) (node (node (node (lf 1597587) (lf 1153058409375531192) (lf 1597587) (lf 1597587)) (node (lf 127005338427555) (lf 1089543) (lf 127005338427555) (lf 127005338427555)) (lf 106115691389105) (lf 1567303803253391388)) (node (node (lf 1433759) (lf 3244303) (lf 1433759) (lf 1433759)) (node (lf 15906218155) (lf 16107233392) (lf 15906218155) (lf 15906218155)) (lf 1630279) (lf 59930162274341)) (node (node (lf 963870386419851398) (lf 3473719) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 33538661834789) (lf 109963242962996) (lf 33538661834789) (lf 33538661834789)) (lf 1053962173398212802) (lf 61030076801099)) (node (node (lf 10625612834976808796176) (lf 3277151) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1548349) (lf 136354743648356) (lf 1548349) (lf 1548349)) (lf 5704933395) (lf 7449927759))) (node (node (node (lf 581639) (lf 16980484285) (lf 581639) (lf 581639)) (node (lf 1333088032240467976) (lf 13422362629) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 9445602264933595545776) (lf 139103053717661)) (node (node (lf 3422724115) (lf 3490073) (lf 3422724115) (lf 3422724115)) (node (lf 4228243495) (lf 13422960712) (lf 4228243495) (lf 4228243495)) (lf 118211393151171) (lf 61029808365639)) (node (node (lf 120407194820755) (lf 3457347) (lf 120407194820755) (lf 120407194820755)) (node (lf 103366442524820) (lf 126456051843126) (lf 103366442524820) (lf 103366442524820)) (lf 15906480331) (lf 68726792478797)) (node (node (lf 11476967587) (lf 3424615) (lf 11476967587) (lf 11476967587)) (lf 68723570810909) (lf 119311307415701) (lf 62129856946257))) (node (node (node (lf 368645) (lf 17249018049) (lf 368645) (lf 368645)) (node (lf 8560081976655523119240) (lf 16643981317) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624729795) (lf 17248805081)) (node (node (lf 29139004497941) (lf 3309861) (lf 29139004497941) (lf 29139004497941)) (node (lf 62125695688745) (lf 16644186232) (lf 62125695688745) (lf 62125695688745)) (lf 1477224663142154248) (lf 130857387475110)) (node (node (lf 10805813397) (lf 3490121) (lf 10805813397) (lf 10805813397)) (node (lf 104465954168998) (lf 117661166649416) (lf 104465954168998) (lf 104465954168998)) (lf 6375989319) (lf 132507057873069)) (node (node (lf 99517145063587) (lf 3375473) (lf 99517145063587) (lf 99517145063587)) (lf 35738356211759) (lf 1540282755446259734) (lf 141303419347177)))) (node (node (node (node (lf 286727) (lf 3080313) (lf 286727) (lf 286727)) (node (lf 56628540137507) (lf 3539321) (lf 56628540137507) (lf 56628540137507)) (lf 35738356260913) (lf 136903762026697)) (node (node (lf 385031) (lf 3383707) (lf 385031) (lf 385031)) (node (lf 4094009387) (lf 14228185172) (lf 4094009387) (lf 4094009387)) (lf 117111747289283) (lf 6778806339)) (node (node (lf 47832446984211) (lf 3211569) (lf 47832446984211) (lf 47832446984211)) (node (lf 8855301943827497287824) (lf 109962437656616) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8560262142083443753096) (lf 136904835670185)) (node (node (lf 12819112095) (lf 3424599) (lf 12819112095) (lf 12819112095)) (node (lf 4228358187) (lf 131955757547606) (lf 4228358187) (lf 4228358187)) (lf 114912858317001) (lf 7584211051))) (node (node (node (lf 73733) (lf 1925339) (lf 73733) (lf 73733)) (node (lf 8486285992611741450374) (lf 1089553) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197744817) (lf 14832853197)) (node (node (lf 1187857) (lf 3522835) (lf 1187857) (lf 1187857)) (node (lf 12684992677) (lf 16912539772) (lf 12684992677) (lf 12684992677)) (lf 56630151028807) (lf 13134568224772871192612)) (node (node (lf 10330320810210796666888) (lf 3391803) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11363464594523139899412) (lf 125356405981236) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6241755211) (lf 13355938164705535279146)) (node (node (lf 864779649745649808) (lf 3195235) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8389140541) (lf 136354877866086) (lf 8389140541) (lf 8389140541)) (lf 1744981) (lf 132507192090831))) (node (node (node (lf 1630343) (lf 901182) (lf 1630343) (lf 1630343)) (node (lf 101716168335525) (lf 14362001413) (lf 101716168335525) (lf 101716168335525)) (lf 9445602263833815416992) (lf 6376054815)) (node (node (lf 5570224147) (lf 3244315) (lf 5570224147) (lf 5570224147)) (node (lf 11879702695) (lf 14362484822) (lf 11879702695) (lf 11879702695)) (lf 7896134315035445444742) (lf 1612345298024710182)) (node (node (lf 1946378261) (lf 3227973) (lf 1946378261) (lf 1946378261)) (node (lf 1499191) (lf 138550679928886) (lf 1499191) (lf 1499191)) (lf 14832738501) (lf 62129722662957)) (node (node (lf 29139809902627) (lf 3359083) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472877) (lf 120960776315028) (lf 1657386792662171728))) (node (node (node (lf 630829) (lf 3187075) (lf 630829) (lf 630829)) (node (lf 1400875) (lf 1187847) (lf 1400875) (lf 1400875)) (lf 46734143692867) (lf 17248805025)) (node (node (lf 83417800140907063963435012) (lf 3309863) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62126769446957) (lf 12080021528) (lf 62126769446957) (lf 62126769446957)) (lf 128106595147973) (lf 128108608659625)) (node (node (lf 14832345237) (lf 3244363) (lf 14832345237) (lf 14832345237)) (node (lf 104465886920854) (lf 128656283091016) (lf 104465886920854) (lf 104465886920854)) (lf 14027448519) (lf 139104127639757)) (node (node (lf 125906229436579) (lf 3482023) (lf 125906229436579) (lf 125906229436579)) (lf 4362592287) (lf 119311441649815) (lf 132507057660081)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303956185305) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811120685952352403462) (lf 3391869) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1441187619047702576) (lf 14832853195)) (node (node (lf 647215) (lf 3178765) (lf 647215) (lf 647215)) (node (lf 7315267629) (lf 1785991) (lf 7315267629) (lf 7315267629)) (lf 125907840344261) (lf 6913024035)) (node (node (lf 84023517546408279781031942) (lf 3391797) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557187619) (lf 125355600674856) (lf 3557187619) (lf 3557187619)) (lf 1486246156383641666) (lf 9150634525732254580904)) (node (node (lf 12819095703) (lf 3178845) (lf 12819095703) (lf 12819095703)) (node (lf 4093992987) (lf 15436824678) (lf 4093992987) (lf 4093992987)) (lf 16174948559) (lf 62129856897071))) (node (node (node (lf 1122437) (lf 208915598770268) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 11274616837) (lf 1384489) (lf 1384489)) (lf 141300197728441) (lf 139103053766869)) (node (node (lf 663569) (lf 3162391) (lf 663569) (lf 663569)) (node (lf 1433647) (lf 11275477032) (lf 1433647) (lf 1433647)) (lf 98530627489893313900199942) (lf 128108474179749)) (node (node (lf 1261025489527685128) (lf 3375425) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 11363464594523139899412) (lf 136351522422836) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315529805) (lf 1071986469458493610)) (node (node (lf 6644080675) (lf 3375461) (lf 6644080675) (lf 6644080675)) (node (lf 8389107757) (lf 138554169589866) (lf 8389107757) (lf 8389107757)) (lf 51132995510293) (lf 131407411994831))) (node (node (node (lf 79791760533807327459983364) (lf 141304224751857) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716168335497) (lf 15301640197) (lf 101716168335497) (lf 101716168335497)) (lf 5570601027) (lf 14967070879)) (node (node (lf 10403094675) (lf 3244321) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 15302008932) (lf 12819226795) (lf 12819226795)) (lf 1646665) (lf 131407277777063)) (node (node (lf 4093911069) (lf 3162439) (lf 4093911069) (lf 4093911069)) (node (lf 34638307581975) (lf 14631305280) (lf 34638307581975) (lf 34638307581975)) (lf 1695823) (lf 68726792429613)) (node (node (lf 55528357437477) (lf 3178861) (lf 55528357437477) (lf 55528357437477)) (lf 864795044384964764) (lf 1761367) (lf 1657386792527724592))) (node (node (node (lf 1679505) (lf 3252619) (lf 1679505) (lf 1679505)) (node (lf 10994736874783114616866) (lf 1105944) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042021443) (lf 17248788689)) (node (node (lf 117108525670547) (lf 3424553) (lf 117108525670547) (lf 117108525670547)) (node (lf 91882494649641645491191824) (lf 14227767320) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 128107668906183) (lf 136904835915977)) (node (node (lf 2214846491) (lf 3211601) (lf 2214846491) (lf 2214846491)) (node (lf 106115288719529) (lf 117661971955796) (lf 106115288719529) (lf 106115288719529)) (lf 14966972619) (lf 132507057823917)) (node (node (lf 125906229502117) (lf 3391859) (lf 125906229502117) (lf 125906229502117)) (lf 516143) (lf 122060287959190) (lf 9445818464107210014928)))) (node (node (node (node (lf 1204359) (lf 140754200363224) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 3539325) (lf 100617059377319) (lf 100617059377319)) (lf 106115691421881) (lf 999920078253801626)) (node (node (lf 1695889) (lf 3293453) (lf 1695889) (lf 1695889)) (node (lf 90673421238059478307651620) (lf 15436144742) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8412634141899923931268) (lf 1876069)) (node (node (lf 118209782210711) (lf 3522869) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691405331) (lf 136350717116456) (lf 3691405331) (lf 3691405331)) (lf 129207314784459) (lf 61030211084387)) (node (node (lf 1318945) (lf 3342685) (lf 1318945) (lf 1318945)) (node (lf 1414164371881738266) (lf 16913219708) (lf 1414164371881738266) (lf 1414164371881738266)) (lf 16174948553) (lf 61030076833871))) (node (node (node (lf 1105927) (lf 1711436585126035516) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 12214255621) (lf 26940786647049) (lf 26940786647049)) (lf 106115288670369) (lf 14832803997)) (node (node (lf 1712273) (lf 3375385) (lf 1712273) (lf 1712273)) (node (lf 7449485359) (lf 12215001142) (lf 7449485359) (lf 7449485359)) (lf 127007083520195) (lf 127558718357668)) (node (node (lf 1270031589472165906) (lf 3522881) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 101716973625493) (lf 116560447045686) (lf 101716973625493) (lf 101716973625493)) (lf 100344827939109294114947140) (lf 62129722712141)) (node (node (lf 3422904355) (lf 3506533) (lf 3422904355) (lf 3422904355)) (lf 68723839311925) (lf 12544200348022960848916) (lf 1080995317913600174))) (node (node (node (lf 237585) (lf 141304224686273) (lf 237585) (lf 237585)) (node (lf 128105521160357) (lf 15704342533) (lf 128105521160357) (lf 128105521160357)) (lf 6644359235) (lf 122610245099679)) (node (node (lf 29138736029715) (lf 3424547) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040583343) (lf 15704662122) (lf 16040583343) (lf 16040583343)) (lf 1477224663142154308) (lf 130857454854310)) (node (node (lf 6241624093) (lf 3375433) (lf 6241624093) (lf 6241624093)) (node (lf 1396149973036613654) (lf 131954281152576) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 7449747535) (lf 110016824868412175078228012)) (node (node (lf 88255274378863047984037892) (lf 3342701) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1135011022027194524) (lf 52232641372183) (lf 141303419363561))) (node (node (node (lf 1417373) (lf 3318163) (lf 1417373) (lf 1417373)) (node (lf 129204361715875) (lf 12080701492) (lf 129204361715875) (lf 129204361715875)) (lf 55531042086981) (lf 1153043565163249872)) (node (node (lf 954848892909928580) (lf 3162411) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 132504104607919) (lf 15435874328) (lf 132504104607919) (lf 132504104607919)) (lf 119310502109321) (lf 132506789388489)) (node (node (lf 2080595991) (lf 3375445) (lf 2080595991) (lf 2080595991)) (node (lf 136902151184565) (lf 128657088397396) (lf 136902151184565) (lf 136902151184565)) (lf 16040845519) (lf 139104127590573)) (node (node (lf 1368103) (lf 3539315) (lf 1368103) (lf 1368103)) (lf 106115691372719) (lf 14564384981) (lf 9445818464106941382832))))) (node (node (node (node (node (lf 286725) (lf 203416228479026) (lf 286725) (lf 286725)) (node (lf 56628003282983) (lf 3449251) (lf 56628003282983) (lf 56628003282983)) (lf 864796144030826654) (lf 136903762043081)) (node (node (lf 385041) (lf 3482023) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 13422362631) (lf 1417261) (lf 1417261)) (lf 112713432342723) (lf 1153042465383121056)) (node (node (lf 30238650343447) (lf 3457325) (lf 30238650343447) (lf 30238650343447)) (node (lf 7084346957107568115856) (lf 98967321215016) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8560226109437932765320) (lf 136905372803273)) (node (node (lf 6375858207) (lf 3539285) (lf 6375858207) (lf 6375858207)) (node (lf 1116998273120780456) (lf 125358687682646) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 12396576851988690042896) (lf 9298240007367613317292))) (node (node (node (lf 1597603) (lf 1153058409375531192) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 1106053) (lf 127005875298467) (lf 127005875298467)) (lf 106115691389089) (lf 1567320846287667228)) (node (node (lf 1695903) (lf 3260687) (lf 1695903) (lf 1695903)) (node (lf 11879686309) (lf 16643981319) (lf 11879686309) (lf 11879686309)) (lf 47833655337027) (lf 1603340847750594628)) (node (node (lf 18143619768341) (lf 3506487) (lf 18143619768341) (lf 18143619768341)) (node (lf 33538661834773) (lf 116560312827956) (lf 33538661834773) (lf 33538661834773)) (lf 1679437) (lf 61030076801067)) (node (node (lf 10805829789) (lf 3318163) (lf 10805829789) (lf 10805829789)) (node (lf 4362575925) (lf 138553766936676) (lf 4362575925) (lf 4362575925)) (lf 5839151171) (lf 7449927727))) (node (node (node (lf 1122439) (lf 1153060608667254972) (lf 1122439) (lf 1122439)) (node (lf 1333091880732508168) (lf 13422862408) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 9445602264933595545760) (lf 9298154428528259072156)) (node (node (lf 5570207763) (lf 3522841) (lf 5570207763) (lf 5570207763)) (node (lf 7449468967) (lf 14227767313) (lf 7449468967) (lf 7449468967)) (lf 127007486173379) (lf 1612349146651181126)) (node (node (lf 86871888846994) (lf 3490115) (lf 86871888846994) (lf 86871888846994)) (node (lf 101167217803412) (lf 128655075131446) (lf 101167217803412) (lf 101167217803412)) (lf 14027432133) (lf 68726792478765)) (node (node (lf 11476983971) (lf 3457383) (lf 11476983971) (lf 11476983971)) (lf 106115557138605) (lf 121510330671253) (lf 62129856946225))) (node (node (node (lf 630789) (lf 17248952513) (lf 630789) (lf 630789)) (node (lf 8560118005452542083208) (lf 16644087928) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 111063963566275) (lf 14967054497)) (node (node (lf 46731190542357) (lf 3162407) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446959) (lf 16912449553) (lf 62126769446959) (lf 62126769446959)) (lf 1477224663142137864) (lf 132506789404901)) (node (node (lf 12684894365) (lf 3539273) (lf 12684894365) (lf 12684894365)) (node (lf 104465954168982) (lf 14631370824) (lf 104465954168982) (lf 104465954168982)) (lf 7449731143) (lf 139104127639781)) (node (node (lf 125905424130211) (lf 3408241) (lf 125905424130211) (lf 125905424130211)) (lf 35738356211743) (lf 12617996332616565440534) (lf 132507057856721)))) (node (node (node (node (lf 286739) (lf 3080313) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 3187075) (lf 56628540203047) (lf 56628540203047)) (lf 35738356260897) (lf 16711885001)) (node (node (lf 647175) (lf 3178761) (lf 647175) (lf 647175)) (node (lf 7315234859) (lf 14362001415) (lf 7315234859) (lf 7315234859)) (lf 125907840311491) (lf 6778806307)) (node (node (lf 47832447049751) (lf 3244337) (lf 47832447049751) (lf 47832447049751)) (node (lf 8855301943827363070096) (lf 116559507521576) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1663051) (lf 9150666052579048063176)) (node (node (lf 14966595743) (lf 3473751) (lf 14966595743) (lf 14966595743)) (node (lf 4228358171) (lf 136353804124246) (lf 4228358171) (lf 4228358171)) (lf 14027448525) (lf 62129856929871))) (node (node (node (lf 172037) (lf 16913350874) (lf 172037) (lf 172037)) (node (lf 8486322021408760414342) (lf 1187973) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 141300197744801) (lf 16980353243)) (node (node (lf 139273) (lf 3178773) (lf 139273) (lf 139273)) (node (lf 15906218149) (lf 196625) (lf 15906218149) (lf 15906218149)) (lf 56630687899719) (lf 1603340847750348836)) (node (node (lf 10330320810210796666888) (lf 3440955) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1387141674136125476) (lf 126455917625396) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 7315497035) (lf 13355938164155175485482)) (node (node (lf 2617548835) (lf 3228003) (lf 2617548835) (lf 2617548835)) (node (lf 4094074925) (lf 138553901154406) (lf 4094074925) (lf 4094074925)) (lf 51132995625029) (lf 132507192090799))) (node (node (node (lf 1122313) (lf 770110) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 14362386518) (lf 128104447402149) (lf 128104447402149)) (lf 1597507) (lf 1576312102153994270)) (node (node (lf 5570256915) (lf 3277083) (lf 5570256915) (lf 5570256915)) (node (lf 12819243183) (lf 1785873) (lf 12819243183) (lf 12819243183)) (lf 8486430125394151096454) (lf 1612349146650951718)) (node (node (lf 4093878299) (lf 3260741) (lf 4093878299) (lf 4093878299)) (node (lf 34638307680295) (lf 109964048269376) (lf 34638307680295) (lf 34638307680295)) (lf 15906480325) (lf 68727060930637)) (node (node (lf 55528088969251) (lf 3391851) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472861) (lf 118761551593620) (lf 1657386792662171696))) (node (node (node (lf 9887797121271134814212) (lf 3195139) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7181017131) (lf 1105937) (lf 7181017131) (lf 7181017131)) (lf 55530236715075) (lf 14832836817)) (node (node (lf 83418980732527781374738436) (lf 3326247) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446953) (lf 12214255640) (lf 62126769446953) (lf 62126769446953)) (lf 119311039013063) (lf 136905372803303)) (node (node (lf 14832607389) (lf 3342667) (lf 14832607389) (lf 14832607389)) (node (lf 106115288719541) (lf 131954818023496) (lf 106115288719541) (lf 106115288719541)) (lf 14966989007) (lf 139104127639725)) (node (node (lf 99517413531813) (lf 3506545) (lf 99517413531813) (lf 99517413531813)) (lf 4228309039) (lf 122609976533143) (lf 141303419314385)))) (node (node (node (node (lf 1204357) (lf 141303956185273) (lf 1204357) (lf 1204357)) (node (lf 96218610196643) (lf 3416479) (lf 96218610196643) (lf 96218610196643)) (lf 1441187619047702560) (lf 14967070923)) (node (node (lf 9961593105864873607174) (lf 3195149) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009381) (lf 15301640199) (lf 4094009381) (lf 4094009381)) (lf 125908377215173) (lf 7181459523)) (node (node (lf 100615985488019) (lf 3424565) (lf 100615985488019) (lf 100615985488019)) (node (lf 3557187603) (lf 126455112319016) (lf 3557187603) (lf 3557187603)) (lf 120410416455883) (lf 9150666052579047833768)) (node (node (lf 14966579351) (lf 3195229) (lf 14966579351) (lf 14966579351)) (node (lf 4228276267) (lf 15705260138) (lf 4228276267) (lf 4228276267)) (lf 14027432137) (lf 7584211023))) (node (node (node (lf 1220741) (lf 208915598770236) (lf 1220741) (lf 1220741)) (node (lf 26940786663461) (lf 11275378728) (lf 26940786663461) (lf 26940786663461)) (lf 106115557105825) (lf 121510733455517)) (node (node (lf 1187977) (lf 3211543) (lf 1187977) (lf 1187977)) (node (lf 3288719403) (lf 12080021521) (lf 3288719403) (lf 3288719403)) (lf 98531217785703672605851654) (lf 130307497435301)) (node (node (lf 1261025489527668744) (lf 3408193) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1387141674136010772) (lf 138550545711156) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 6241755205) (lf 1941613)) (node (node (lf 2886000675) (lf 3391845) (lf 2886000675) (lf 2886000675)) (node (lf 8389107741) (lf 136355548954736) (lf 8389107741) (lf 8389107741)) (lf 1531274456545771588) (lf 131407411994799))) (node (node (node (lf 79791760605864921497911300) (lf 17249050873) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128105521160359) (lf 15301910628) (lf 128105521160359) (lf 128105521160359)) (lf 6644342851) (lf 14967038159)) (node (node (lf 10403111059) (lf 3277089) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 15435874321) (lf 16040452267) (lf 16040452267)) (lf 44535120453701) (lf 128108608413863)) (node (node (lf 6241394717) (lf 3211591) (lf 6241394717) (lf 6241394717)) (node (lf 1396149973036711974) (lf 125357211287616) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 5436465227) (lf 110016824881924623630630956)) (node (node (lf 55528894308389) (lf 3195245) (lf 55528894308389) (lf 55528894308389)) (lf 1135012671898681516) (lf 52232641470535) (lf 141303419363565))) (node (node (node (lf 1286277) (lf 3260675) (lf 1286277) (lf 1286277)) (node (lf 96218878664867) (lf 11274616839) (lf 96218878664867) (lf 96218878664867)) (lf 46734412161093) (lf 14832771233)) (node (node (lf 117110136283283) (lf 3457321) (lf 117110136283283) (lf 117110136283283)) (node (lf 91882494649641645356941328) (lf 14362001432) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 119311039013061) (lf 136904835915945)) (node (node (lf 2214846487) (lf 3293521) (lf 2214846487) (lf 2214846487)) (node (lf 136902151184567) (lf 14631469140) (lf 136902151184567) (lf 136902151184567)) (lf 16040714443) (lf 139104396091597)) (node (node (lf 6641602578041397330052) (lf 3424627) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 516127) (lf 118761685827734) (lf 9445818464107210014896)))) (node (node (node (node (lf 1335431) (lf 140754200363192) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 3383707) (lf 127005338443943) (lf 127005338443943)) (lf 106115691421873) (lf 1810525)) (node (node (lf 1302663) (lf 3326221) (lf 1302663) (lf 1302663)) (node (lf 11879686315) (lf 15704342535) (lf 11879686315) (lf 11879686315)) (lf 8412670170696942895236) (lf 59930162520133)) (node (node (lf 819742003734659206) (lf 3359031) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 417827) (lf 138549740404776) (lf 417827) (lf 417827)) (lf 120410416439491) (lf 61030211084363)) (node (node (lf 35736342749209) (lf 3162463) (lf 35736342749209) (lf 35736342749209)) (node (lf 1414164371881672730) (lf 126459138850916) (lf 1414164371881672730) (lf 1414164371881672730)) (lf 8855378520966094717072) (lf 61030076833839))) (node (node (node (lf 73735) (lf 1711436585126035516) (lf 73735) (lf 73735)) (node (lf 10920688686960707141640) (lf 12214902838) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 141300197695649) (lf 16980353229)) (node (node (lf 1204243) (lf 3408153) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 12885426193) (lf 3154468903) (lf 3154468903)) (lf 118211393167559) (lf 129757741613220)) (node (node (lf 87421711769747) (lf 3547567) (lf 87421711769747) (lf 87421711769747)) (node (lf 103915996881045) (lf 117659958689846) (lf 103915996881045) (lf 103915996881045)) (lf 14027432139) (lf 68726792478821)) (node (node (lf 6644129827) (lf 3539301) (lf 6644129827) (lf 6644129827)) (lf 68723839311917) (lf 1531274456545656852) (lf 1080995317645164718))) (node (node (node (lf 368657) (lf 17249050817) (lf 368657) (lf 368657)) (node (lf 101716705222793) (lf 15704563818) (lf 101716705222793) (lf 101716705222793)) (lf 97322144410151951708749891) (lf 1004422578034032798)) (node (node (lf 46730922074131) (lf 3178789) (lf 46730922074131) (lf 46730922074131)) (node (lf 8781505959783715651750) (lf 16107044881) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12101424440460528091144) (lf 1071984270166769830)) (node (node (lf 10805813403) (lf 3408201) (lf 10805813403) (lf 10805813403)) (node (lf 105015777091735) (lf 136352327729216) (lf 105015777091735) (lf 105015777091735)) (lf 5302214727) (lf 132507057873125)) (node (node (lf 88255274414894044026257412) (lf 3285391) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1564735) (lf 1540282755446358086) (lf 132507192074449))) (node (node (node (lf 1679517) (lf 3326211) (lf 1679517) (lf 1679517)) (node (lf 95669055742114) (lf 12214255623) (lf 95669055742114) (lf 95669055742114)) (lf 97926090784102505085681668) (lf 999920078052524192)) (node (node (lf 954862087519248516) (lf 3195179) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 106114751766697) (lf 15704342552) (lf 106114751766697) (lf 106114751766697)) (lf 128106595131529) (lf 132506789388457)) (node (node (lf 4228112411) (lf 3391829) (lf 4228112411) (lf 4228112411)) (node (lf 136901614280873) (lf 131955623329876) (lf 136901614280873) (lf 136901614280873)) (lf 8781650092566125297862) (lf 9298240007368016167116)) (node (node (lf 25841275035683) (lf 3252619) (lf 25841275035683) (lf 25841275035683)) (lf 106115691372703) (lf 119311441764553) (lf 9445818463007429755056))))) (node (node (node (node (node (lf 548869) (lf 2039929) (lf 548869) (lf 548869)) (node (lf 56628540153895) (lf 3473785) (lf 56628540153895) (lf 56628540153895)) (lf 105015575691422) (lf 14564368585)) (node (node (lf 647185) (lf 3514795) (lf 647185) (lf 647185)) (node (lf 3288703019) (lf 13422878792) (lf 3288703019) (lf 3288703019)) (lf 117111478853827) (lf 6913040483)) (node (node (lf 47830836387863) (lf 3522861) (lf 47830836387863) (lf 47830836387863)) (node (lf 8855234388183685070992) (lf 100066832859176) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8560262138234951729288) (lf 136905372803241)) (node (node (lf 10805829787) (lf 3359063) (lf 10805829787) (lf 10805829787)) (node (lf 1116998273120764072) (lf 126458199326806) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 12396716465226540220432) (lf 1957999))) (node (node (node (lf 873787397950718084) (lf 2072811) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875364007) (lf 139269) (lf 127005875364007) (lf 127005875364007)) (lf 141300197744825) (lf 1567320846287601692)) (node (node (lf 1695919) (lf 3293455) (lf 1695919) (lf 1695919)) (node (lf 12685025453) (lf 16644104312) (lf 12685025453) (lf 12685025453)) (lf 56629748359235) (lf 1603340847750594596)) (node (node (lf 13745439023113) (lf 3522871) (lf 13745439023113) (lf 13745439023113)) (node (lf 29140480991253) (lf 117659824472116) (lf 29140480991253) (lf 29140480991253)) (lf 5436448843) (lf 13355938164705535475786)) (node (node (lf 12953329823) (lf 3342687) (lf 12953329823) (lf 12953329823)) (node (lf 4362575917) (lf 128658296356966) (lf 4362575917) (lf 4362575917)) (lf 5839151123) (lf 110620845065368920025317422))) (node (node (node (lf 1237127) (lf 7449862207) (lf 1237127) (lf 1237127)) (node (lf 1333091880732491784) (lf 14227767301) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 9445602264933595480224) (lf 1826911)) (node (node (lf 1812127763) (lf 3162395) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 14228267092) (lf 7449600047) (lf 7449600047)) (lf 127008023044291) (lf 1612349146651181094)) (node (node (lf 1286173) (lf 3178821) (lf 1286173) (lf 1286173)) (node (lf 103366241058964) (lf 131953610063926) (lf 103366241058964) (lf 103366241058964)) (lf 14832771277) (lf 68727060930661)) (node (node (lf 93469629776035) (lf 3506535) (lf 93469629776035) (lf 93469629776035)) (lf 106115557138589) (lf 120960776315076) (lf 62129856716849))) (node (node (node (lf 368669) (lf 1157563659344281792) (lf 368669) (lf 368669)) (node (lf 8560118009301034123400) (lf 16912449541) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1613893) (lf 17248805073)) (node (node (lf 46732801155093) (lf 3211559) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416605737) (lf 16912621692) (lf 35737416605737) (lf 35737416605737)) (lf 114912455614661) (lf 136904835916005)) (node (node (lf 14832378013) (lf 3162443) (lf 14832378013) (lf 14832378013)) (node (lf 101167352037526) (lf 125357748158536) (lf 101167352037526) (lf 101167352037526)) (lf 7449862223) (lf 130307900350669)) (node (node (lf 99517413499043) (lf 3441009) (lf 99517413499043) (lf 99517413499043)) (lf 4362592311) (lf 122610110881991) (lf 132507057856689)))) (node (node (node (node (lf 548883) (lf 3080313) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 3219847) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738356162593) (lf 1117012018962530504)) (node (node (lf 385055) (lf 3211529) (lf 385055) (lf 385055)) (node (lf 3288703013) (lf 14362402902) (lf 3288703013) (lf 3288703013)) (lf 125908377182403) (lf 7181492323)) (node (node (lf 84022336846697872777953286) (lf 3309873) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691421747) (lf 117659019165736) (lf 3691421747) (lf 3691421747)) (lf 1486230763086635074) (lf 9150666052579048063144)) (node (node (lf 10671579287) (lf 3490135) (lf 10671579287) (lf 10671579287)) (node (lf 4094058539) (lf 138552827412566) (lf 4094058539) (lf 4094058539)) (lf 14027448521) (lf 7584211047))) (node (node (node (lf 303109) (lf 2072701) (lf 303109) (lf 303109)) (node (lf 8486322024707362447494) (lf 196613) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115557171377) (lf 14832853149)) (node (node (lf 270353) (lf 3227925) (lf 270353) (lf 270353)) (node (lf 15906349229) (lf 1187864) (lf 15906349229) (lf 15906349229)) (lf 56630687883331) (lf 130307766132933)) (node (node (lf 1261025489527685140) (lf 3522875) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1387141674136125460) (lf 128654940913716) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 5436448837) (lf 16040960235)) (node (node (lf 2885984291) (lf 3309923) (lf 2885984291) (lf 2885984291)) (node (lf 4094074909) (lf 131957099724906) (lf 4094074909) (lf 4094074909)) (lf 51132995624981) (lf 132507192058063))) (node (node (node (lf 40134926082057) (lf 7382745150) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222823) (lf 1785861) (lf 101716705222823) (lf 101716705222823)) (lf 4765294659) (lf 14967070935)) (node (node (lf 82814444134824463330082835) (lf 3178785) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16040468655) (lf 1786001) (lf 16040468655) (lf 16040468655)) (lf 8486466154191170060422) (lf 13208364209366475784230)) (node (node (lf 6241361947) (lf 3293509) (lf 6241361947) (lf 6241361947)) (node (lf 34638307680279) (lf 116561118134336) (lf 34638307680279) (lf 34638307680279)) (lf 15906611405) (lf 68727060930605)) (node (node (lf 55528894275619) (lf 3441003) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971885) (lf 120960574849172) (lf 13577312605488510795824))) (node (node (node (lf 1286289) (lf 3219847) (lf 1286289) (lf 1286289)) (node (lf 7181033515) (lf 1187975) (lf 7181033515) (lf 7181033515)) (lf 46734412128323) (lf 17248788697)) (node (node (lf 83418980840616371454885892) (lf 3375401) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 91880723694654925561987088) (lf 12885426200) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128107132035271) (lf 132506789404873)) (node (node (lf 8117414157133615939732) (lf 3457357) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101717107974313) (lf 136352864600136) (lf 101717107974313) (lf 101717107974313)) (lf 16040730831) (lf 139104396091621)) (node (node (lf 125905692598437) (lf 3539313) (lf 125905692598437) (lf 125905692598437)) (lf 4228309023) (lf 122060287959238) (lf 141303419314353)))) (node (node (node (node (lf 1335429) (lf 141303956054201) (lf 1335429) (lf 1335429)) (node (lf 100616656707747) (lf 3441021) (lf 100616656707747) (lf 100616656707747)) (lf 1441187619047604256) (lf 14967070875)) (node (node (lf 1302673) (lf 3244301) (lf 1302673) (lf 1302673)) (node (lf 7315234853) (lf 15301927012) (lf 7315234853) (lf 7315234853)) (lf 125908377247941) (lf 7181459491)) (node (node (lf 118208171532435) (lf 3473717) (lf 118208171532435) (lf 118208171532435)) (node (lf 450611) (lf 128654135607336) (lf 450611) (lf 450611)) (lf 129206509478091) (lf 9150666052578913616040)) (node (node (lf 14966841503) (lf 3277149) (lf 14966841503) (lf 14966841503)) (node (lf 3422904347) (lf 16107913328) (lf 3422904347) (lf 3422904347)) (lf 132505178579145) (lf 7584210991))) (node (node (node (lf 1351813) (lf 208915598639164) (lf 1351813) (lf 1351813)) (node (lf 22542605918217) (lf 12080021509) (lf 22542605918217) (lf 22542605918217)) (lf 141300197728433) (lf 14832804045)) (node (node (lf 1319057) (lf 3227927) (lf 1319057) (lf 1319057)) (node (lf 3288719399) (lf 12080783412) (lf 3288719399) (lf 3288719399)) (lf 98531217821735768159698950) (lf 129757943210180)) (node (node (lf 1269787) (lf 3440961) (lf 1269787) (lf 1269787)) (node (lf 103916265447589) (lf 105565330604086) (lf 103916265447589) (lf 103916265447589)) (lf 7315497029) (lf 62129722712165)) (node (node (lf 3422871587) (lf 3424613) (lf 3422871587) (lf 3422871587)) (node (lf 35738221977645) (lf 138554572243056) (lf 35738221977645) (lf 35738221977645)) (lf 1531274456545771540) (lf 1080995317913796814))) (node (node (node (lf 756683911430455428) (lf 141304224751809) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 101716705222821) (lf 15435874309) (lf 101716705222821) (lf 101716705222821)) (lf 5033746499) (lf 14967038111)) (node (node (lf 84672462880915) (lf 3326241) (lf 84672462880915) (lf 84672462880915)) (node (lf 12819226791) (lf 15436226662) (lf 12819226791) (lf 12819226791)) (lf 40136939708425) (lf 131407143297191)) (node (node (lf 4093878293) (lf 3227975) (lf 4093878293) (lf 4093878293)) (node (lf 1396149973036711958) (lf 126456722931776) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 5436465223) (lf 110016382146554406048989228)) (node (node (lf 55528894341157) (lf 3244397) (lf 55528894341157) (lf 55528894341157)) (lf 1135012671898681500) (lf 52232641470487) (lf 132507192107217))) (node (node (node (lf 1417349) (lf 3285391) (lf 1417349) (lf 1417349)) (node (lf 129204361732267) (lf 11275395112) (lf 129204361732267) (lf 129204361732267)) (lf 55530505183301) (lf 17248755921)) (node (node (lf 117110136348821) (lf 3506473) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783081) (lf 1785880) (lf 106114751783081) (lf 106114751783081)) (lf 128107132035269) (lf 128108608430249)) (node (node (lf 4228128799) (lf 3342673) (lf 4228128799) (lf 4228128799)) (node (lf 136901614297257) (lf 125358553464916) (lf 136901614297257) (lf 136901614297257)) (lf 14966972615) (lf 139104396091565)) (node (node (lf 8412490009117514285188) (lf 3473779) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4228309039) (lf 999917878962077846) (lf 8892402629997261095088)))) (node (node (node (node (lf 1597575) (lf 140754200232120) (lf 1597575) (lf 1597575)) (node (lf 127005875314855) (lf 57349) (lf 127005875314855) (lf 127005875314855)) (lf 106115691421857) (lf 68725718556749)) (node (node (lf 1433735) (lf 3162383) (lf 1433735) (lf 1433735)) (node (lf 11611234469) (lf 15704580202) (lf 11611234469) (lf 11611234469)) (lf 8412670172895966150788) (lf 59930162520101)) (node (node (lf 963857191810515078) (lf 3408183) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 417811) (lf 100067638165556) (lf 417811) (lf 417811)) (lf 981897982156300482) (lf 61030211084331)) (node (node (lf 35736342732825) (lf 3211615) (lf 35736342732825) (lf 35736342732825)) (node (lf 1414163271698956314) (lf 128658162139236) (lf 1414163271698956314) (lf 1414163271698956314)) (lf 5839167571) (lf 7449960527))) (node (node (node (lf 188423) (lf 17249050861) (lf 188423) (lf 188423)) (node (lf 1333091880732508196) (lf 12885426181) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 141300197630113) (lf 16980353181)) (node (node (lf 1543675923) (lf 3424537) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 12886089792) (lf 4228243499) (lf 4228243499)) (lf 127007486189767) (lf 1062977070777794724)) (node (node (lf 120407194837147) (lf 3359043) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163456660) (lf 14631223350) (lf 846777897163456660) (lf 846777897163456660)) (lf 13758980293) (lf 59930565189709)) (node (node (lf 87650737709102135901454371) (lf 3359079) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723839311901) (lf 121510599237829) (lf 1076488969238724782))) (node (node (node (lf 630801) (lf 17249018097) (lf 630801) (lf 630801)) (node (lf 6789194545579406164104) (lf 16107044869) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277955) (lf 17248805085)) (node (node (lf 46731190509587) (lf 3195173) (lf 46731190509587) (lf 46731190509587)) (node (lf 1450033) (lf 16107315312) (lf 1450033) (lf 1450033)) (lf 12101424440460528091144) (lf 127558852591782)) (node (node (lf 10537361557) (lf 3424585) (lf 10537361557) (lf 10537361557)) (node (lf 101717107859607) (lf 138551351017536) (lf 101717107859607) (lf 101717107859607)) (lf 6375989323) (lf 139104396091627)) (node (node (lf 88255274414894044227608580) (lf 3309935) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 4362592311) (lf 1540282755446358038) (lf 141303419363505))) (node (node (node (lf 1679533) (lf 3350935) (lf 1679533) (lf 1679533)) (node (lf 128654538801323) (lf 12214919222) (lf 128654538801323) (lf 128654538801323)) (lf 97926681079912863791333380) (lf 1153043565163249824)) (node (node (lf 1237015) (lf 3244331) (lf 1237015) (lf 1237015)) (node (lf 132503030833321) (lf 16107044888) (lf 132503030833321) (lf 132503030833321)) (lf 128107668971721) (lf 136904835899593)) (node (node (lf 6375596059) (lf 3424597) (lf 6375596059) (lf 6375596059)) (node (lf 136902151184553) (lf 136353669906516) (lf 136902151184553) (lf 136902151184553)) (lf 1712209) (lf 9298240007368016167084)) (node (node (lf 30239321546787) (lf 3375481) (lf 30239321546787) (lf 30239321546787)) (lf 105565935550638) (lf 136903762043093) (lf 811091))))) (node (node (node (node (node (lf 155655) (lf 3080313) (lf 155655) (lf 155655)) (node (lf 56628003266595) (lf 3506553) (lf 56628003266595) (lf 56628003266595)) (lf 1581121) (lf 16711885013)) (node (node (lf 253959) (lf 3547567) (lf 253959) (lf 253959)) (node (lf 3020251173) (lf 14227767303) (lf 3020251173) (lf 3020251173)) (lf 125907571876035) (lf 7181475939)) (node (node (lf 47832447000599) (lf 3178801) (lf 47832447000599) (lf 47832447000599)) (node (lf 8855301943827497320592) (lf 105564391079976) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8560262142083443769480) (lf 132506789159081)) (node (node (lf 10805829783) (lf 3408215) (lf 10805829783) (lf 10805829783)) (node (lf 4228358195) (lf 128657222615126) (lf 4228358195) (lf 4228358195)) (lf 12396716465226540187664) (lf 62129856929895))) (node (node (node (lf 1089541) (lf 2072795) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 1187845) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691323553) (lf 14832853205)) (node (node (lf 927837191354318982) (lf 3326223) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906250925) (lf 16912449543) (lf 15906250925) (lf 15906250925)) (lf 47834058006599) (lf 1603336999258325028)) (node (node (lf 18143619768329) (lf 3359035) (lf 18143619768329) (lf 18143619768329)) (node (lf 33538661720085) (lf 14631206964) (lf 33538661720085) (lf 33538661720085)) (lf 5167996997) (lf 13355938164705535475754)) (node (node (lf 12953329821) (lf 3514795) (lf 12953329821) (lf 12953329821)) (node (lf 4362575901) (lf 131956831289446) (lf 4362575901) (lf 4362575901)) (lf 12470386349580669698066) (lf 132507192090855))) (node (node (node (lf 1368199) (lf 901214) (lf 1368199) (lf 1368199)) (node (lf 97318121824421) (lf 14228168788) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933327044768) (lf 6376054863)) (node (node (lf 3422740499) (lf 3195163) (lf 3422740499) (lf 3422740499)) (node (lf 11879702699) (lf 14362001425) (lf 11879702699) (lf 11879702699)) (lf 127008023109831) (lf 13208364209366475784230)) (node (node (lf 2214830107) (lf 3195205) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163456660) (lf 136351656640566) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906513101) (lf 62129722662989)) (node (node (lf 1351717) (lf 3539303) (lf 1351717) (lf 1351717)) (lf 139101174472885) (lf 990910679573102740) (lf 62129722499121))) (node (node (node (lf 630813) (lf 3162371) (lf 630813) (lf 630813)) (node (lf 8560118009301034107016) (lf 16912523388) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 42336097181763) (lf 14966988961)) (node (node (lf 46732801187861) (lf 3227943) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695672361) (lf 11274616856) (lf 62125695672361) (lf 62125695672361)) (lf 119310502125765) (lf 128108608659657)) (node (node (lf 12684861589) (lf 3195211) (lf 12684861589) (lf 12684861589)) (node (lf 855785096552431766) (lf 126457259802696) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027448523) (lf 130307900350637)) (node (node (lf 125905692565667) (lf 3457393) (lf 125905692565667) (lf 125905692565667)) (lf 4362592303) (lf 122610110881943) (lf 141303419347153)))) (node (node (node (node (lf 548899) (lf 3080313) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 3375485) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738221944865) (lf 14967087323)) (node (node (lf 647199) (lf 3227913) (lf 647199) (lf 647199)) (node (lf 4094042157) (lf 1785863) (lf 4094042157) (lf 4094042157)) (lf 117111747322053) (lf 6913024067)) (node (node (lf 84023517438318590189256710) (lf 3375413) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 434227) (lf 14631108648) (lf 434227) (lf 434227)) (lf 1486246156383649867) (lf 8855486620552901755048)) (node (node (lf 12819095707) (lf 3539287) (lf 12819095707) (lf 12819095707)) (node (lf 4094058523) (lf 15302606948) (lf 4094058523) (lf 4094058523)) (lf 132505178595529) (lf 62129856897103))) (node (node (node (lf 565253) (lf 68726792364093) (lf 565253) (lf 565253)) (node (lf 8486322024707295297670) (lf 1089560) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115557171361) (lf 121510733455565)) (node (node (lf 401425) (lf 3277077) (lf 401425) (lf 401425)) (node (lf 8707709976289488486564) (lf 11274616849) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687948871) (lf 130307766132901)) (node (node (lf 1261021641035644936) (lf 3350935) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1387137825643986964) (lf 131953475846196) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 6241787981) (lf 131407546245291)) (node (node (lf 3422855203) (lf 3342691) (lf 3422855203) (lf 3422855203)) (node (lf 8389107765) (lf 136355146301546) (lf 8389107765) (lf 8389107765)) (lf 46734814781461) (lf 132507192058031))) (node (node (node (lf 79790579942186610048679940) (lf 7382745150) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289447) (lf 1785989) (lf 128104984289447) (lf 128104984289447)) (lf 5033730115) (lf 14967070927)) (node (node (lf 10134659219) (lf 3211553) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 15301640209) (lf 11745452199) (lf 11745452199)) (lf 8486466157489704943750) (lf 131407277777095)) (node (node (lf 2214830101) (lf 3342661) (lf 2214830101) (lf 2214830101)) (node (lf 30239992635415) (lf 117660629778496) (lf 30239992635415) (lf 30239992635415)) (lf 8707854109071898132676) (lf 68726792429645)) (node (node (lf 29140078370853) (lf 3457387) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971869) (lf 990910679573102740) (lf 1657386792661942320))) (node (node (node (lf 1417361) (lf 3227907) (lf 1417361) (lf 1417361)) (node (lf 7181000739) (lf 196615) (lf 7181000739) (lf 7181000739)) (lf 55530505150531) (lf 14832836769)) (node (node (lf 99516339626131) (lf 3408169) (lf 99516339626131) (lf 99516339626131)) (node (lf 91882494582086001678942224) (lf 13422362648) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 114912455614601) (lf 132506789404841)) (node (node (lf 1302559) (lf 3178833) (lf 1302559) (lf 1302559)) (node (lf 136901614297269) (lf 138551887888456) (lf 136901614297269) (lf 136901614297269)) (lf 13893198023) (lf 132507057823949)) (node (node (lf 125906229469349) (lf 3359091) (lf 125906229469349) (lf 125906229469349)) (lf 516151) (lf 999917878962077846) (lf 132506789224625)))) (node (node (node (node (lf 1597573) (lf 136904835801273) (lf 1597573) (lf 1597573)) (node (lf 127004935774371) (lf 3473789) (lf 127004935774371) (lf 127004935774371)) (lf 1441187618913386528) (lf 14698504347)) (node (node (lf 1433745) (lf 3260685) (lf 1433745) (lf 1433745)) (node (lf 7315365933) (lf 15435874311) (lf 7315365933) (lf 7315365933)) (lf 7822338331541218279556) (lf 106993846205060452603936802)) (node (node (lf 118209782145171) (lf 3506485) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691405347) (lf 131952670539816) (lf 3691405347) (lf 3691405347)) (lf 120410282221763) (lf 1925227)) (node (node (lf 8191210140627843104918) (lf 3293533) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1414164371881738282) (lf 16644784248) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 16174948557) (lf 7449960551))) (node (node (node (lf 1613957) (lf 1711436585126035516) (lf 1613957) (lf 1613957)) (node (lf 26940786663433) (lf 12080685108) (lf 26940786663433) (lf 26940786663433)) (lf 141300197728417) (lf 16980353237)) (node (node (lf 1450129) (lf 3277079) (lf 1450129) (lf 1450129)) (node (lf 4228259887) (lf 12214255633) (lf 4228259887) (lf 4228259887)) (lf 118210990497987) (lf 129757943210148)) (node (node (lf 1946378259) (lf 3473729) (lf 1946378259) (lf 1946378259)) (node (lf 103916265447573) (lf 109963377180726) (lf 103916265447573) (lf 103916265447573)) (lf 7315628109) (lf 68727060930667)) (node (node (lf 6644097059) (lf 3457381) (lf 6644097059) (lf 6644097059)) (node (lf 35738221977629) (lf 138555109113976) (lf 35738221977629) (lf 35738221977629)) (lf 1531270608053633044) (lf 1080995317913796782))) (node (node (node (lf 900799099506311300) (lf 17249050865) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 128104984289445) (lf 15436128358) (lf 128104984289445) (lf 128104984289445)) (lf 5570617411) (lf 122610245099727)) (node (node (lf 1220629) (lf 3391779) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 15704342545) (lf 16040452263) (lf 16040452263)) (lf 44535120453641) (lf 130857454854342)) (node (node (lf 6241361941) (lf 3342663) (lf 6241361941) (lf 6241361941)) (node (lf 1396146124410372118) (lf 128655746220096) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 6376005711) (lf 110016824881924623630434348)) (node (node (lf 88253503491431971867082756) (lf 3309933) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1135012671898615964) (lf 47834326425623) (lf 132507192107185))) (node (node (node (lf 1679493) (lf 3293443) (lf 1679493) (lf 1679493)) (node (lf 129204227498147) (lf 12080021511) (lf 129204227498147) (lf 129204227498147)) (lf 55531042054213) (lf 14564335777)) (node (node (lf 810733704834072708) (lf 3522857) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132503030849705) (lf 15301640216) (lf 132503030849705) (lf 132503030849705)) (lf 128107668906181) (lf 136905372803301)) (node (node (lf 6375612447) (lf 3342675) (lf 6375612447) (lf 6375612447)) (node (lf 106115288703145) (lf 126458065109076) (lf 106115288703145) (lf 106115288703145)) (lf 16040714439) (lf 139104127590605)) (node (node (lf 8412526040113556504708) (lf 3506547) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228309023) (lf 122060220711062) (lf 9445818464107209818288)))) (node (node (node (node (lf 1335443) (lf 136904768684216) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 1105925) (lf 100617059360931) (lf 100617059360931)) (lf 141300197744829) (lf 68725718556701)) (node (node (lf 1695879) (lf 3211535) (lf 1695879) (lf 1695879)) (node (lf 12684992683) (lf 16107044871) (lf 12684992683) (lf 12684992683)) (lf 8412670172896167501956) (lf 55531981545509)) (node (node (lf 963870385950048390) (lf 3424567) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1482805) (lf 105565196386356) (lf 1482805) (lf 1482805)) (lf 1053955576194228418) (lf 59930565173291)) (node (node (lf 10625473221738958618640) (lf 3244383) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1414164371210584090) (lf 131956697071716) (lf 1414164371210584090) (lf 1414164371210584090)) (lf 5704933443) (lf 7449960495))) (node (node (node (lf 319495) (lf 16980484317) (lf 319495) (lf 319495)) (node (lf 10920688686960707141640) (lf 12885991488) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 7121298999747529801888) (lf 139103053717709)) (node (node (lf 1812111379) (lf 3473689) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 13422362641) (lf 7449468971) (lf 7449468971)) (lf 127008023060679) (lf 1892455)) (node (node (lf 120407060603027) (lf 3424579) (lf 120407060603027) (lf 120407060603027)) (node (lf 103366442524836) (lf 125356540198966) (lf 103366442524836) (lf 103366442524836)) (lf 14832738507) (lf 59930565189677)) (node (node (lf 11208532131) (lf 3408231) (lf 11208532131) (lf 11208532131)) (lf 68723570810925) (lf 121510599237781) (lf 1974385))) (node (node (node (lf 237573) (lf 141303956250817) (lf 237573) (lf 237573)) (node (lf 8560118009301034123428) (lf 16107217008) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624713411) (lf 14967054545)) (node (node (lf 46732801122323) (lf 3227941) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737416622121) (lf 16643981329) (lf 35737416622121) (lf 35737416622121)) (lf 1477220814650114056) (lf 1071984270166769830)) (node (node (lf 12684861595) (lf 3457353) (lf 12684861595) (lf 12684861595)) (node (lf 105015642742935) (lf 116561655005256) (lf 105015642742935) (lf 105015642742935)) (lf 7449731147) (lf 132507057873101)) (node (node (lf 95119098552483) (lf 3342703) (lf 95119098552483) (lf 95119098552483)) (lf 532543) (lf 1540278906820018198) (lf 132507191877809))) (node (node (node (lf 918828892453732484) (lf 3416479) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128654404575394) (lf 12885426183) (lf 128654404575394) (lf 128654404575394)) (lf 97926681115941660810297348) (lf 1153043565163184288)) (node (node (lf 30238247673875) (lf 3260715) (lf 30238247673875) (lf 30238247673875)) (node (lf 132504104607917) (lf 16643981336) (lf 132504104607917) (lf 132504104607917)) (lf 8560262142083443769540) (lf 136904835899561)) (node (node (lf 4228112407) (lf 3473749) (lf 4228112407) (lf 4228112407)) (node (lf 864792845495992488) (lf 138552693194836) (lf 864792845495992488) (lf 864792845495992488)) (lf 62127843434569) (lf 9298240007368015970476)) (node (node (lf 56627600613411) (lf 3408249) (lf 56627600613411) (lf 56627600613411)) (lf 105565935550622) (lf 14564384969) (lf 811059))))))
set_option maxRecDepth 524288 in
private def p2472534 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c43268a4c80c328c452482bb11fe07e45128a1d0f162954105806114822034502888312be0e446188bc28723017c0008c5a80c329243c58a55192e29445188063144a00b40158a1d09a220344fe89ff1402222443f8881124e24444f2832f146a07bc1c88ca701262274434896f13a2160c1cb840f07522994652806300c21f3c3e887870eb1329e3d08848994b297461bc76d0d6d0e465248391101a2804440893500c2289461b8869120e32941778410994b1e2c6478a5491ff07e447f8a55192e294437d8ca394ba323e3c68848857728f45248a3103f200b401582bb191e1e2c52a880d13fa27fc444887f124e24441cb832f074228d41bb8c971942294264bc685192d32860f7833e8f1700bc014878b14822034502888312be327e26f8c9d89421b72647ca3103f2017c5128001143a323c47f8a55041631c247fc02f005600a4374878b14a2290464b880d0ffa27fc502887f110625ec4af85b709be291425085f90be50aee524805f144a287415d88ff18ff024c63f889c9937203c3618c99985627f264bc02f005a32563538c93981a2032632ca011406279247fcbd5137a0aec030805f000600046328139119621d447f82710d1a1e643618561109d31960fc8c6514a9323e6328c8f14a9324625486c2991f00bc016880d13fe281443f88831366257c6188a410e022944646c6850d4d30de02f8001186d31963c58c651481322e4af8c8993d2281262fca25000628740498211114231164fd88e692ab0dcc40d4329865207e40bc80fd005a00a44aa81071472317c5308c45048a23bc43f89111872321e63e8a34990b0c3c1974c45947207e402f8a250002287415a8c4518e1320e1cb8c6b9112249a622c551190628f4207840d187228d41878c45143631aa641ca27143e0dcc1b383fb07f2029a62fc02d0052317c1228c4b989623ca62fc2b512aa041c194817900be28940008a1d18e205e462f8c83081a103c40789fd1112249c4c289bd072e1ffc4008c62990705e4640c05f144a000409c88c518ff21a446681a098bf0ad402f80030002287462f495582f2017c0008a1d12aa318263ec30f18f700b4015832e98f30dcc40e4c7785ba06641d0840f075e28f4532837310aa1122635c2dd0332249c1cb83a1081e28f41b98c6b089131d625f8c4698e71be4637c4930a11314663388f492ab292419481f902f20d3c1a8820504022954628895514c230cc520805f144a000450e8c6f18e3024c62e889e98df30c44ac895b111221fc4938911072e0b740cc802d00560e842078a3d18d611241bc832f146931b6372881898d7217c52e87931091255607e817903f208041028a5514921e2c5208c65144a00bc0148005143a024c450887112aa203c25a8a0718d3137c633c88512c131966188c5992be312e4418a05101d30de46281388f1700bc016802b189612fc4ff8c4710fe29144bd89b30b6e1ff43538c36865307e43c58c59040a0ca21cac60910310ca651c8391072a03f4016802b0052091447788f310fe220c4888a050651318e25785db0aca1b0a630c11118ba22ca62cc78b02f20aec02f80030002287462c8c5f8422239462ec86d18b7231c09c4c5983f2041c6284c5786f2315642f881a98a712fc36e4c5194922954512802f005a00a40028a1d048a23cc47a8883110a28144b08c4b148230c426f8093096a313e4508c4d93f62552625cc3318851e2e0bc8391072a017c000878b0271312652084ab09bd3116016802b121e27f4194c329188a28d2623c5fb0be530de52886e70db930d64068c0b98162442618c02f005230d23c5c2bb03f203f40308a250006287446288c7119621a44368875113e22cc47288ff012609c461b8a350f1628e461889bd111227f4622cc391887203c5304c3986de0d923c5c90703f200bc0148107040a292452a8c3914821e2c530880f140a220c4af8c348f171e2c620c2eb14ba30fe3008c3d8dd630ee42e88189873241c25f878b05d62f3c52e87850dda1b7a3c5c061144a0bc43c58bce986f07e4017802d005600a4194890f1222222443f89bd12b627fc6188107040a292452a880d14c230cc5208c3589be15542714c33897e1bc436e4c318006000450e8111042212bc34687990d8530be18783af065530b64878c2b943626f2614c4770d4d309e34286a4984b12542e08345078a308e1e1807e984317f42f84c1f8d721adc2a5877100fd307635c86b70a96125a609c5771825306e34387350e4d306610b86f30db9305e343873b0e49305650789c994362722609c2d9014d3046343872a981f26f450d88ec981b26cc605ca1313fd302608581091801301e1a986c5180b2484601c9e913853006104820b178b2f140084bff88e21a8a5fec883136d2fee083835497f308141a94bf397e626125fbc87f12220cb25fac86b00212fce444897897e300440ea8bde97df01ac0cf8893141a233a5f6c89f17d701ac5f4c86d11252f9e3c386c497cb21a406f8be390ce00425f0c01117bf01ac4338bdd941622425edc80d06a62f664fe8bd79436246a5e8cbd111392f564448bd393fa201a5e8ca0b12dd1dae3b5876900fd2f3e1f78848979b1d145e5c3b910652f2625f85ec978f146c2314bc5812621ac506889e978721b45e0c89f01252efe4188bbd910228525ddc9ef143627f25dcc21d0db9) (ReplayFast.packedGroup 6 0x1c246248a549abf29443a286aa9abb181c68b8a449ab71a143c686c4871f00a40158133117e220c479895f117a220449a8d5b19fe28d46a988bb10fe2444016838f065d343e10e86d899ff00bc016802918720dbc0fc881b19fe09046878a409a2330e40fc8d109ab7356c4308a3c9ab7105402f8a250002287442588490c8e0ae46384c61805e00b4014881d10320dd41b987030de21bf45188a3d14ba295452882eb0d0a09143538d4311dd30ce0bc805f00022874619834918c135662bb87f89aaf12fc36b4d55843a0d3a6a9c02d005600a409983331aa3310c45d4d4f85aa029a6a6c6eb1031352e1b7881c9903310c4994c33949228e46408a3d07de30ca6a4c8c1110a281c4054d3f8ab2211a67fc02d00521c2467f4d2386f22072621ca13122130ce03080fd005600a469f8d23026622fc4608883110a257c5038c331885351e32685f0986730cc520802f0052212c32286010bea128426f4c338c0630ca6a2c95b1a87284c4d94d418eea01fa69fc061005600a409988c1110a281c4308c429a47018407e8d229a7b202c0998d3b940e34e64d388c09a4700bc0158029026622e445d88c1111221fc442891b12f6281c6914c819902292269bc703103134d625f85f49a671e5c3664d31891e1712695c91b143624c2619c81903f230cc6954d2f91022802462ca0b118934b65008a03126934ae52a8709040a28c2694c88114022022693c70911fd320651c8061005600a464081329a4b212c2b28848990323044428a07117621fc4bd88b91112246c07e802f005632041f28d2390960d4c4058645100229842db8c21148932060bc8351117a220449a805f144a000450e84151096212415a8c80918f28344634c818aca31c2030c17900c23202690c02f005a00a468b881d148a18241208a411462137c2558cfd14a9347e016821d03de29545288d1d8e8a309a686c30f195933a62ed8563108d2f0e3c9884680c70c0422340619786041c51c806101fa018c206840b19d133c611d8a3099d30f6c016802b005233a44058a611a1228d4199891110fe23bc11d8a3106ea0d8a674c3db005a00ac01489ff140a21fc441891111e60ccc11d8cf11469018e5e181071472018407e802d0056018c5308d0d14ca34746888a3519d20ee41994d1d90ba29746898a3518720ea468d4d13805a00ac1dc83331222344c4894d1b90ba29740168029057628c412082eb1a3323cc2088883126d0aee10e82bb14a9345e017802b1a15344e43f88811266285442484110f8620ca686c0fd005a00ac6868d131a2b321451a4d1390a63446017802d005600a461c836f103a181c3058a45148216742db897b10fe23bc4ad82411a1f137c51884ab043a2952686c85319d300bc0158917110a26046748a3106ea20743038a451a1716742db4ce9922221fc4778ce89a130dbc1b14063978605e4031805f005e00ac000880b13fe21fc4bd8a11109617542db8a4d027223144348827132229943108d07875220d2682c88311e5340e401890f143627ba66cc36d19b133c66788a309a0312242e247798ef201fa5e1cbc302f2017c0008a1d07de318267fc241146133f63798cfb86fa206a67cc645108d33de180844499eb27fc679ca13142133c61b6836299df180466ec86110312f0e5248cdd14c201840bc80fd00be000450e8bc318c133b62fe881e99cb17f440e4cd786de0aec40e4cab843a0d92620c6550be12f0e6728a35178628c46558a5519ae0d4c3ff8801188228f41bc802f005a00ac014824111de21fc4bd89b30b6e1a9c5228a510bfa33ae372881e988300bc016802b0052310411d88ef10fe25ec2db8a451996308266bc02d0052246c4448cd699d300b4014824099cf0de440d4cab805e00b40158029048223b4477888910fe246c4de897b06a61ffc40086c90b6e128452285fd0be52f0e6728a35195629543798bc299cb00b4015830d065e0d4c671cbd7121d3386526882714c932ae017802d0c0232ac3ff830d146a23fc37f870514a22974353878d13661b1466fc87f137d32ae016802b06a6246c444890f065e28d447f87090dfe2904528868519553376030817900be000450e8cd318c1336e1b5836299b328c401680291897312c1204c89991223ca66bc8ed0481335632c85f69983289450e884b109215946604cd3862a2f6a668c02f005627fc43f897b0b6e2914667c5f9199b17c4665c645109533265ea891a997f0c0422443298f0a1b62030c0fd065201840838cbe998f30d41954cbf947228c40fc8cbf14c233161ba83649987137c5204cbf947228c40fc8cbf069e0c3c51a4cc18f46024a48cc887123132fe656834f146932f61be830104c932ee3008c3a997316dc4bd8cb790fe32d64ff880a99670f2403f406182f2017c0008a1d00c23182656c02d00560e4640689ff14262444197434f86da0d92030ca49065228c40fc817901fa0d3c1a8806114c20e4438486ff0de629045288a550d0a32b2658c885130132be42a881c995b1804655c02f005a00a435389b310fe256c26f84a10be532a63538ca78b6e32964db89e912fd328e2db832f192f260462dc9a7122d2f0e30088fe93a3284c4bd43918c020e4452a8c33148223fc51a802f005a00ac014832f122221fc4ad8c9e91ff0dec40f478b97fa24521c8c60110320aee42e8ca28417)) (q (ReplayFast.packedGroup 6 0x24c3d288a5134627726e8c78b0d492596505896487ab117c29e849c87a70f5403c83d29b9f06fc1ae83429b9b1a143438ba90f4e2eba6a0c5971a81372e1b88dc9843a0992659c3cb1965371e2a385430d6937163d782210db1370e1b883609b83069c31e867c9b2f131c6cb4dbf827a18626dec549092d36ee2628db90dae17dc3d787ad0232029a6dcc023098a1b5c36e87af044d36de3008b829b6b182c3008b609b67152424e4db18f5e1fe26d7c0b501722b2430086809b5b01bc03880b90f021fea6d5c04d026536a64138b969b4f0f1c1a04da5897a1b5a6d1cd131221368632986789b3f18d42e24d9d8ff60b343f84d9b886e0cfa6ccc9e912bd365e3d686d69b2b36341b44d938e661ad26c8c785108d362e22e85c49b0b07e43704d6d8c6e124c2e74d6394b21cec5284d619016345c6afc9d113fd357625081f90dbd354e1f288489a9307e436c4d3f8926172a634cc690d8534864e885ba9a3f07e41b24d1b911226142ed4d15911226f43644d13942623ba688c6451a1b0f944254cf194062622607cc0f0481336650d898499a30bac1224cc3800228b2660cc2b1361321e37586f71b1128962be867e857707bc030c6fb0d6d0006000810714720aec530810501fa01840158029101627fc503887f110a24444608133190e202c502888311e628f402f8a25005a00a450e8cdb06d60f6c1b2884b109207e432381a1119a21a444e8cc10126295415c821d19e132fe1e783cd1a21317e346892789561b0a030c2bb14c200b4015880b13fe21fc4888c5f05762984000880b13fe21fc50889fd1112249c0838a3900c203f451a8cbf07b6212452688271052299452c83a91066266e38e839a80030aec5308d0d00010e3e016802b061a0e42105c1ef0df61d6c35b400199860aec5308a35133628e452480fd005e00ac0148001143a202c4ff8a05140e21fc441888512f6257c4608133033205cc08888b510e222846608a55071e29142dd820b0c3617fc5268a410c9a3342661c2bb14c228d44cd8a39149203f40158029000228744058a05140e220c442895f118204cc0b98111116a21c44508cc114aa082c3308cc30bed333e2ab8d3e871f333c2fc83db0be20da4329838e998333041ed8cbf86d20d8c0fc8cd880c70ddc0314c6186ee32fa4cdc02900560aec53080fd020631846a4813300be28941f78849109615940d088cd10d2266c3254d118ee601fa67fca0b133533462fb867f094215f426d4c61901627f4444891b14920f94668880118c1330e0178029094212fc6614cd787de212a630ca25143a0f94424884b06a6159432582c3114f269443ec09310fa229a43ac8a310ea31264d0864a98630ebc1cc4961937a286c4ac42bb805200ac07e8d85020e28e40308105057630c46308a3d19fe04cc4b08c49146931de2ce8ca298930dcc187802d005600a4197890f1222245c444887f110a249c477895b130234846b081f914620d9c12283db18ee0e624b0cd85020e28e407e8105057630c46308a3d06e6206c014802d19b630e46b183db07f207e444489bd1ada28c412088f5110a25846248a550de2335c5204cff805a00ac45d88bf10fe220c48888f312be33fc68a4c61805a00ac3038a451a2228d468b8981110a245c62fc3a3066530c651c8c3118be06646a58a35005e00b40158029103a20646308375148228c4689824511de23d443f8885122225ec4b0833309c60ee42be8a650d06186c31b85bb1489344e016802b081e0bac1998a5d122a1bac37b888314aa29444db8d7899af00bc01488f5110a258442585d909bd30c651c8c3118bf31e451e4c31805200ac09988bf1106257c4798a39005e00b440e8c6106ea29045188c3109be090412282df0956317a15dca39005a00a4430885310ba28f45328a5d1aa6335c51a8d0918720dbc15d83db03f2181c5228d1b1a2e0e84207897b12fe0cfc43f888311de26dc11d8d1f1461335e016802b00520ee41998d1312220f6c206887f11de0d8c1b4837503f233c215dc85d14ba214c532802f005a00a46848c3906de207c1ed81f9057628c41208cd711de295443f86e51366357a6a9c85314ca218451e802b005204cc45d88bd117e21fc440888312f624d44798d53146a35746c54d538772354a6c7ccdb1b1b0f6c4254d8b805a00a46848c3906de0f6c0fc881f08260e84120833f049628c26c4ca551af229426c2ca490c0236126c3c8010b6d361607e820b1491360e22e84ca999b03f46664d8186de207a6bfc76f00fd23de44388f69afb1d6c3fa4d7b8f1a211a620c7a1108d0e3e5138a1f044a0e3a478ca0311e10e3e62080a68717329c614406180c20e2c1c78a609af300bc0168c8c9aef124c35a4d758ee61dd40b0807e9ae71dcc3fd4d418ede1fea619c7731a810e3e01580291a790e2e0308c33020e28e407e838f07b634241c58a349ae32ef4489438b8716354a634cc69138935be5de897c871f03f40bc80611866041c1c78a389adb206c67e87090e0a1bfc52a8a4114ba29446b5c4ab1ad31e346b3c6850d85359634286c89ac3358440d4d6393622564476802f005a00a461c8d091a9607e41fc881b1ac228c411f8c4914aa1bc437286eb1482294452e84e30f8e1aaa624ca1f005e00a401386bf0452007c0df833f06860f1407c860918913586017802919fa) (ReplayFast.packedGroup 6 0x281c44288c1140a220c4af88f303961a1c5348a270152025453683c7157a39143028ac1009a0d0c06b80f3026604bc08e8173020e2ae45ef84a3094e0044435836510da07e444f824305be024a5efc04d09be13842968bde9c93041c43b4e2b874211445588e030ba2390441e8ae1142227c44d98ad90d0e186c715880d140e22144608e451c92387456e80b9016a026404a88571c9719fc413865a9c93074c55a81c70a660d0c06b8bdf155939162d28e449c5738ac56c4bdf83a62ad40e581d114d2289c05483c7157a1814560804d08d604cc008819d17bd390656c897b1422114455881d10396074c55a8e031366071c7208ac51c6a16743438a69144e02a40368a2b0e761a8c2388aad1c3e16d430f806b112221a44338011017603e41a28e47874238a2722c31d1005390e39d8e419c7a2b92701cac913662b643438e03158a38f4572873b1bde17fc5604e3f90ae210a71ec827159938ee30d84650b9938e610286c89c6f167c2d08be09c6b1a1c39e84790d45382e6f3867e907b26cc56c86871c1620f2719c6eb10a2206a718c1311c5f246c50d88b8907b1a8c399873b0e6a2b9441e8adc9c5b035c1a14e2b95ca38a639d88329c17382c713c60b1581387e5348a270152036c0718be090ef0f941aa483d817202dc04c809710a21fec3fb86eb0f791b1e18a880288a327c40e38ad90d0e29a451380b7016602a43638ad5107a2b84379826104ce07e410e881506fa0dec55c8abd156a2ab40e681d5061a21dc56e87351c3e3894564810710060d5c228859d0b4a246c56280111112182443388b9158221a470c84751bf1389630185fd158211dc5624e1f93661a8a43bc0b9016e1fe43c28d52907b1b1c56a89b3038e2b6405b80b3107a21dc13081f9043a2b6455c880b13fa222448d8e1f157a388e1f28e21862a0d4a70fc9b31c3a2b7443b86870d4602e405b87330e761fec42c8ae49c3b1a1c70bc7350d4521de34386ef0d461cd456e483d8d8e2b544d981c715b21a1c5348a27016e02cc05486a1107a2b7443b8ab9043a098412e86f506e20db4560880f157a2ad45568def08ea11ac4fe8a01140e07340ea8ac5111222044428985126a23042fc8ac91c2e3864035889110d2219c00885a501b2386e2ef84d5025d38660ce80e10259385e5348a27015203f4080801110ce21a4448806b033a0edc2098e1587b60da2707ca0d10d538060838aac97eb0f9455e4bed90da11c45fa4bdd97da024a449c4a10bbd21de4038a07110a2304500888113ca27f4444898512361a8456a823113661a1c44986f5158237bc23a846b158a17e45568ac9020e21dc43cc31506ad21de0838a69144e02a40d588770bbe134c26a87d10f9204bc098828d0572053c107806b17ba238a43bca69144e20042d2835500220b0443b820f10f223a2449c465038e02e405b80b304c2099c0fc8892907b071c3638ad5016e02cc3778261043a20f455c4893912611dc56085ff0a062ab456484a10b3a244608385de907b02e405b8911179e1e143fa883d0ff1244634c80b9016e01c403787810fea22ae3c28bce91272b145348a270c0a17e45608aad159211ac0838357100206bc18c830d0bbe004455a84d510ce0ddc097813110d22af40ce88ab01d91b1e56c86870d8e2b7439a8787046226cc0e38a69144e02dc05980a90d462444570880713fa28045038889110222144de89e511821b1436187c90f9607e40d5844d0a5a134c2aa828d04ba224c55a81d706da236c46e88e1155a2ae4434886d10f23804433888d129a0044029847b01b604ba488c4650d7e24445608e0b88ee37f63038ac4922302e405b80b30132025c53686030e120984133850306ea37f2449c23112f624445348a270152201c4fe8a011112220448d89bd13ca1b1436187c90f96113429684d30aaa382c436886b1126251c008806b08f60c4c06e85a1065a05642da4e0b856a29a4054889f11ca24244a98093041a0bb425888e787c6042c438c30d06a91b1e0e38ad90d0e1b1c705881515c2201c4fe8889137a383c55a81cd0f2e08c453480b7016602a436286c303f209843838ac10952211c42482c10306024c450887111ce0fbc1064e138e561c9c295850c9c231cec5e54e0f95b2382c1bb836d157a2ae4706c7971aa5382e34380b70166097413381f910222b8440389fd111226f46ff46c78d7e02e405b8099012e1b1c3998e098f7a1fda702c0e10659342e0728d0a8d8f26cc56c86870d8e1a8a5eacbd5137937fe3cb86c48d8f2b6434381c708ca37fc5608477158a1b1c570880d13fa22244de87971c09381e1d184129c0b1b0c2558e038bf22b22700ca69144e02a407f810318011b1e05c80b7016617f43828ac9155a1fe4130826709561e140fc837506f61b1c55c8ab513860c34083888312420d5a6ffc6bf017202dc0598099012e29b438387f904c2140c133878503f2128436389bd111227f44068ae106ea180c6fec22f0046133a6fdc30f07460caa6fcc89100d537de322867e9beb0ee46f9cdd510692efe5df8a009be3167407285b49bdf11dc3514ded88ee324c3514deb81ca37a665386a297c721a45f14de78c9a2b326f2c4ab0bb5378e5038cb10b6937861dc88349bbf03941964ddd8d46376e5df89b49bb31cdc6ebc8311bab32dc5084dd388ee1a8c65285b293bb))) (q (q (ReplayFast.packedGroup 6 0xf5c1a04ef1877203946f08a151406244c777c30f06593bb63a28d691d1a20c2775c68d1da13ba650a895d9406257276ace3d1da93b9e2fd8bc89dab202c5728ee70c3627fc5098a111daa2b744318d0715793b9e5728ed515ba2b3405c80b7012e026430d880b13fe284c50888310e663b943fb88290f793b9605c80b70e661fdc3fd87a70dc62b6439d8ad09dc71a343cb8de69dc3285448f8354924b24ec4924edf87b6111276ec30f074639a276dc021098a046c2fb4ed98d0a1d146f74ed5959a186c71e8ae51daa201a76bc4770b753b564ff8a1314223b4e74f8ed190522b62761cec315a93b3e0e9832e9d9b176c3618ecb9806262a764c0b9016629b404c85070a1212142674e3b816e02d41ed83ef1c76111a763c0b9016e1ccc39d87f50f4e2b62762c2170db13b0e3c686c29d831e144244ebf8dca1b6275ece47101d31be05c80b318dd3a8605c80b71d413aee4f489e69abf201c6af85b29d7307bc62dc6e90d7126064c08c5b06593ade1ef88489d6b12ac6b34eb38e6a327a758ce6306a93abe5eb89789d5b1be43fd4eab86a21b2a450c8a101253aa625585de9d4f1b8c35a4ea58df62ac2751c7850fed3a863b687f69d3f1cdc4184e9d8a022b0274dc4a11c71344e6898a109d331ccc35b4e978dda1be456a868515a13a563138acc9d271ccc3fb4bbf90121d145df4e91874237ca747c6851c713a366158a0e9d1735ec56a4e899432246419549e19436278243fc80913fe21fc5088e87875e20d2742c3df10953a0e3c38e818d1a1b0a73dc0d71cf539fe07983449cfb0e0c1a14e7b88ca172a73cc1d3184d39de0e986a69ceb1ccc3514c4f989e024a739c4bf0de2180c2834e718c06207a737c1c71cdb03941974de7840a1b1232dcde70cb539ae10288030d8a337e66f89f0923f280c48f49c194062702734c1d306561e2c6144e6781ca378e6f1880c9ccb01b4515811701f1398e4c689a7124539864c38a1313e12fce2ed8bf30b65196e04c80950c1e196a72fc80b1abe390272ec3a11069396e0e983329cb301340e98cd09caf074c6464e5587ca0d62725c2eb0485391e66c89fc9bfb035c07283411569324e08385dc911322244c285dc910737f419648818246104a433c2eb0f9511466d68c9310ce114456c8687017202d43058607155a2b0456280e50b3a11dc6148ab5136226d44db88891102220c4c289ef142a25fc40185b30c36395456e87891c96191433f881510a60d047238ae49c97177442780fd020e0f6c7254e55817202dc05a885d0ff219fc3c28645109e17741ed834d01fa392e6848ab89b5b36b440885d108a22b6434380b9016a026404a860b0c0e2b04562859d08ee30a44db888312fe16cc30d8e4a9b5b2b6440884510d0e02e405a8ae50e761a944d889b5111222044de8a151b5a2b743c488471062191430d867e9b5b1c0c6d68ac09ca716742d94c938c16324a671cce306a9394605b80b31c9f0dd46e44dfd99b2243a649cac115b211446498dfc9c8b1e244234e3b86e62ae2649c6870b3a11dc1c54bbd992630a2433c0d708a22ef471d886715c1390e1bd881a9c8316742da486795b21a1c22888669b5b01c403786990f022b6434380b9016e36b43fb86eb0f0a249c56a4e3b95b21a1c713c80f181a1a925ddc80317762032712c2230dc1382611186dc90cf18044338ac8993f1a1c3524bbd9c862b6249ccc35066522466f78477194d221e4438938910b1e5c36148678c16181c5608ac50b3a11dc65386a888a32b64228887f117626fc4338ae111222ef434381c7110a2ac40e98ab5155a2ac464f80d70c022b2404b80951c1203f40838ab908020d8a64fc1c706852ef64488abd10ce2b84228887f12b6247440b8bbd156a0dec1b78ab115722ab41ee831506aa0d4c08381f9046a08145648ad50c06389464f8ac09c1304bc0268e269c071a8c65bc86b1c512ef640b81c7016e02cc0e98ab106ea098455c81f914030c344d9c3e506a522464338ae111220df41bc8ab103a62ad2448c86715c22244430881a91232b640e3868708a221fc4df886715c2221455881d3156a1a6405b80b500e201bc4088449088e0f1c572878111221bac56e895f8f1223061ed8848913f0c541aa489190ce2b84408845110fe278c4df8ad9017202dc04c80971122382456e489195aa1cec55886870f0e1b1411987ca910b02dc059825d04ce07e438286f315ba2f9c56a486b977a26d2434c36f067d219e65b8450907b0dac224445195b21a1c4d98a1108a22ac40e98ab51c8221ac43483a1066e20f455e83c715ca1cec3518e3b107120f656c89f108a22ac441e8ae11c0639044348aad07422034502888312be28044408935039607444d986871c8a21b43438a69144e02a40ce860515820134433486d87be104a434caad08a22ac40e98ab5038e0d1441e8ae11c061144558886b101a281c44288c1140a220c4af8e4103a62ad40e581d113662b643438a69144e02a406b889f020e040455c836b157a21b4099819d0c0a2b04433cbdf0022219c434889100d6393639e8e2b88ea1a8a5efc46b0946137a436c451156221b472048f38b462f8a44fc12f10db01343028ac090d7114455881d3156a071c19f8e411c0620f45708451156228444f88ad9074238ac4358ae50e7620e2435c1c703a62ad42e88aad101a) (ReplayFast.packedGroup 6 0xfc1064211807e0842258c041096112d602084b489670104259447d805e11f223dc02f08f51206017848088ff00bc23f45838162160a028c02900a1013e014804e8b0b02c42c245878162161a029c02900a503a601580e89ce31bf47384eeb816e3e2a6bec6e31af9360e0248d829b7b00dc6de4e518de639426d9c0371b65133e02484ce8993012426444cd80921332265c0490995126e01b849a8b3702e42cd40f7806603da07cc03301f10c1605b8304860702dc1814309816e0c22185c0b7061506a605a81a880ab010c02a40578086015a609c0491825046e022811a823b011408e4121808a048208fc045023d08b6023822c844f011c1134497806e125a07dc03301f50c1e05b83068457011c115422f808e08ba114c0470451127601b849c893300dc24c449f806e127a0fbc03503ed07d601a81f483e700d40f949858a7a3baa1eac03707a9246e37f881e9127041c40589fd1436246c4c286df86b20d540fc880111261b7a7c5c29b060d3e2626386e09f0f183433c4f858fe615b43fd4f838a5e1f227c0c82916e53dfe25d85ec939f27a44e74f799ef2202a64ec1f919393df60f682669ef70cac489ca031225272e50989ca9ef328444ff4f778b2e19fa7bac75f0ec201fa44ec89d01253cee2558f3a9ee71384271844d09013dc616282c306a53dbe07083c106593db60ab832c90eb21d4049489980d6268c44c4f6b8ffa1a8a7b4c7330d753d9e39b88329ecb19dc3fd4f638fe6151c3fc4f61894217b27afc1a70889383e7078010929b268c4a64be985da01ac5f48908929327ec4a44f5d81ae0cb24a3ca0d128d262650189890bb93d6e384881a9eb3128436d4f578f0a3d5625086d69ea7041c5784a11942628444194f5184121a443624f4f8a821dfa7a6c7090c0620827a5c797108d2f465e880929e9317fc32285ec9e773cec3614f478e0a206a7a2c6ff103527861d08832937b27844de4f438e1239c27a0c70910413cfe384881e9e7b194c2f64f3b8ffa177a79cc8630b321fe279bc7cb106633cc4f14f3589221ad26bfc1f901fa0d9a3bec7711afd1dee3bd807d0ef9254650589509e6708741b04f3196fe3cbe4128b789e5b0c541f783989e572f3c794c8491e4f0f7c59a43ff84460da21fec3ff01420ff2792c4ab100e391c2f04f2387ee3c86324884a9e3f0bac1ef84109e3b13242b485770fe91906320863f00fd3c6e31d863d00fd3c6603d807d07a13c5e4048c990d913c561a1833f02ce03e2789c3a916ad307660e8f11806e1ae2787c7051c8527c64f88802980f1a346034f0d83c61ada634c04d18d135166a284de9e1708144e186c29e131db45c74d4f808e353a783c0e515e93c1601980370b953c0e3018d369e032a440534eff8bfa172277ec1d31dfa39e2730c6850d0e2e92363c6c71cc2324a66fc4ab1006337c361489d9416227277ec78b06553bae22f851e9dcb1b0c66086a29dab200c73085da997f294c65f8b289da700cc01b85cc9d8f2b5471e8ae500e22b845688daf159a186c3138ac50b3a201c6af89ff08ee284c5608a1110621d1456e86ed1d8d0436049810d1146276c45b4e9d861e0caa6e9c5b314db32943534071959a209c03849c3980a0d4a4dbc73b106126d617587d092f702e405984a109563a72038cacd0c4e2b946d7807115aa2b3432d80b9016a186c562859d136a1a043058aad158212ac4db8ad11ba62b744bd89c31dd61b0a4e1c7871da125ee2ce809714da26fc4e18a1313d225ec4c585b50bbe035c07280fd020e2ad455c8c3906de206c1a186ff03d208a26e9cad50b3a12ac4db8ad1017202dc37b87fb0ff21ccc3ad878515b21a346e98a13137e1b0a6e9c97b1422272c4f885b30b6a20e4393880308e611a40dc82891c3d26de05c80b70d0a11dc2d9897912f625fc50d8a1313d226f44ad89b70d86137c76c8785009a2b7455887050ff126d66d7807115aa174405c80b314da026430d866d10ba2b746e98ac11da62b4434287451dda20c42508a150a02280c23289b50d453b4e37e85090a0e121c2674dd380e22b5456e878d1b5e1674566861b0956374c50d8a0f1da5374e4c289bd0bbe1b2c42480fd03f20d441ed8369157101c6566882900e135f605c80b70f4e35f26d6c74508ee2fd64188d6f0b6525f6501897c80e336bc566861b15b201c437286eb0de22b4456e8ac10d0e1cd45fa8631158a16746e94bf58e6a1a1c5728acd0c3620c450a8a03136a1a8c23b8bf493cf1764270407180e2206442e89e697eb189c56249e795b22fd45728add0e6e186c4188861142e2af44f4878913ce21241f28ab91ca2219c5584bf58c562b32038cdaf1b5a19b471e8bf500e1114650189b480e301c40378e3d0efe025c04c87b90dae36bc2e88a6d0132182c264845d0d6a11425fac81b15ca36bc56680b9016e186c77287f90f0a189c5628aad0b3a20c450a8a0312fa16d442480e5156a0dbc1bc8bf5157111462288ad09b5b1b946d68ad09b5f2b344138dae917b280c45e4daf9b5e3b54570860115913bee1f28e649df3217c6a64ef790be348a6d7c65b1daa2b845668daf157202e405a868110ba218455e83e510923bd656e8ef18f123b42732c30d1dc237826d7cac91daa2b84566865b0c36189c3008daf158a17c44308e65155a2af4572806f00da3bc455a8ef386de)) (q (ReplayFast.packedGroup 6 0x119435d5055a08a09c2829c4770d5541463018fbaa09f1e345aa504d973e1e245ce504b96ae1e245ac50498d0e2e1a823c1f91bfd41162cf86931281410e640832ca08316742ee503f8b3a250281ec30f075a40ee073832ca073062c2225037803a00640235035809a090a819c7270a561caa7f9c6b90d6a06fc7f95031918e23ec138839d017e04e2816c78514ce39143cb902d176a2eac07886e30db21ae4111848d008d40be02684e2a05b2b945338e450f2e2ed45d5877d20571b8c35b502990522ec27e2c6870f3e3f12813c1d3186a3a72812c1d30d553f9e4238fe70dee1b94811cbb50f1a2eaa810c0bf029231c615f8c70a03f327c5bc501d8f0a33e280dc691178940663cf8848a02f1e9c36b50158f122f3a7f7c30f1fdd404e19785af8ffa16bc35350118f1a2f3a807c79f1f6140360e481cf1c6d402e6cc88bea0131e2c19750078b3e16845f1500581ca2b9a801c64501fa30823abc75700d62762800cfb117313f7e40e83731fbd3ffe2fe88189ffb2b4c54b8bdc9cf7074c6a18c430d4e39ec1974ffb840607fc5e24ff9904a2d5a7fbc1c70d6d3fd635c86b51fe70aac0f94ff18f122e527f7c3ab039e0caa7f6c245048606ac1084feb9f7e2baa7f4c2eb0f9d3f9e4258cd707be2d244aa8b5c9eaf3d5c4234d1b9a3627f27f2cb791c8a2dea7f1c465038e1ae27f0c227004606fc60e4fdf99ae2d227eec4ab1d993f6e37b86b69fb30fbc5fc4fd785d610427eac6e50dfa2d9a7e9c3ef06a93f462bb84c89f9f20945d24fcd8dca1b5a7e5c809172d3f2624684629f8f0b843e74fc58d4a2f0439e8bea9f870fcc1f88bdc9f831bac40d4fbf903a0dcc57648a383a20e94172826b11453ef607e83629f771bc440c4c4f80820fc44238563189e12ca780cacd1e0127ee17589fa9f730c3c49f48a38e7e228a7dbc3f102193ed645a88a09f6707e41214fb1904a2e4a7d7c4790b653eb61ef8b5094270e8c5094fab8b9611742f94fa98ad615d42834fa787ba0ea42084fa581ea0f141a04fa3820e17827d0cb430e762cfa7cfc04d04893e763be807f092a1aea7cdc2d305ae07127ccc2210dc13e5e5d08e29175d3e5637686d69f27012402285f28a4315c42904f918aea133a6ffc68d1bfd3e3e1ef83ef16693c9e4258cd71e4d3c4666b8b451c8a2d0a775c7870e492aa67308aa58e761a8a550c9db13522a7634386a2951b2a345d6873b173d2a6601a8f10952b00d401983429523064c08e4a8d8e6e1d145ce4a89967e288c58e4a8595ea041c59e4a818b9605a42e24a7d822e0d8a53cce8710621d145944a75875e1d145118d71106529c603d814294d7012402386e09447074c6174a1f86860d0415481f494371824378881e94270c3c0e9832a941b0f742084a0b8c12280e37e881e93f70c541ee820506a634ac20849f983a2309a012ca5f004927de52589f693eb291c4fa49f3947e27ca4f8ca3b13e127be53389ee93d3298c4f449db94b6276a4e9ca4313a526be51b89ae935b28bc4d649ab94ae26aa4d4ca531351269e51989a69347293c4d140a79456029a4cbca29132d010e01880428073288401c492f804e24ba163c2c71dd50156018805480af00c402b405181560142027c0ab009d014e055805280a300ec028404f8076013a029c03b00a5029e51180a6803b0074053401b8036029a00cc019014d0096550802493ef2a3401249f5951200924f9ca81004927c653e802493df2aa401249e9954a00924edca9d0049274e5428024935f29e401249ad94e200924d5ca99004926a654a8024934f29d401249a3952200924cbca6b0049027604e80248137026c012404980920092023c0470049010e0218024807300e4012492f943e009204fc09f00490116022802480d724bc0354011925e004246ac92f11a923ae49788ea8127268c04949939346265a4b9c9a312e5225e4ed889690f7276c43d487393b621ca4a5c9db1295240e4fd890290df27ec43748df93f6237a45ac9fb116922b64fd88ac911f27ec4474697941a1a5a4c6ca0d13a525de506899292cf28344b348fb941a23ea46eca0d11b923e650588f891c7282c47148b1941622c24a0ca031281235e50188d69137280c44d493f942627c20deca13037924a650989289277286c49f48a59436229214cc93b0531033649d80cc925b24ec49648c39276230a454c9a7115125b64d3898c8a7327a429c445b93d2116a451c9e91145200e4fc8802928727dc401494193e6200a49fc9ef100524f64fa88028d2f26a434b4905935e1a5a481c9ab0d2d23664d686968b4f25dc2d3453992da14e222dc94108b5235e49f845a9153250c22d48a5927a116a14cc9050531228e4818298837b235c0de489b91b206f2066c8a90199024e4528092912f228c049406b913601aa44ac89500d521ee44b806a802321ec008487390e60042437c86f0021309601b8c249dcb1a147724dbb803a36ea6dcc01d1b71302601e8c08980300fc6004f1d80923c7276dc01d1db53c5e3428f16997f1db465f4f8d8f0e317a699c68d1a653e2e37f8cfa9b83216c6e0410f807a043a178c0af05e10bbe05782ee85e702bc17941a1815a06820cfc0ad033d03ae01580ea81db00ac07642ed815e0bb20edc02d03b5075e01681d683bb00b40ee41d9805a0762088c03d0221083e01f820e841b) (ReplayFast.packedGroup 6 0x22844838c4523723fb28ddc295106546e61788291236f0ec441951b5901a2cc28d9c6e50d6d46c61028e20a35346a459951af8d2207fc36251ad8b8a46ae22f853d093146a64138b269aef1b9c6bb51a78dfa124c35c51a58956136282bc32f0b76071c82b5185894646128d1c493233d468606b85cca33f17ec2e2519da2ba2f0289fd13f033d42be0be90aea14f05f4853519b92260cb28ccccf312523a1c419910907321d2c8cbc14d21d143c644c8901075e0c3c8785195875e246450c88471d0e20cc3c9861d0c3e1d347e151199a4a21240e4817d057e2f043c49118a1bb2c3c424878921b9464e679891ca3230bb43e8510fa21e2c3a857c30f141e31ac1cb82bf0732285448991790126225c5e08901119642bc2d0907702720724854518f8d6e1aec37e84969ae335c4743518d9bbe2bb28c5ce87231335c41965187a20e40c48228e0ea2df2f0c7e150f1985e43c48b751858b46176a8c1c82916ad46066218ccc80170e641cb88490f2a1e2404988971202232c005813900ca052413881c90661002e00580bf219e09c28bfccf3199945f64148b86a2f70b9c3a687caa2f300ac0168330a2ef02bc3e751558bda308477f80cf22a945d63ca8271120222648b9c82915ad45c666c8958a2df0e740e48270a2db20a45ce516b90522e928b4c8291759459e3a88beaa25744ac58d51658b3a176a8b0c04d22c1458e22c84b2a2c340bc27084690969457e3018bc8a2bb38147f78beaa2b70f7c8acc3a31fad433e18783ab219d455e30490be9ff339147fc51558bfa3bfc2e2913101ee117430c807b1052454e2b7851ea2a31d6c35a514f9c1e441a8a6c8f904e130de3718c36a2972ebc3438ba0a29320245db51478b8a42fc2328e57174145161f78bfa8e73160439c87c8a28701346d5813101b204428a0c04d09bd3f163ce8fc4a05b035c19781c703a640b45d1513f912e234a882c04d220944f611286e0a277391489cc8271f6144de07e812ea26b040470785a3127e11642ed5133843e0d82898c15d01a203da897cda9176d44b6494893299a70814669512b904e2c3a7eccb3d1fb22e42894c82715e9447e187911ea24f2bd44138b009f8b074c7e251258dce355a891c68b0d1214dc5f04c71861e0cb41cc839701be05f4638511da20e44742978beaa2430fc41f783f313a2441c7db846d1142225c5f5800f189a2684325859d0bbe24fc2d9869108e612ca88fc3ad1ed9447642291070f92446e29b8beaa23323ec138511789c22afa88ac271073d444e0e4832e9c0b0c3c1d68e04a223003434b510f962e391486e510d940a300c365510b9016302c81e5109876220cc14583969f8f1e547e3510787e60fc45e05105999e158c27051038ea227e27e9c3151fa544061cb839b063a04e287fc0fd0be12f6e1028bdaa1fb0c5466650fb956a006400e801b135d43e64148b2c82f305e40628138a1ef013409850f5856e090a879c17f02ea04c2878c17b216d43be18783af1d0e20cc29b8c8321d205340ab8399065a43b6489892aa1d70c3c1d78e87106614dc6d190e902a6055c7b78d51026543a6310887b1329368e0e78fef0522368c12250e7986a0cb2872c5370c422664858806aa1c7006c4d350e1803627a2671ccc318f6338c51c438f871e28e286fc80b1545320e1878c82a1bb20a458a50db817a16942ee50d98ea21d345ba8b7b21af1bdc4aa50d585fe1fea869c7971751434606b85c8a19f073c19850cd81ae3bfa000c02b0052000409750cb90522d0a864c82916f1431e24986bca18b02ac058880b13fe28146218d99065a035c2e684650926430e2718abea183245c69c812ea17f124c2e250bd9d3a3fbc85dc1c917c142e624685c4a16f0c3c7f7832d10f602fc4658138a16b20a45d750b39eba1722858cc351fdd42be1878a15141e244c4a08c6b07320e5c0dd872304e201940e7813901be0cc2856cd25214f0c3c1d78897113a232c8538e871066187430f8df919073fbc1458c83121d429e1878a15141e244c63590a7073142ae3918270a153039c19850a7861e40f419680df027142962d080df0b69428e601893ca143191c2ee509f8d0a39a2410c703104133a63238ce8a13b158c2ed509b8c8e310284cd0050659425e4049095861e0ebc4ff89fd19e6310c4948e8710663fbc74e903d065a14dc0e480df0b5a37e444a886f1276231447c8693027209c41ce446d913a11b45e05093904e2cca848c47917b9423e3438b2ca11b2cbc3c68b2aa1172cb43c48b2ea113038c099508788ee137a842c6ed1aad420e3428c2888db37e42368e0ea1030a2c1ce4beda0fe24ec353831b17d941fe34586891c1d41f61d183df061e243c48b8c4318d632c44998399072e21244258413082205f415f8565028e0b9444e8bc110fa23346fc88c7134a067c09c864b01ca169483dce4120f314cc2db50778b3e16847075075976a323c5d55073838609ea7dbc3f31f6d333648e8ccd06a941c64c08e40a0df24fc4ad89bf09c208d4364506da0d6088c2fb8657206d41ae11184c7206d41a623b85b6a0cf223c0285065807600fc1205063815602bc122506188ee16cc3fe8c28a0bf0ae4161823ca0bb202c4ff89d11bc616ec80384791bf1416e0728aeca0b3168406f8de288db167c23685b29f6b34bc495410f86aa3dc47da810ea0af)))) (q (q (q (ReplayFast.packedGroup 6 0x3f9e4308fe6a27725545a44fe5a27647c44128fe4a3ef4114678859d20822504080869510dd47d66a38b8e9d67074c7594fe590c20c3c7228f11173a2da463c81d30c0e180457d8fe5170e31de072847718ed47ce64b85b6a3e321844128f111ff246763728954a27721843058fbb104a3fe288cccd7167d3fe64238e450f1a2e92008c011225531fe32a8653206d00460088ff918fd06de88c915880230044203907b036e44ec8ce8da8a3df0e2442451df97fa24f28ced19d23bd47b601d803f1526074c12051eb81ca36aa8efc80923d228146cc91390f1221241f991df104e47aa8bbc0b122ed47ae8338a8f15ea21d402691d8a3d30fc48e447798eee1de28f3c4771c39478683181d3159d477e4138b62a33b209c404906713fe310c1878c7b140e34e45028d991d76101c5b18a8f22862bd28a4cc67122d44860b086829d0311cc26c4d6d8ec600d401b86ba8cb7196c8ce4905806600dc52386370b9d196e05a80b90cb61a0a008c011120a31fe5da8b5d22920f7c6969158920b35b463f4011802241ec897880913fe281489089051d01473e4138b8e9d0320245028c030c8a3f3c2ff8e80a33b02d405c8680a14b209c5274e81904a209c5c987890bda128425f8e8117213f3e4138b80929718dc2e44905861e20244ff8c4318f627f466c8a051a0a350c2688fcf0b3a24fc4a581d311d61a243459063120a4196020803d0bbd252e40489ff061e167449f8c43207a27444a5906720ca209c5475065901227fc6218fef061e31ec4fe8cd9140a3aec852906522231e244245067904e2b2a832c6470c9220244ff8c431fde0c3c63d89fd19b228146828ebb1252274485288490f2a419a028c88b00a1252e2ce80e51be216dc229853308fa18944a589949f9f20244ff8c43061e3f3c8328f2ea15314b47e150658c0a18dc41391e7171d3f3e6278f2f904e2dca627c60523c111661228241056a0bc20dec68d127d004683d8011154e2b8c8a489ff13fa3364425884707e60fc43c2878d0f262f040de8baa8023004422c8da897cb160c035897492af0c3c1d690a8920b0c3c7f7903d065e2f946fc48eb88f21d1c812445989a20c3c40489ff140a27f46a18c431a0a336463d884b108e39143c2878d0f2646747978459120a2bdc0e99063065e16bc06f906517da441a22cc84b07e20fcc66b859d127e176c22c84b3189e255c05580af11d63fb2008cda9080e0c3c40489ff140a27f45038d431886341466c8d3918f638144258cd7108e39141f983f10f0a1e343c9919d239e00444828a9316ea2b3c88388a1113a039445a88cd065e06840e4812d20ee0444888893e920b477c8928fce8023310c702830f18f63fbc4e880111209473e702830f18f63fbc0e99063065e03945439107239e3f0a482ca9316ea2b3c0728df10b3a41e47e14011988631ec4e886991e5e03942ce9041065e16dc49f803d0202072422980111209467618786050c6e42fc8ce91e783a64346868832ea33b20945ce507b976a40864138b949ff331fc8f3830f17662a7c56d8b5907be0e8c40489ff188624a41968399072e3494424817d204131fe63f8e851ff131fe7428b58836f45245b789ff140a281c6218ebb1b3234e40db8b011fde29945718aa7009a38148a18b8d23b241ec4248795233a2dfc0728dab02ee31fa8f1c8d30341467602686450bf217b42f884a101fa1384098858102ee46728eccccf0ac213828a1ce05009a3fbc324864720f621243ca88971782234c8ae81a10b02279e4f38130a0f721147e185810f9214d481741b7a292281c69c89fd19b228146cc8d0513fe2dbc5da8a6515c62a9c203884b19ae211c1f983f10f26225c5e088b711a62c04621830f009a38148ae81a10b0204c48a184e1226a175c0e4893f036e09026b6d1d91092478c6b650679142419c83d51e7a3b2479288cc9351266244c4948fef1d3a0e6488c8396a3cb21248f1c7892271478631b90bea3bf20945c351dd96a2476e5098b8ea3b30f7c8ebc82716a135b61878bb3153e2b6c5ac83df074635b440489ff1412310c4948887065a0e641cb8d251092104c0a7817d057e44fa6b6cbb316b20e8c8138b9f061e20244ff8c43065a377c06b8b7b0c0a35b2890d12123a721243c48bb123a320a45cc5115836609c283dcbc111f6231c7f7830f0b3a40f4638893b17d641ec187832701be090409c81b7222944868e88b00a14b191c62189d1061e40f488e90a52241474642283f107e6310c7f78c031d7627446a18ae514ca2b8c553830f1c0a01548e88bab23a6441c88e887d1f8626948e78ba30c962e646f88b7f23ab18148eb51d3999e191c2b08b990f9e2e346b486cb0bfe2e8c11991d7065e03945bf51d19c0a21147f78a6515c62a9c322830f23a6441c88e8fc3239e2e8c37391d1173247543028df116fd47568ea87c90a6a394c5bf91d78c4e42fa8eac57d0a5a14242498e5316fd474e322864723a32e345e4c5ff179106f65808c431a8629945718aa7061e45748e78ba30dce1b6436b81f9094206f48928b8c837b310c18785db0bc21ff489a81c9037a0e2419551cf83a61d1c19786a501b241fa8aac5fd22a947367428b1ea3971b0c3fe85daa1f321243c490f8a3931e5442451c7876620d28e2cb2d10522c9a8e1c3b123831d3441951bf85720b0c12151bd913a) (ReplayFast.packedGroup 6 0x484c8de916e998700ac0148cc318f6430451651bd9d0e0ebc41987372386484c3a583f31d0a21ec90b88d3007a00ec5378a8b0342410409888c3131d45be5438a4522dd1b061d7830f153e297456d8afd16f62e245b58ddf0b3a3f9c0268915121e24ec50a8d0519b2212c66b88470bb60fcc1f883df0d82158c8de5175a2ea212a918c4d30b6d45d68ba83f107de0fcc74283af061e488c91a9231142a283c4898c6b185e0cb47f788471c8a07243c98bc111f609c41ce8149206148d655d8ee9156d48c61d788330e6e1d2c74391c31d0a0fbc9169223242645ba916ca391dd228f2911ca7f1dd229ea90bce8723862f0c90f521387e20fbc1f9830f223e053448a890f1a0a31ac1ce88470f1a1e4c3e1921304e2240447e92230125484e0e481b3047945d64258fb787de0f7c5a28b591dd3218463c446780163edc909921722ea48b456f8aa314c20ebc1878ee9142a283c4898c6b214e30bc196839923d234945be81c902fa119c5e04ee9a2ea48b456f8aa314c20ebc18790ef214e243c774522d875e0c3c91a8a15122630bc19681c9245a17e49188647171548d61ef83f315be2a8c53083af061e3a1c41991c30e9648d4910861f0c8e21ec5c588d30bfe06845b68aff1aa303946ef8d511b5548d656f8a6116fa18145b68aff24670134875522f81ae4812912d1e92159429e1d7830f18d60e648f48d25214d48663a287c8a42f484c8ba83af2432246450c9216a43345d41d7830f065a035c5cb9205245945d61d7830f101227fc5028cf3188624a475d8e871066470c8bc832b23d2447c3a58737039248641cb8399109205f485b91751595486688f830f075e45e4422917721e1484e1d7830f17662a7c52e8adb204e202485889ff19e6310c4948e871066447c29b889913ae1d54867920d872e1c7442450cf93fe33cc74383af1066310c88f83f307e242548724fb7801648349129213109526268ca859d07de211c722878d0f26433c91080df142a3edc4c45213a4260ebc1879219185e0cb40e4922f178648c61f883f315be2a8c883846788ce2282917c3af061e48b65be8ee99bbe2bfa233cadf154629841d7860516da2bfc06c915d10de1d2c2c0846710663ba48175213a432212c66b88471c8a47a41f99212a44b0ebc5d98a9f14ba2b6c8138809216227fc6798c431d0e20cc4258847223e14dc7e188990f3a275c3aa52138f1a484c912522987e20fcc84b520d80164834914884aa4371d2c90d5229a4320fc41f783f3108e39143c69213245148ae30d8e86a4530c3c1d7832d01ae489457f80e516fa489e9028b96a44b1e4c3c68fef061e31ec1f883ef075e20244ff8a0519e634147438833223e1d2c3e188951f86488e622803b1fd9485e4198737242d488674391c3243d433e88383af061e433c19881c903a6487c7438a1512fa25042dc869788a61a5a90fc61f0c3a3f0a90dc73721e1346e404859d1a35484e61781c91fde2b7c9098809042227fc90d88e4a43b24b450c521b861e0ebc1968cf312523a1c88f9030a43324645048e451012485e5d7921590522e5a909c0ab015e2b7c4048c890485484662884dca41f028c08e520d976647745bd8c35075e0c3c900cddf15f947761d7830f186a0cb406b85c910ff186c43f5021865a035c9028b948017002c895500b8b6e3f7e6588942836f1674585400b80220c3c7ef900b00162a9c5718bb516ba0f7c1d181b680170c3c81091dd0c0e1804413800b169e2dc457983a322b632046ef51fb8ace166a8eed021104e4774621893322b62d428eec85316a247741ef8c6d20df323c5c8400b861e19243238b51151e2b2c1ef83a322b224d449989131252002a805c40710c241bc5da900b23f62e8c0e99201171a2184322830f18f233bc5a48b0107de48348c0832ea41b035c0728b7f0bda482e77f85cb0c6a4826274920788ba1262900cb990c8e19244308407201647ec5d18a6515c62a9c1878c7916920fbc903890f17ae0d548f49200a40f074c187832f01ae48145bf80e51601481631385c8a01729945718aa70c0e18043058b0116fe2e345b780e50c92191c8f48bc1112e234c8058917196234e46f88dab2407054c0d0500b81ca40f48ae81a10b0211cc6d5900b205d47ee63c8c6d169240445d5506f861e40848fd86070c0241bc9018db715e62dc40e980e5104a0cbc5c3891517fa3aca901d06f23f6182c30386490c8e44e43c49203122a245c5fe8ebb1a0a32c469c8eb322ee47b48f48af716ea2d945e080e51be21ce44bb8dab02a61892901c30f18f61e248f488492406074c7598e9d13620e244e48c1aa4072a4c5678af716ea2d945e0915d1fce279439c51f996f22da42ce906981ca41a2837d06f069247e2837d1fb0c023f3c8fd860b0c0e218432391391fca1e244aa86e5240626fc621906f1091480e4138b6318be2e42837d0672272209c1878c7b1fde2bd45b18b73151e2e44702859d01ca1a342558fc3065e160483752019782175408491ffa0fe24ea8fec62b149d47ee4308c7923f344e43c48bcf1fcb209c59e4fdf9fbe3f948f8ce8516b93f9e026859d01ca0c3c4be88bd122625042db812f065e38147f7847308a6040485d4fe59d0a475a7efc011061e41ec7f28fe71746074c7ef86070c02182c5808b7f171a31dc5b74ca388ee328a7efc8611fbd)) (q (ReplayFast.packedGroup 6 0x236606b9205173122de31b85c91163035c873475385fe1fda390c59918e5023e1ef83db061e0e8434b8cad011d1a5e5108a69154e2a1c53f88570c6e210c61985c90abf058423fc4450fd21a0a047c80913fe310c6a183ef0742023c578884707560eb41f9830f1aa211fc7e28feb0b0e40b45a4447fa2722c02047c809108e0eac1d683df07e20fcc0478ce30abe441c7e1887d112e251c4b38977131a25d445b88d30c46068484c884707560fbc1f987bf061e11fa2c3c8571086209c784447f93fe310c19781d3140e34e45028dab025a161c088800d019211fc49f86970e321c8429c46978ea6144429c455f99c642642af421184220bc411e455f8f3a1efc798855f0ab21e743d08a051b3227fc1ef83ef07e60c3c88288b10d2e24fa458cd5121591a5e4ff8c43061e0cbc0e981c9140a0eac1d68697001a2364481894d132622644ea847f214d1a5e4ff8c43061e0cbc0e981c9140e34e41d688b30d2e22c2856c9ff18860c3c19781d3140e34e450283ab075a171423288b1019204b40d088cf12ee26348ae90a78c46429a458c9ff18860c3c19781d3140e34e450283ab075a22c431188b3131a4574853c7530a7122ce45988cf214d22c64c8899911622354853c111034204b2047c3ab075a0f7c1f883f3061e023c883889711a6068485380d71fd6338a853ca071a7227f466c89ff18860cbc09681c92269023e4fe8cd9140a366442387bf0f3a15642af8563220a17842ed81010b46023c671cf2f16fd023e4ff8c43140a023c671832f2133035c7f5c5c91aa318dc3138b9899c707240e9886f17c6275444a89450ea611fc29c408f93fe310c30d862313222f8c0e490d08017002c0048b17011e4372605c0e521cd26260d6828704e1023e58b8a7314622abc1d7830f07de0f7c5828b07011e3ba430386010c162b9c5858b0d161203944c488450c8e488450a897d122637c4198921f0e9a0a3479b49898b3a03941f883f3075e0c3c8ca8331178622840499221142a25f467891f7128216dc2ed81b108ee114c25588d8811f2c5c58c910f011e262458583af061e202c4ff8c43213126265398a31155e0c3c2fc8b0d15ce191c40589ff140a33cc6218ebb1d0e470c7b7911c811f2c5c1d7830f011e262450a89132131262632283df07e629cc5188aaf1d0e470c910861d0c3e191c5f58b0d119e17c40d08ae701fa03944058d3b0259023e6ea8a31155e0ebc743883323861d2c04790e88d8306c40ec446d8b3a06ee75e85dc811f2024605911e8013002c18784670d8226240dd808f0c0e18043058cc3061e0ebc6a8846d2292002450a8a0f122631ac6ef8399109229bc8574009875e0c3c004890f1bbe29bc5798649244911b618783af1aa2450c8de83af061e4662047d19d21de338c1d7830f011e11b48778ce3001224c4487915b1fd50026743861f2386187444c8901075e20cc39b830f18d6429c1cb91e9001209c27f5d0ef1d0e187c8e18ce30c3a21ec4d083af011e0c3c6ef832d0b5a3fac85b92250c960e64020803d125633c42ef4feb82fa06041cc892b123e0d547f5408f811e022c04890aca1df338c8ce90ee99c70c3c6718c7b0692310c91691bd9266456a8ceca75075e2b3c6478ad318da1b944308abb22b624d4499891319e630bc41981c71d3143be1d7830f1a4a43bc236ca15141e2864489891f18d6221c6178fef072e0e648f4884922b607240be878904e22404049803d06aa488a0ddc9890d8206ec30386010c160c3c1d78d5107be330c8a1914908da245c48c8d39143248848c3c03d007645d65378d6f81ca04ba236c3f107e60ebc1878ddf207a30bc1968fef14de072406f921f244235bc23651498c8e15842ab8db515e601346ef914909c1450e18783af1aa22bc45438b7116be01348758a15142e22f4489895d1d76450a0ddc6c1131206ec42283df07e20fbc1d7830f245a488c91a9175142a285c50789131d7631ac81e8c2f065a3fbc0e480df230e486c3e4518787e20fcc6679186a2eb0f7c1f783af10661cdc8ba83df22fb2d5c4148b50a2eb21846418c79219545be430867883771b041ef83ef13120ebc187905503762854489832d01ae4814641cb511dd22cf20ddc3ef07be415491a9223245a0fc432283af061e3a1c41991c30c361d2c39b90e9028a447c0ab8153029a243c48b8c6b1a720e746418647220e23ec13881bb127617540968feb95da21847f55055969a3ba459c4c8399063bfc6108fb7819e03da641d17d170126263608a9f14ba2b6c4c48fb70c0e320c5bd4fb795b6297454f8fb719070ebc1878c83142a283c4898c6b185e0cb47f783970732212469281c901be05f415f88a1012621bc480905499070ebc1878e871066187430f8c8311322fac4eb916f0eaa288c4878c6b072e0e644248d2502fa0afc5e0516f861e40844899045065a037c85e5021925648327dbcb7b075e0c3c7db8a15122640827dbcadb14ba43ba4c4cadb14ba2a7c36083af061e0fcc1f883df1f6e181c300860b15fa2dec5c48b6b1bbe03943238fe7122e227450a8d39119a3a1c6d5861f03411b068ba86070c02182c360884b07de0c3c1d78d511d0a29d4661916f142a244c423878d233a377c537898915e546765ba8b4d16722ddc430919c9aa302b45558ac31aa22afa8b7c3af10661cdc3a591c31d0e) (ReplayFast.packedGroup 6 0x1adc3be847f0c5a2dca108c3df07de002c187808f10ba08445a48b5d07962dfc46c83a113aa18043058b01171a2dbc0728ddf0b3a245c65885b708ee435c5d149d590ba31e246cc21110ba0fbc5a483df16ba0f2c5bf837315ca29945338ae3154e0f6c1878b01088611040cc81a705fe01fc29180e518f218043058b8d16de3f9c2ce8dab139a22ec4e88c430b6e377c8ae832f08ee0e2488381c717463cc432389d48797181c63c421187be0fbc187821107420f2c64186010c1623645768b4f169603946ef859d122e32c42db846508ee2d4c3b686f70d69236630083a110ba0f6c71d88d9147628bc52589551bbe167437b86eb121e24ec529868514ad236630586010742209c659882511b231dc4878917196234e457a85a901ca328c6e6893b0d0e47e45c34dcd8ffa16747348db499472cfc5b28373009a44dc1b14c779bbe2bd246cc85d0dee206c2168d40879708441e583df11660e8442e83ef120a353482a88d916aa206437b8b5303a63a7448a8bfd191a11942e248d990ba196c65985970d0610bc40e421187be0fbc18782111906180430588d9147e2af45768b4f169603942ce8c7716a6074c6514c7790ba1db437b88430cd63c6c3fd82a30d6d2366305860110ba0f6c71d88d91b9a294c5178a4b1486074c63b4dcd90ba373478488429b9b21744138c33034e110c1b98b3c91b31bdc46c4da9865e1e2c6464c8387be0fbc4138c82842308441e5c6071e5d084642e865b120a41544a58637108630cc40c81610fc61a0a047c00b0f7e0c3c047821107420f2c5db8da916fe302c5804da9901228146cc8d0513fe310c8588b011c0a3f121e5c3cb1b512fb66ef80e5121e245c6588bed0ffa16747348b8b0bfe2db25f6c93b0b6e1a146e6847717521fc43768b6c8abf125475343cb87420c3c404902713fe310c19683cb01ca2bdc18783a1101227fc621832d079603941ef8aed061e0e8440489ff1886442c1958a051b3227f442b855e949f18ac5668a4e8abf071c3b6902b0742209435b86bb0abe1be423280371966148c7508bed008200ec7f5c4df15053a8605880ab21852fb6187832d01be31ec80690bd12761a4c3478ba487970e8481391cf07be0e84187880913fe310c19581c710ae0f2a459c6370c7618ac5668a4719662d321e5c76d2056209c412855f07962d422afc099012e1ef475043cb87960f243b686bb006e209c7ce8b7284230f7c1f883ef07e61efc187855f154e2b8c5328bb71602202485889ff140a281c4e88c43139634146cc8c031a7238147e28b7f01ca302c108832f07122e8c0e488b317da3cc40e38a6515c62a9c8158bab18821e843238561171a1b2c2ff82350b0e2dba798c7330eb63cc45d84fc594ca2b8c55383df07e20fbc1f986050bf22dbc5c6804d0b0e12ac25388a10126311448682f11fd9161e27084df199e42a22afcda90b0e157a798c79d108e1574394458787be0f6c2c3866f0c562d443158acd10ae111417f8a4f949e3c6a2c3c7bf07de0fc41ef90b10422161a784c66f1e1132b6399875d203d157e42b83df0abe2d3431b882710861ccc3b68cac8abf215c1ed855f0c6e19bc3158acd148e3c262228d7585fe3c6a2afc55f10ae210c4138733195b20244ff8c431a860c3c5c781d30d563cbc19784652341157e42b876d108618dc797408f8016023c2af912e8b5f18ac5cb455f861e157c1d08c0b16020c3c1d08c0b204e16bc57b48b78b2e1a0a2d7c8570cb60c3c1d08c0b07be16bc31d862b16a228bc65945af861e0f7c4138b511012215c3b6865b074227fc621832b038e1aec01b8cb30b2e19e434186450866264a2afc30f0abe409c6058b0115ee215c1878c0b0eda22dc421455f87be0fc41f783f30f7e0c3c1d683ab0422157c5538a6517462c04072880913fe281c4e88c431a720cbc0e488b30c3616ba4eac84718821e144ea8baa97db3f0c883853320ee16da4eac6e30dae1fc435e85990b2e117424b48b381ca41646f88de320ee22ca2d7c3db07be2c04072830f065e07240e38b5d10c62b94533847f20562eac2d788470c8a19e433e8599033236ac5b745af94ca2b8c553830f0f423f0c883907720f2415a23fc86308fe1df22afc7bf07de0fc41ef83ab0422157a23fc1a708fd0846187869903a620244ff8a0513fa350c6218d0518f60cbc8f680df0b5e2fb449f88e512121a2c34282108abf473c65a88570eda210c30d830f0abe22da46cc8570eda210c54c8f1b05fe111433987fa916f18ac57a469785fe11122afcc4313a2039482b408f87be0fbc1ed800b011e298c5708bb716fa2d1c5ad88570c6e17242af8cb30796165c341842f1f6e0d8a2afc8571086157c619408f8016023c671830f116e0f7c1f883f307b60c3c1d683ab0d2e074c40489ff18860cbc06b894b061e310c46c832e8d2f0e8434b86450f7e27545718ae517462c0402a872116de01344048a05140e34146cc8d3923b2225c04988d3121a06841788133064e3e7a4eac8570c6e24144a5865b0cfa35d4421408f811e26368338ae2811f0f7c1f783db0016023c813898d16fe2b145238b39169a2dd442b876d104a27541e48cb31e36165c3418679085e10cc1b08d410fee1b4416b8c738af21ef24eac85710863c6c17f84450ce6264e6c887f6931b0c3c45bc8b7061e20244ff8c43065a))) (q (q (ReplayFast.packedGroup 6 0x35d43fb4721891e467a2c3c8630b32212c3228d510cf111fe2cc88630cb61be4390850908ca00dc248847f176e2dfc072880913fe27442dd884b0c36191433c447f90c61db465988431aea1fea108c211075e20b4005847f07a6218c2c388d713aa1efc46c8ba1075e0f7c1f8830f14ce288c48c8bed1fcd23661d7902714a22a4c567922914ce253246bc8d911ae2bfa641c01b003a011246bcadf14c20ebc1ef83f3061e235c0728ddf121e245c48c8c6b196234e450c8e871066187430f8733201a2db40268dab025e068446688cf118a2fac0bc908091af2b7c5518a61075e0fc41f9830f16fa18142fc8b6d171601346418a15141e244c4ae8c6b185e3fbc1968e050392035c06c8b970c4e17342328da309b6333c8838fc32062383c29285a30d26235a6d1c4a3094e453a641c04d15be29841d783df07e60c3c74388330a6e320c487891718d634e46518dab0262038429b862121d2264414588c502f20e72651c1530342233c4bb862099070ebc4198e871c0a40b246cc3f107e6202446c9057129b20244ff8cf31d0e0ebc4198c43223e0c3c8bc8aab21c923661d7880913fe0c3c6219179181625343028ac3150e433a2c3c58704220ebc4ea8587042220b423f83d31f2e23622c3c58715fe084423f8c83203e20b465183d29907161c10891dd15e1161e0058211105a11fc1e988630cb60ebc1ef83f107e60c3c02a8c83181603946ef8aa315be243c48b891919b234e450c8e870b0e186c30f8b6d172e36ac0cc81a10cfa2334322864d113a2e2c25391649907002c108847f075e0c3c6418b7d1b4628544898fc50659368e41683d310c6196c02a8b7d0e4241545b64c8380160844416847f07a6328c4a6c94d148a320a651c00b10c6196c02a8dd50b0f0ebc0058e871066186c3998ca288ff08441d783df07e2002c3df830f0b0e11fc83c8c0b1bbe368c5ad8ba112323f9c4318bed94321664419873317d941e657f83f107e6202482bc9ff061e0ebc621917914de2aac84a4da3875e0f7c1f9830f181603946ef890f122e24646588a191d0e20cc30e87331b4640361ef8b5b10c62b7c551869909a216642ff86f917161fc42ce87850b6e24ec423845308fa191c4a3910688ff161c10883af08fe27547cbc3af061e302c6ef8919143248547cb447f8b0e403457f821108fe407e1d783f107e60c3c40489ff140a42c48858cf3188624a46cc8e87106645e4196861d0b5a16c449f8ea1216e43c438f839c88ff08441ef83f107e611fc51e8a7f1576425a23fc21107b6002c80f8a15122630bc0e388630cb61be435b8a9908fe1df43168af4a03f002c431865b075e3a1c419861b0e660154651500d8b0e08441d783df07e6002c1878c0b01ca377c5708b5b1232015450c8e871066186c3998ca31b47368c5b6487f892e1af22c3c211075e002c3df887f0b0e2754533c3af07be0fc4187900d0c0a3f9c511917917422b3c5338b648b0f0f7c2c38b5b169a18144a68aec8b0f0ebc2c38aff101228b4555901e8b0f0ebc2c38b7d1586291440489ff19e6310c74388331c0a43922c3c6050bf225345b68b8b20ae161a82cc7a70db1415e48c8a1920ab2b7c53092328b0f013456f8aa314c20ebc1878e05185e3fbc19681c70392035c06c90571d0e2854507895d0b0e2b84531877d0c72415282bc30f075e0cb406b8c2f0392071c7f78adf1546298430d902d10662854507895d20aa161e8158ba90956161a82acc6b15be2a8c5708a6314c2218c1ed875b0efa2ebc0d3844502da1fa409a867f073a1914423879d0e46441c49d85a31c1d40b67f78adf14c225ce29b90e8929b1a641d783f107e61efc1878809216227fc5028cf318863664743883322f2381461787330a6e071c815902d009a253442391d9061e0ebc40489ff18860cb406b8cf31d0e20cc29b861b22f228146cc90b10b9a43142328fc30082137a4a6c04d220a3ff43cb875513ae25344b985851ee540b655f90e890ff08441d783df10fe2aec5ad8a3d1012407e4ff8cf318863a1c419911f21c921fe10883af10fe23644eacaf7204e2bfa46cc00b04220ebc1ef83f10f7e403446c89d51fcf0ebc1878915121e24646828c6b1432282474388330a6e20245308adf16da2e8402681d31c521d4412082452372241c48488f917d6053488a839c93ab0ebc806830f144645e41968b6501ae013490289d491b323647f3861b142a3a1a806cb7d204e2dd27f3c9131a5e288c6e6c809174123662cc8863075e19e432288d9122a24645fe8a191412211c41987850e661fc43768809228e2ea243fc21110fe2bc48ee8afe91b30c3c1d790b290ff084446c8033006e298c523887f0b9d236646c8919141237344078b7c9b9b002c431865b00aa084446c891914323a1c30d83af10661ccc6518a091b9a0ebc48c8a1910663a1c48c8a0910120f7c1f98da31f8b035c9134da3923228244048adf122e34e4000804d0a6e36ac0a981a1119e368c5f54da18b223682798c8291e13261430c4e3b8be615d46c14dcd90122db2651c8630cb6166437c85070d061fec3f886b70aee069417c82ff003607ca46cc00b10c6196c02a8211075e0c3c6179179065a071c06b88d9190648145b1804d13ab2e5c56589d499072df45618b5f14cf01344eac80b13fe33cc87548d990c6196c1ed86f90e42) (ReplayFast.packedGroup 6 0x49c67468dfea4df00dc01a86fb0d7949b64d18631806e00cc318526b8d3e24fa008c017002a004c00889aea33b27d401b8033002e0054009919ca2f30054009801722f242944f75259802e005400986010c16292c4d68a43234311dc8624905802e005400989f50c0e24128bcca3b22f228dc8d0925914c5468651d9179146e0fbc18a8a291442202c4ff89fd1a5e33cc4948bd71092335c692835506a63dc40c0809312024682934c61d1061468618a83ef221200cc00b8015002600d41a1834506ee0e844d38833072e07f48108270a2f3005c00a801322f227a41d783ef062a28a451080271ef2202c4ff8cf3188624a474391091092335c692911f0a6e31c663890e8a2f30ebc1f78315002e005400991790c02181c5258a47135a42b608380e5215945e6430831f062a005c00a801323420df44d38009062a33741d780370066005c00a801322f146861d780370066005c00a8013104646848bcd1790b9627d28d0c31f002e005400991a1004910661a184190689499e227850ca4cb24941ab51b9a372248a931c053025d4966019803524b149861d08f78a4bf00cc01a925d878e0d1292dca95146d49661bc83429cd71e1c3468e6aa4af10540a88410a4ab14b42978e52a4a749442098153029e3902928c15902aa3902927c647178549361d78f78a49708641fc8366a29f00dc01a914ea4930fd47b88848a48f004c00a8017134518c631885cca48b349443a469b99e61a6c41852438b620cba920c7a721091a6e4e8893f0d3616ca91fc83113dd48f640589e8a47708045e05239806200d4919523783a6389a91ac84b1a4a31c28ced19d0b9948ce1808266a45b1804914c8611a45489e80388db03ad489636b92238dba1ebc1134ea38d0a0814710891d1242350c6828d9918061a8c12184e30d8a1ccc16e857d1d4547e60e98a291442009c47591f918514886344868b17c5486e131826705920c1a8f9c1d308ee30a419787fd23e5395e00b801500261bac38289ab1cae269a90bc9810b754856175823ca427005c00a801310c2217451f8025000e1d145e58a57142a1bcc906d097134d467e8cf8024a3f31a243458be0a3ef12ac02680e50b3a245448789171b3233646588d3909c237942da8dab0afa191430d819923bf19fc408867aa183430419751798dee45e452951a1a342002a8eec2eb141946e64b68910a3431bfc3798a53233f001c4d548838b3a03944418c928f8f1f1c122519d8c62268a8ccc6c9020a3fea8cac745004945e600b801500261bac38287031356269c84f8a42a2cb11e42388be0a29f1ccc3a286bb14a5452649d8a0ea28f1a347665143904e268a89ac2ab067d44be2fc85c8993f075464f51158ece1d9403f510f840a1a3c1ab810910dd442e03d80790f0143c61d08344a1df177c76586c8a1d7258427050e5840a041c255804d1222262c4c78d05118624941218131081a0d6286ec7030a11435e25684af17890f3e1e683cf00fd43464928802a19f285441950c58b3a03944c085b6a187166428350bd88ba133a85bca1508a21a8a858c7850fe542be4df86c4a15b0d545fbcbf7123942a63e490a798ca202284cc1ef0d6d425e1dc81d320a93b861f2830d1dc22f2a84ac6870f121a8c840c8671a86278a83cc3bd033a105a5f6c35517da0f8c44e50578a5e43a25f2c83310620ef41dd852f17c94156228891320631a94816c7ff0655407e0c581a888f7149c23d4fe7a3be1a8a776c1ef0ece1d9419f834302ce01fa6e0c3b9066627545f8c1cd17e126f61df875110650d2e3458311127d001e3a286850f1a21244238183137a0d2c3618ee51dda26fc4e289c1005e14cc6a18cf31a722794613883322ee1f243e581590526226444a806b1bf2333c204890d115a25d444e82ed0b06001c01e803b1cf211dc076812f14dd0d2e3c68849137a0f6c42386850e8a01046e085611fce27944f18451138234bc6798c270d4635e46ad8831106611340fc853302b20a4c7cb901f12a612c42e9834aa03f14cc0fc81ab1a5e0f6c4a38e0f08f616841a5c80712822b7c1a58321156e2acc806c36f06c13e5e0208f969fcf1e3442385611b82010442489bd03061a143a291770f9222744b78fe70d462ff450b88310a5e160a7f3c5610a5a160a6e0c78d108e12ac250878d0c8a37048bb8ac713ca11446978ed91586201c56f8fc58bfa17b26e0c64509561e343a28fc50f921f2c6e0857d1af229245fe8a05142e2124403883110661024530861b147a18048b74fc580821e34342874513ca278c2288cf3184e1a8c6bc883110662124149847502b226f47cbcbeb19593706020878d0d0a1d143e487cb0b02134c3518bfd142e21244188833137a32b40ac828f17d526f63c6874505820adc6ad89bd0f95325e1968c970b6935d60c6811a995b1584611c18317812fb61aa82c106ad2f9e2d184a30bbd299e10e837504c5275606c8313065925361dc891308a20ccc19580e101b21ffc18886a50d4e1d3c3a8846b17c1236642f90d691af3e9461145af8d1a2f9a2c3c6af0d62153a23fc863061e166423f858701ca235c0e9832f1232282442586450cf220242d78bb691af218c32d8ba314a6212c42486450f0a19e46e08f1b18661d4a2c3c59910c6196c2c38b7f16fa291c5ba81d3101227fc6a18cad1096212432287850cf2)) (q (ReplayFast.packedGroup 6 0x28ec51f923f004a0bac8bc87cb0f0e276c6b6883313dd45e651d8a3f002e00540098a2b134e48fc01282eb006600d41d08345135e0ee440489ef140a35b475d9178a47f28ec51f8017002a004c01b8033006a1aec399876d13de20244ff8cf310662f2c1d08345146d48c611483689477005c00a8013147626bc9188a5f006e00d435d87330eda49344f75231802e00540098a2b134e28ec4d787bf001128ee4858033006a0dac1a14a2b900e27fc6798a3b1455429630d88309477005c0098015006e00d4769861b0d761ccc41f923e9457005c0098015147626ac51589f3214a26bc9378025100e281475d8a990e02291c5218c0313fe274401b8035135a0394918528b834a19ea937c90b06e21bec91c52318f1a3da44858371006200d4937825d03f21b1485486cb0ffa48c2937c2dd248f1e343e5517994b61e1c3e550a5921600cc01a8df786da0d0a515c01700260054019803514560e841a283a3135d32fe1608848945700dc01a8f6914550ad616082b498b706d40d5832a856b0ad42084a2b901628146018ebb13fe272c62180170026005451d89ab0462242c1a48a290062009c01a8a2b004a3de44f78d6d14b61e1c34690a90f961c9439386c505ba0b8c17481b303f2083412e8c450a4a0db444a89ad1c0a26ba51dc037006a316a515c017002a004c937876d22f1242e5158033002e00540098035251628dc6fb89e9214a297c4858a53068a0e8451d8a3324de1ccc65f91799ef227ba51dc017002600548bc89ab1476081495f51799216294c8528a5f006e00d437186b8a29f398c2ef490b802e00540098df713d2429452f9291147645e451f880b13fa28245eb8887229e104416e890b13a6491c52592c1257a07e495a52478bfe491a962c3190b4224fa960cdf7251628dc8bc8033006a39f295ec031006a1c1c130490ba2f228fc9488017002a004c6fb89e910162824443914f082227fc6a190a525824afc15a92c5257a11d435586a3035608cc342820f05de311448552c5802e00540098df713d2453c96092bf03f245e451f929110162824443841105ba27fc6a190a514be00c401a828d05ca309c5198a570dde0982961c5550b094b068bc8a3f252228ec00b8015002637dc4f4880b1412221c8a784110522104c4fe8bd7140a366495e84750a62138c18a89ad024e0d5295ec017002a004c6fb89e9229e4afc8bc8a3f2522202c504888708264af420852bf9476005c00a80131bee27a440589fd17ae4a4471052bd9452009c95e8beb121200cc01a928b146e0d0c8528df722f20ad4177823107054af68bc8a3f033a28ba8a7d28b21e328dc019803521e1429600b8015002637dc4f490a513de4a2c51b8033006a0d148a79260a57711dc6f787fd0b6d37de00b8013002a491c6fb860113ed37de95d9179147e28ec1f28017002600549458a37006600d41a189ad06f6269c9238817102a28a45108037004e041c32386490c0e182c5238a43009a1ae452984771bee0d641aa81fd04020c64450886f17be45c45f352bba2f228fc6868a3a9bef013448e8921124627446cc8d3912da394c81781312082186c2be81991bed1b7e48f8cf10dbd491e923831514754ad64d692a9820e0d62923d291251628dc8bc8a3f0066005c00a8013006a491c48e8921123e24946a189d1180624d4504880914c60d0c1a2837b0742269c4d6841308220b7c17582e50336067452f92b510ba35344d592b714a61a1495492b99452288401386c90d8a158c5e08beb08f2323435181cb0a6e41dc2d952b7806e00d437b86b8a48f28ec1aa80fd002e005400989ad020e491c4fb52b5a51628dc8bc8a3f147600cc00b8015002600d41a1834506f60e844d38411040a0bac52b8c3d14bd4a2e9458a2ea5670ed419592b1851a1042936d26d13dd4abe8a189eea55b237c0ec52ab8ac21b0a954cf0513e94a9e4998cf31bc1491e6a39246a54b186c33e50bb877210420e7c1cf217540ee1db903aa547202c6968412a543191c25385da9c0f0f747035123945228840138e530d56448c353499590f62654312529f8de6207a94ec47110dd4a6e5148a21248b491442552979c1e32b2945c017002a004c4d18013002a005c8bc8a3f14760c3494589e9252e291c94c882713dd4a661dc8c0aa52f005c00a8013006e00cc4d192958c4e1732948d179147e0f7451d528f8bfa3c12945ca3b061a005c00a8013251e292c083928b10a624140729291110626041968e1b0c8a186c48b89d31a72182c949c12d033219f2948d179074628fa945ca3b251e292c083830d22f228fc00b8015002627bc1dc928b0c0e182c5238a431c3703942ce90c5065a243c48b8cd91a72386a945d179147e004c00a801713de0ee451d928f14960c3401992910c36260494589f4930303944c08df0a52345e451f83b914764a3c5258107061a00dc01985cf148e0394196890f17ae21da947c6011e0a291c0728a3b061a45e451f83a3065a310c946c3e519994a2e90289a2a513005c00a80130e061bc48cf52878c0217c2942c12f1c5e0d5a857c205215d208642f8820a313462441952838e0a48e2940c78918352a865298017002a004c52d873b154149fe3ce889ca4fb333c2c1527b87ee0d540c0884aa4f31d3c81292778a6620c293ac3bf238149ce1fb810306a9391e4058e470bbd) (q (ReplayFast.packedGroup 6 0x27bc3188a4701ca321219ec1050202435a053c3c101c20cca047c01114a6023c19e8905002e005400980a7152a27a44058a051806135438386f5233d2a560088a53002e005400992b72506467a23fc0070049029e047801114a6005c00a8013134e029c0128a9514ea26ba053c017002a004c4d3833d120a029c53184678c162082053c08f0022294c40589ff1886288c92d408f867a24140088a530062005c00a801313de497c4d780a7258227a440589ff140a310c60189ad061e13544d3846703a6023c23f832f0c0a039452344d58022294c4858031002e0054009803509a9029e48280150026005c92f89af067a029c53187030e1249ba053c90510b6203c5038d3913fe004452980150026005c92f89af1216029c1fd81a506c2110c22383a1049e409c4d340a7802e004c00a89ad188627440088a53120a497c4d7833d014e18142ff8a471496167407285b7061e49ac19740a7920a216c00b8013002a26b492f89af067a242c0198c55014e0d8c07e894b148e03948fe9292814f216c48583f9014e16348fe867898ab19146c6890b006e00c4009836306c204742f586530a02029c3338aa18592111a19ecc55067a00445298a43148e11dc00b8015002627a4957880f13fe350c0088017002a004c9638aa098ab005c00a8013067a27a440789ff19e600540098017152a26bc00b80150026268c3188ed3245627ba19ec33d120a004452980150026005c54a89af1486242c43089ad0796291c23b80e518aa26e44dd8cb1123216ec2db861b1002167419789a313ee074c3268601146617b433c92b70ad2132a62ac017002600544d68a95135e242c43083cb148e03940088a5308ee395c0128a5b14664adc4d586851db24afa52dc1d323e61ffc614433d920a0cf45318c550026005400b8905258227bc54a89af0022294c52d89a714ea009252dc017002a004c95b928313560094964881a867b24140088a53121600c400b8015002600d44078a0518060cf451984d584c6087491c81f91356356c012433d806600d49488a43067a0044529880f140a366468289ff1a86241400b80150026074c96d84d5184e1a9452b868725ba276a26ac01114a6074c521890b002e0054009873325be296c39d89ef10b2135452b92e706c60d840fc8225047a0b747c28447030e029a973c90b07f20fec05387ad251113560088a5312161354972c1f906c24b8e1ed92e18f2e212296fc013002e00540088a531486242c96e89ab25be0d840fc84d59e2e135412052df92160fe41fd80a70f52218c94452dd94861e9c36c81f90482013451752db8022294c0e98017002a004c81286a7191a1ccc3438a5713b61e9c80b86d9094207e426c823d25b315f46b5c2dd0fe90cf60088a53002e00540098025067a27d46b5874524d94b5623586890d4d47e6510802706260c445f14d6b802e0054009801114a6009440789ff1a860cf44fa8a95135e074c6218cf30d561a9423584750ffe1a2c195832f24da055400a8013002e2a544d7801114a628a45108027137a37e45f180d9145d0cf60088a53101e27fc67989d11a8624140198017002a004c01a84771ad6409451b925f067a27844f74d6b8022294c23b8017002a004c3a2874913de497c4d781d318521ff42db80df01ce47e2482ca3f002a004c00b8a95135e0e8c1878d6b13d22414523880f13fe310c96a832ca5af0b7420852d581ca28ba68fc0fd1a3d4b4e0088a530afa1664521847723494b2e2508f16a51316443f85259999e1612909c3e71f2d396625284de9b83310c4e88a291442009c2db85bb1002401c29b903b1bf135ae0088a53120a291c51f8017002a004c54a89af1b8227bc429881d1036182c30089ad1486292c07284770b3a16dc4bc897f18562ff46828e57004a396451992b71ad626aa6e0c0150026005c54a89af147e370442e9213004937060088a53002e00540098dc113a6182c94488229b8328fc4828a47002a004c00b8a95135e0ee40088a53145228840138477103a49643008801135a292c07285b712f225fc4c1897d19b2366448c8a15254237845e689bd0c3a187c0358dc112ea128c2c284d8a42700445298017002a004c0038745179a295c50a920da56e4832482d2cb25a200540098017152a26bc2d4801114a6241430389ef2426207a968c60710394b3e1f48bdca597005c009801513d2004c00b8015152a203c93680150026005c4d78a3f13460ee40088a53002e005400989ff19e64b2a966c63113de0ee4965ce291052276a964c01114a6005c00a801310aa001c4f752c79052268a960c85510354afe4f786a30e6a4af641289daa56f242c018803514cf1bcc53352b58b3a177a948c343146d48fe0ba81771095450e0d4868095330b541144011802a004c00b801114c6450c4d7923f15321bfc937c009134d48fe00892b714c545e617583b91e6d450e4858033006a0dbc1a14d6d85d628ee2088a2b906601de6798932802300dc01a8a3b14ae1aec35c86e3145620140198077105a21041a2801080ef005c00a801313de01dc01b80350d761ccc7bc40779476295c01a80370d72005c00a80130dc61aec01983a1068a26bc03b89db1ada0ebc4f74077802a004c00b807500ee1c5c8a1877e9ed307e41b44a3b806e00d47b48017002a004c51589a71012281475d89ff19e6) (ReplayFast.packedGroup 6 0x212420882b910fa0bac5e089df0f4a2fac71a8033002e0054009919c80e7023c4858031146e0dac51f8e59002e0054009836f13d2203c504888710d900d6026902f2586137a019c08f121600c451b836b00ea01cc019803507ae0d1201bc017002a004c047890b006228dc1b789e90022294c40789ff19e60dac51f803713de13563a883bb106500de00b80150026242c0478031146e0db44d3836b147e0dbc4f4801114a6203c50288a3257900c60098017002a00c44fa803709aa49b2318c18d023914163ea867e89ab101c18f833d14ae023c26a8505142a2f2a282c08f067a295c18f840709aa005c00a80131a5e48f40088a53002e0054009920c89ab0044529890b002e005400987330e8a1cec52f89db0f4e1354275c6ef1a1d13563d3890b00ea005c1c2928f0dd6405c36c822506061fd478e84eb1e0900de00b80150026023c48589f306e627a40088a5306e2269c40789ff1886074c4828015002e004c26a89a280630044529808f1216005c00a801301ca00c44f9837306e227a44d381d3101e27fc6218c84806303940088a53063e0cf452b808f006e00c400b80150026101c3188a4b122a310c75d8d0513fe1c6c4d383850a0a290c4e9860b0de214242be859918aa0092318c0e50022294c51480270c62074c519897f13062ff448c832f06661ffc1db89af00221a9c5294a33867a295c0728631080e023c18f8231070a141451985b6948711dc6538a5a8a0b004452981d3002e005400988010b3a0cbc4fb89150a0a2ff48f98a42946700445298631080e023c18f8231070a005c00a801308ee274c30580e50022294c31881d3067a295c203808f063e08c41c280170026005423b89d30de228cc4f188ef006e00c4284857d18aa166452f4c558022294c0e9833d14ae0bac3e7823d152b1e146a445058de200dc01884bf0c061412531c853148f182c40c4a338022294c514802713a2310c197833310020edc2db89af88f22a52318c33d14ae28cc38d89ff140e34e4318471b802e0054009890b011e0dd491e4631946603940088a53006e00c400b8015002627446218c55065e40ec0e6863108f211dc23889d314c61bd44fb84bf0bfe1412318c9d11a86004452985b71b823daa19ec08f0022294c4858017002a004c3188a3f067a08c41ba836d13d226b44d7880713fe281c4e88c431a721c6c52380e5149631541978013002e0054485808f067a0db44d78631147e0dd44f489ad0e36291c0088a530462201c4ff89d1140e34e462180e51496315481d92991a861a145148a21004e073482e8ed31b821a8a769c01114a628a4013847913293156072801114a628a401388010b6e11e423b847123f2222c6fc8053033a04ca531ca291442009c6fc8beb17c62234080926294970ed40ea83328e37005c00a8013134600445298017002a004c485808f067a0dd44f4880713fe33cc1b689af0c624b3451f452b899617da267c0fd06d10cf600b80150026268c7698a4714c6292c2ce801114a6005c00a8013134e18c451f8685011e242c4d684cf06de27a440389ff140a27f46a189d11a0a36646018cd918c614ac38d86c50f0a3c5c08281010f460cf40e58c27048208f4399812505ba0bac62a8e4114be187c96987f710ae27ba78bc01114a618c451f8017002a004c4d3808f1216133c1b789e9100e281468289ad0e3642445318a4b0d0a300c362852b0b3a27f466c8c631412221c5038d3913fe27446a190410c923c5c0ce87a32571424617281d104793c5e5318a4b0022294c00b80150026269c3188a3f14522884013812d0262038c06d8c55082a08f416281cb21ad31560088a531452288401382e505be08e484891228e3714ac5318a4b0b3a00445298017002a004c4d38685100e281460189fd19b2318c5048887140e34e468289ff13a2350c3188a3f040607fc19e90410e36066c0c188a9826208dc20a471b840607fc19e859d0022294c5148a21004e2f0486b897701b639042db8c55025a11e411a819d0c4a459c613433d94522884013833c8a57298c525859d0022294c00b80150026269c3428807140a300c4fe8cd918c627fc6a18a071452288401385df1e2e1b0c082810104063fec5e084711152259c351852b0e36143a62ac01114a616742db84710d0a28a45108027025e04cc0828101033a3fec120824303a20b7c95c44cf802e004c00a89ad14c6292c4d38631147e023c0088a53135e0e140728c5512b6450c4e9860b099d450e25590f188ee4502267c631147e005c00a8013134e26bc4d680e518aa278c4ad808f070a298c52586bf21e2009417584cf0afa3e463c687ce899f01cc01b8031002e14242808813099e3e440519142a1e300dc01892d321b941f62cc90dc9da7189c7694f699a8630a276ccf690d8931560088a5303a6350c6218e79191a0ccc1978297076e3152531c90b0ba2005c00a8013134e18c451f808f14c628dc1b789e9135a201c50488871cb20f7c75b84130f46066c94d4a638022294c3188a3f1426310c4ff880f14c64a3c5238a291442009c83e4e59874643c272bc04d1cb131560088a531452009c29a8a9588e247e46fc4631802e00540098631134524160088a2314a518c600b80150026023c485837313d20dac4d789ad0022294c1b889a703a6201c4ff8c431446135600b80150026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x128c0ab90db155a041c0928ab909c614bc36e81f9043a2ac41e58240911331bc4bd8ad5101627f466c88891d92211c3c28acd2172174404c8d9589921b5a566cac50b3a3d542ed48899c7a2b940dd880b13fe33cc4e88a69017202dc0548a270c3620c441a8733052e2224425884702fe1e1416287f515ba1e4c74a874b17822b149288bea911338f457281bb101627f44ff8cf30c3620c43998acd19b217643138ac51d4a119435a44d38b3a16dc0728aac8377134c56281bb12f6201c2ce8097012a02644ff89fd13a233cc66c85dd1d923c0430d8ec70c5616cc57284651b2620c2269ce95037625ec56a8ec91d7a3d5c2f041bb8376134c5628e950b89134e4bd8ad51b2a1b8c56e86e9156231bc5608a690152025c04a8a270132167440389ff140a27f44e88cf31d7633642ee85df214219247648f010c3618ac6af8ae508e6134c41a8831052e49445f58fc7178106ee23291cb03762b146af88070c3627f476488888377472c74a8ec90375472e04b8095013216745628f012396189c76451cb92f62b546ca8095012e026478086e31deb2b746d1ce451da13656637897b15aa025c04a80991d8e3b24403884713fa33642f085dd20821ff42d28f01158a365455886ef1de936564bd88071d8e3b2442589ff1a8617145608ad114d202a451384650d4e072c6d14c6f92f62b5453480b90166289c2688c6f15a23b1c76491cb0dea1bb44038ab115ba27fc4fe8d4319b236542f085dd108e12843fe85a50b461e4c28084b308ca254c35381cb1c1d36564bd8c6f2396201c4ff8d43155a03f456a8ec71d922b4405c80b3020e04140808ab91b2a4b242804d958da63652964c6ed15ba391456c8465108e29a40548a270f2a1e4c5e0907f0d461d144128ae4a39725ec6378ec71d922b4456a8a69017202dc05980a9144e141c28484a108ca202c4ff89fd1a8633642ed85e10ffa16942d180fd108e212c3c283db058a05fc5568fa315720da410e8ab10d461a9c39981cb0fea383c56e879317813b2605c80b50c8a19ea637c97b15aa02e405986e718de141c2848ac50942119475e8ea58b3a02e405a85db0c8a19ec30d8d5e92f702e405992e7100e28144fe8c0319b24b247528ac112f62b142ce85db0942141c37c8d7b15b93a9666c8a69017202dc0548a27095637942f091cb0ffa16942d187850f1a1e5c3d0884b0d922b7456c817f0eb63fec75287f492f71afc2e88ec90df2124c56e897b0f1a472a973c80713fa30ac04a809701323c0405a8645017219ec3138ac50b3a18ac572861b0c8e192453480a9144e201c6af89ff08ca2744679897b0b6a20c441a81550a6a0a5c5f58bc10f4632fc36552c995a24b2432d52df904e3c0296ece950b914b6e35387ff065d4b2640392c9157a38f457292db13fe33cc30d8d06a5b74b2455e80b9016a19ec969c6451d094b3628390bd0a114b2642d886315ca001c56e52bf812623a410652bd86d60d0295cc3010fe537460e98dd114254ade382929b86ea206a94cc7350e494a5e1b28a9906c54a4e0b48dbd2523008407c512d87ba0c54506912d072d4a0e1a1833f02ce4a0a947c343067e1adc35c81670a964a0e156807ea3930adc8e4526f8de623fa936c831106a1d2c1d98df8a33330ac66c91cb0bb617843d087fd0b4616948cc51cb985633648e5526b86f60152931c2d9080a028c3dc525f8bfa171292dc54d02d601fa91ec619030a056c0a152398f5a194c2bd520d85921fd28fec451122640b435351f984da1caa8f9c5990c0a19e28d8c4a109562cec2fc85eca33f1bbc8cec21b0db138ae3a78e2aa2cf217c17f8440a2472ae400d8019003a27c288ac85906021fea836c627225d41ae4248d25247e0ae45e042b393fe28246798929110e20d48848833072e0e646928413082214dc5f582b302e22f0282ec59910c61a0a81bc02f005a1aaa4ecc06b13b21d527cec19102353e4e4048c0d1c3936161f78bcf06a61e146c249ad955a006c00e801913593dd618683529ed7064408e4f1d8f0e2cb278dcf1706a60d54102810715f13c5e8d88b849e2b13dc6de48d785d22f72008c01111ad0f3e00883ce98ff004463f4c838022320a3bcc0110ef13c1600891149ddb00447764ed3802241aa72cc011206d3706008906c9ae300447ce409d8022027204dc011013501160088044813f004404f40478022011a663c0111f250126008804894d700445354641802219023bec0110ef932ce0088f1a994f00447ba4c8580223c52619c011186531560088cb2983f004460f407f802201fa3b5c0110ed5308e5ea8f8c97e3152c24c4a5f8a7a147252bc2a5060d294e0af8142947f1e143704a3785020aba519c29d04f527e600889f8945f05842224a29861a331a510c557184527e63c2878d14d626aa4d7c341068a0dec0fa49a788f211c45f8490b8ffe030442388490d861b1422681b505824a5a482c7a70db521b62cc86ed0a050cf661389f906791c6e0bb812c8797074419ec1cb17c1023e0e68311065d01d61b8836680e7041c09640378e06291a019c60b1f7500c60728a42804f04641b140178e0a208a00ac8610795004e6b88c2e802328bc047890b006228dc1b58a3f00e606740cd8e59006e005c00a801306de27a40088a5306da269c4078a09110e27fc6a1833d1452288401383df1a4a) (ReplayFast.packedGroup 6 0x18342688aad0b3a38f4572880b13fa336484e8ecf10ca2af41598a09110e114c30e861f14d202e405b80a9144e251c5f583bb1ef24bd414887510e8610445688ad907ce1be46be88a10fea2b543c292e8a5df039419952e98ffe281460189ff13a216745348a270d861b1425681b508fa21bc06085b69d9f27f466c8a051d7627fc67988051c7a2b94229861d0c3e01b42ce8aad0ba216a453480a9144e218c56e81bb19d218342688ecf0f2a42745e0889d17d625bc3a6927d10660a3c3e8509d820a19242ee4ecf940a3aec4ff8cf31c7a2b9442386491d863b263a68833051e1f2a761ca051d7629a40548a2700d62fac4ba8bc124fa47243e74ebd86e23cca745c565213933a666c8ce8856738f4572880b08a6187c1594e1f94d202a41f383e917810ace53480a9144e0ea41ef82b29b5f07a41a244539c7a2b942298add10ba218c5708abd1b2720344ff8cd199e6341a5f9ca690152426c5e0890387ce1e8c424445388a633445608bf3100e2b8437e86f115a2240c56a4bf380da167405c80b3100e2b84038860b1d921424283846509422fca668c453012a025c04c8f0100da16745568e3d15ca201c6d68ae115a2218455e87c725ee20c450a897d11e216cc6f88465156a1ae40f781c7156220460268cd08f8f01c440886e51d923a2a229c06d0b3a2ab42e88e3d15ca16a40548a2713fe28144e88cf31a0a366460185b50b6637c441a883101c6119429a8ab5052e1ccc3a2806b15a2253c35d86b5038e07bc558845309a21f1c2558ad50dca2b8430681ba8f8f01343e384e088a72b44560847d0dce114c2268ec280db02e405a8097012a02645648daf00da2b843008ebc80df11946c9406d955a01b40378ad09c173b3c780406f9592025c04a809918de36bc5648e3d15ca02e405a8097012a026433d85ff1582203c4ff8d4313a233cc0378f011c7a2b9439d8ed080df11dc6f792bb106620c435586890d1618741498e1e80db36bc56480b9016a025c04a809925de382c560806d10c62b7471e8ae51016281475d89ff19e6025404b80991e0229a40548a2725ee3de441881590c3a20a456c83b10f1239145f5884925ba441a036caad00da025404b80991e022af44058a071a7229a4054882915b20f7c75b879f0f3a212c974887480db36bc56480b9016a025c04a809925e238f45728097012a01bc036809925e63c0497b8add10c60f5a97bc7371da14bce1d092f2a5eb1ccc979ce3d1ef22b92705cdaf159202e405a8e0aa5e331bc33f52ef8bfe3af2976c3a910654bae1dd8410a5d306040bb812d0262035c072804d156a2ac40f78344a5cf20a478052dd8aae15943e452c98f123ada5dcc6e9177147fe3468fdca3971b8436b82530e29461604b809501323c02889c68b03ad424636186cb0d2208327abc8cd033d3b3e05c80b50cf619340dd8ac89d7b31bc33d4ea58e6a389a700c343019e32126c3cc0b01ca361a6fec291082137761b4825306c5363e39d86a498df19347804bf58e8a37725e1c73717e92b3607e90f692f716747ee490390a6001c57248898c8a33646f245d788ee3772269c3152145103649f834d923a2fea0ddcc6f1582203c4ff8a0713a225b40dd91851d92240c20641bb911206ec4bd8ad5069a1ba4558880f140a366468285d70dc62b746378ac114d202a404b8095144e026426980d7017a2ab4082804d12062f0c5668c451b1e21bc87d81fb01c2039444e8fed158a0b9c74a85cf1bf211942c0902e959b134c5668903955a22244bd8ad5069a203c4ff8cf313a2175c55c86e3012e025404c88051d923c0430d8e950cb618ac5628ae510ca37c441a8ab507420dac6fe44d3901e27f44ff89d109a622240dd897b15aa0d343748ab1101e281468289ff1886175c3718add0d3231bc5608a69012e025451380991c8a2b346c790fb1b1621bc48185a5018e24ea6c7cc45157203f45348a27155a0404026886f03f63fb41758d8f157907ee17081fb0485362e1889112959b31bc560897b15aa22241a686e315ba2f0c3748ab1037629a4054880f140a34145568105009a22843ca82e1109a0b0412145d79c0206ea269cec9081b186c74a8e4115890d360dd8e0103760d342eb85a30b4a20043fe897b15aa2224568880713fa3b1c7648c6f13fe350c56089d1140a34146cc8cd909a62b144258847058a05fc6218097012a026455c840d21f62b342ac879309b22b7423286ef0b8e2ac406b8ece959b29a40548a271782383c0e686a708ca023c06b85c6869b25ec56a8ad1100e27f47638ec918de27fc56081bb19b2212c42382c50f0a05fc6218a690152025c04a8a2701324a842ed8bc111421284251834d1572103437090fb043a0d2c558886f03a602f4189832e869b29a45138109069a47fa206c97b15aa2b4440389fd1d8e3b2463789ff158206ec4e88a051a0a366466c84d3158a212c1ed8a071a7203f41b48cdb03f2087455e8ab1155a4b74026824301ae103409944d381fa167423b92a10b6616dc2698157156a2ab40838105024a2ae4271852f14d202a4513884b108e0f6c162836919b62f040fc821d157a2fac8488ab0911331bc560897b15aa06ec40589fd19b228146cc8d0513fe27442e8809911122b447638ec9159a2b1442387850dae362c2644acd94d202a4513859d08ee176c2d985b70942)) (q (ReplayFast.packedGroup 6 0x4c0e036801b003a00644f753018322304a97fc2d71cb1425e08c85f09cb301b472c5095a12e2c4a6c2c3151b09084618f8210801308c40044c9f8e6a4252441c30d11052aa638b8aa88f6f1cfc64f47b58f6a02943db4211846208422ebc6850bad0f2e01683ca934f00b44d350d78082435a005c31f00153fee01f8ffa9ffb29547fe52998d0e4a622afc76f0abd22163468884a33f1ebc8cf4a2181622882656c0411959492e1b8924aa0e717e44a5447b889e11ea519c2cf20e502562b78094838307045194d7581a635d297ec06d0036006400e89aaa5f701b400d8019003a27ca6d2cda525f118c60698630a5f301b400c801d003629aa6a7c06d1a9d396600d8e58a5ef230c4c152f583f20dac4608360a5e70fbc71052f1803e07a464252e981b20cba91dc1bf0db9487e00f80f6a30b3214700801f252d44760108142a17b1bdc62b4fb397d6288277ac3af23113bc61d491dc9dbf0ddc19f4ed185260a3c11e4ecf875e20ca763c30d1d8749944e34ea58472138a74bc1d3204a3a563c58e9c9ca307040fa4e3d83ea0d12705c5bb1b47035c1a34d8d842a0d8244fc3dd113d2fce6a18c4320612b962098417056e0bba570c74510612b7600f81bf19092b56186835695a3040c0984ac98d1606ac3524ac580461322560c6871d492af63d18849058202da55cc29317b92ad64ff86851a861a8a558c30d17f52ab669180f694d3008407b4a27a1ba42f428348d788f2357a05cc291052e105a05bc6850d8902a639d86871c521a941d081c7067d02660df81f4812f1d246fc409588c2132a036c09915c2025471e8ae5075201b40548a2707be025a05ac1530825026604a83df016a235c05c806d158a181c665867a812f4a8c7bc880b155a06744ff8a0919e6221c68384110a6e0a448744095816e2af44308ae111ae01b45628097012a02645348ac90bf2382a534c0b7157a218c56e8097012a02647808a691de22122534c095012e026405b8abd15623c04324864710c22b844318807140a3aec4ff8cf31c7a2b9456e8a690152289c1f891c3113a49b488e815925ee20ca558cabd012e025404c8f01016e218c77a465b803e050a05bc8d700da2b1471e8ae5017202dc05a865b0cfe181c3228ae115622b7455a8abd100e27fc679884710961e141ed87f7088a278639989e0956b02e405a88d725a619fa558c0b9016a235c33f91850c8a368a485c04d1c95235e0368e95158922a6425817f0bb91f1e1de84538c3e20d2171c61d08e616ca159c2e311ad06ee3a682e90f9502ce2ce8d5e80e31ad435d82590e2501be372881a80db02cc32d806d0b3a174471e8ae50b5229a405c80b7016a02a451381bb15ba01bc33f86451096211c3c287f70ff21ccc038860d05661bb438386f913fe27f456a8ab115a2350c6798ce92206487c418407180da2ab453480a9144e182c37b87050dd62b045688ab115aa450c255919912b101be2d480b30cb601b42e880710c1a06ec56e859d1c7a2b9403782b3900e2b82037c61b14d202e405b80a9144e27fc50289d119e6300c2da85b3106201bc3998ad50ff61fdc74b8785121624fa0ddce3d15ca01b4059865b0b3a2ab42e885a9017202d40548a2703762b84306880713fe27f44e88cf319b242743e38ab508a62af41598e850c8a19fc30d806f106220d456a874b077a2fac5f947c7955a01b42ce8e3d15ca06ec570880713fa336484e8ce913fe33cc4e880b314d202e405a80a9144e37c493a861b0c3e18745f5867f178219143ca884688a72ab4036859d1c7a2b940dd8ae1100e27f466c909d19d227fc67989d10b5202cc32d85d10c1a134405c80b508a6191433f861b00de20c441a8ad50e960a5c928878d1d85114e66c80b7016a212c64983db15720dac223406f8d7e186c76388310b661b9c03741bb8f7e01b4059865b155a02e405b80b500e2182c33f8ac10c8a35ec56a92d3157a06ec1bc8d8d088d06ee2ce80b7016a025c04a809921f606ec55c810719260c344c78e1b124a0e8476f8bfa8377026404b809521f6394400540b380da16745568e3d15ca114c30f861d03762b84430885d157a2b740598ab917ee2ad41d483e5020e29a40548a27115233cc41987330e8a1d345688beb0f8e426455882eb082224d4498891f19e233a41ac909d247522a61f2810711762474499898706b2104464985df2142212415a82e90f1a22a25fbc0e507720c345fb8e48816706ec57080b315aa3944768885d1d9d3b460dd8ae110ba2b744308abd01662b547288ab105d638f45728aad012a025c04c8f0106de0ea47688ad10e8a3bc479b4ed19c7a2b94372881f0c162b0402692f71e6e20cc3c28a150db223c47d940b39c7a2b940dd8ae110c22af442e8add012a025c04c8f010f1a001c56880b315620bac76883a91e6d3b4697b8ae49d9f025c04a809917db002c87d40b380da2ab471e8ae5016e02cc04b809501320dd437f891b04ce099430581c703de07e456090fb095603941dc86cb185a0cca454c0a914d2289c6fc8bed062e22644748beb1f2e2f041ac819b1152083a70fc5830fa135f63ca8ad987ea21220ddc06d101627f42ce8ce903750ace1dd874d1ef106ee0368aad10163b3c55e89fd19b2025404b80991e02167453480a9213a06ec70f8bc110921e7c76841bb8b52201403685d10376) (ReplayFast.packedGroup 6 0x512c64a90d3a1a62ebaa25cb9d0f2e2e6aa24ca8d174e2eb45cf8b89288a4c728a3cb89174e2eb4a228797228d511e5d38f4b175951165d384ab16d5510e5ce8f4b173551067308b9d0d1a2e6aa1fcbfd140a201c8888baea87b1a1c64a543b976a39145d8543997062e2470e8b86a86f50dc5db5435a86a2cc2a1bcbb517623e4c5d15435965e2cb47c98b28a86713cca18c543092d50be14790e8a85b189c8f986050b32218c902942ba6a219ea23fc47f135150a62cd867b0a3e48f25eac4ab0b3a1364633894287b301ec03e83d887db2f5405b43eb87d60fb45e054278e6e1e1c34686c30e4e272c4df479b84061e6c36248b790c622daa12c5430a921a0a984c68d2611508e3a28e26a8430fe4223541f86021bbc13248b191621732a0ec7a90f564c32994c1e12651506e6ea8bcca8331814a065417863a24eaa0ac1e31839504e0f58346a8231ba436c53b3897e4ecaa07c73722f15036373935aa1033acc39a9080a8170d7c3705409875e3b3ca03d21d0731501606b912ea8070ebc7b35401921a2b929ffc5cb150203da9fec6610cba17129fdc4c500914fe61dc8412a7ef0e141b253f5a5fe1b729f9c6e90db94fc608c83fb06d14f7e26383fb07f24f7a9f7c4c50dc14fb61b88caaa7d308741b886ef27d14fae08b85f0a26f44dc1b453e9a6023af29f3c2cb0fed4f967e486b11c0142260ce9088a7c70bec13e53e187f6353c1b583f9261a0d929efc01b27994f763d987b126194f6e0e393b6a7b31fe43f882a706054f5e46f8894a7ab23a47f653d386da3cca9e8c737279f0bac79b53cd898a131c00c8048a797058c0d453c9803a006400d89f6a78f089476985f6a78b05a407c52c389be4b0c27153c384ca098c1518306a60f0db498353c1a78205a49af80f8a7834eec07c93bf80fe12542e253bb80f605849dd53bd87ae01ec0b1816b2777166c33d53b9990a03e403c81f49a7701344078d3b025d4ede0268c4aa76b1b641128da4860b0a8c18253b38dea1b6a9d8c56909914ebe1a18341143e161c9a153ad83e24a0c35d53ab8b3a3b529d4c2c9060949fe3cf927e9d03495474051158dde44528ffc79723fd4e9e2ce8e46a74b1fb43f082aea6870f141e1807e84670ee415a841106564acc119820f2686076288dc3b9126a285485d841317963784148906b02a6446a952c3b9126a28542098de103324a92781c85f1e054e8e1ba8054a7431c243048375103d4e7e1b69282a03f1a0c80f8678a73b0854023539b8f16288a14fc29f04f94e661128360a72f0e7c1cd831b063a0ecc1d88be09a07284c3428d029fa31b647e886dca72b218440e5393961a084459253918ffe0e5a8a6c3dd229909e613c801aa71f1a345dd538d84460854389538b8fd619f29c4c79717094e1e18681bca70b1b9c6d2538387060cfa4eec8491a4a27726fec2971bf94ac614992b0a4b70c5c0fe89b280db01b492d526b80da49aa941c06d25054a3e036928e802301b400843cf80da0f3a63fc06d18fd320e0368c828ef301b43bc4f0580da3c12776c06d1dd93b4e0368ed29b8301b46e04d7180da35c200dc06d003500660368018803b01b400e477d80da1df2653c06d194d36ee0368dba986701b46194c5580da3152612c06d1849307e0368c1e80ab01b402a405780da015a609c06d182501fe036807e8ed701b43b553818b3a2eea9bfc59f0b4230029bec6ed0f5a12f436d537b95362a7c549875b0e614de603686330c5e01fa6c7c6871b1d4dde15481f6a6eb0aac1a250e180da007487053738aea15e471253718e76175a320c06d0c821dfa9b7c06d03de426435c854b25054db66158bd71c721ffc1ab45458cfa1a042a2859aa29b4534404536b90ba3c0a9b4c07725d914163e98504a1c701b400e90e2a60301b41b286dd26021b629b3c5f126cb033c08d536385ae089a9b0c5c90b9a181424c535f80da18d431c807ea6bb007c61c836f019e287a13dc2d104f54d6e0368493217e1ad435c8a810a9a0aac03f401786fa217c00b4ecb9d96178209bc56f08c2147206ec6f30db103365f58e0f01ba04dc0664c538dea314a9acc11706d14d5e0f18f9aa6ab008408e53538cfa19fc2ff859aa61f063498747e78cfa1f9c33d5239898e164491c535182c206a29a7c73716594d3637186d8a6971b9c36c534982c219ea9a3c79716594c6e0ca931aa68b218c95c534391c6236a174c3bb05d210429a0c58108ea13628a6ca09110e27f45eb89ff125233cc1d483151a0e4bb48e18e2107320e5c29b814d0e6e37e415a81b322994cfe38387faa67b1a1c5dd533b85fe112299cc1950cfd32ce03687f30fe20bfc2cb8cb318aa210a99bc11501354cd6399857d0fe1289e513825b80da096c02a4eb187de0c547584dad8b3a36b2999c1a50cf94cc60038b2ea65f0a6c181532d80da199c0d38ca70fed4cae10c8dc2a653085c13153278c0217b2992c4771dc94c8e1ed8446a643089436c41b9837209c22f1c649109605fc2f1531f89564c763cb8ee4a637193c87d5319844a0dcc1b04aa58d0e2a9298bc06d0e06166430588210cf20df402a90dd0a0e11746d9531588ee4c4e2558ee4a6230c5458e5149a29220c2544ca8916094c3e0698142a61b01b400c8c82a6171a143514f1d965e3c745955309a1463a0a983c21906c14c165098c8122b1))) (q (q (ReplayFast.packedGroup 6 0x4dee20080a526f621942cd867ea6f7100416a83fd0df645bc9fb4e3d8dc20ff434c83db0bda17dc1ad805704ba180463ec7130f7e31f45bf8b5d176e2c04599830f0746302a63ed451100e27fc5028d2f188636646018ea110924d1c71e8f3118fa446a798cb5725c22d5271ec04126f6221454b44fb904e13ec7989373295e530471e948f07f23cc400a94c9299613dc38a91ab0c3245bc9f6870aa9973cc4a5989850ace10aaa64c5f92975531e22889c10d465182a59d4b30c31531676086e0a68f4d1c59554c19e62530471ece3d08094c7e39d931ea9871e5c42754c187b6332c27d94af002a0fe44318f3107b611948f991ab00ae5304388830106e22124a268785038e1fdc12e85911cb1530643194c10cfe48f421380190f5a5242a60c7db0b224be2a5fc36b143d52f639d8f78a97717c42f6930d2973045c2608048a96f13a4a3454b59dea2cbaa59d4870b9152c65ab879716a952be79884011c7b523c71e54a98dda52ba798c0a31e6138f627d80a501420b6416a89850c32521c2e484f71c7a181ca5454afa8d21b826e6c37706820d0c1d081c7151a528450a84511a5e1aac6e654a98e161b842fc946988ba1322a29ceff102e5162a1bca05142e201c9768b5a9c7b13ec05094870b9213dc16582d505b216a41ed84651c7a181c2fc949110c6150c33b8499004211740a186e1028a057c3888c61286d46964dc8bfd18ce28144068b6d171646945d45437a882514440389ff140a350c6798d9918063a84a30944d0d4600b414a945515521d3c59690e91d0d38f627d80a1290e172427b82d505b24dcc1ed846507fa181c2fc8e3d28a61174a1b5453814a1324a1bc6e128a2201c4ff8d2f1a86514ca2a543597621e5c5d54e3d8142521c2e485f90c0e13dc71e802108ba0474370834f0e2138f60509487013a4d8409f807d293638f254cd435061e50dc546940894e300640124615840a16ba27dc4fb294652341ea937328d2063c30a94a509ee29c42bd86150bda063c200840515321ed436894ad28b345bc1b24a71803a0064538849c9533100420286ed0e0e2a64a2c857b0fb219e2a2cd30d0f7a51641b2546987aa51a29d5c4ab2755526642c87f6a90f0344a434e6b862a16747355467861e50228b7c0d3023913ee05083db09f6519c66594a307aa1864a5284f722dd519e1fe82d529460f541ed946709ee332ca4c4e1797462ec470b8bb4a9432a3441954998c3219e433d8813247a034c1b2546781420f541ed946689f7523416a82d90dc20b2ca51846529421c2c38684f709f652a4a4c81c704ba52b621284230d0552ae0038bb2a953209c1ed8ccb10ca19e2a50d48d05aa0b6437082cb0142528c1ed94a12922119441383d5294e1c1ca33d4a528cd529ea28880913fe350c62188492896518c5998b5d14262c6aa52c49b093e008453854a1a91e5282a51c4f50a86127aa50d4a107fa528ca4682d505b21b8405083d50c325294383837709360d040109486a94b11941ed94512946510416c871109ea516419f944f038e3252a51c2cb05b24d0c20f85430fed528616a882701420f549b983db07f2528403d807d2936519c71ec143261e03441a78e3ca9430f5424e849f004213dc27a8ccb293f48f433d549d9c020d92a4dc07b00fa0f5aa46c4e908ba126a9f1cb5307722ca29b9d3731e62006c1688d4f27c61ac40e245e58bca1322a35cb6f17622eac5c68c2317693cc60ca818f1e614f8e41480a127c64dcc00f898528d613dca47948ca9330f6ca26548da91a1862a35d373130a0284011801f28d61262a49ca8d29262e8aa4bcb9f167e40545ce5495951a1aac41983af1651524e5d88735176951c69708b9ca7c74dcca3886b127c620a44c25471804612741ea946d28e1524643187f6a91f0f6c66553e3a7c651b60ca818f0c314f8e00d8d4f05a207129b9d46d27c613dc274849301460294202937308015236a4385c8a6e7028c00f85c9290e4dcc32785ed291e0054a46870ca91f007c10a8371023a0d92a46c86323e5522ea3e80f503ca01fa9b9ce2526e615cc30c548782ba050a9f1d46d290e1ac432788290146029420294890802007c9f18015271b015c9c653e3814a028c200859110c619fc91e84270ae61fda9c6c713271a0dc40e293e304b9522605280a3003e20a411181c526e609f403c81430c3215bc2b98e24a90f028c011801f07b6126403d853d0286519aa41cba329062ed2a42c30f1861520e70e8bb09d2f0ebc74b548196562c945968f8d164151b605280a3004651b428985670ae2125c27b8401085719e4215867aa8ff1a34362547596f616745c4547396f21a345bb546da8da028c052840528e6193ca3a547da68651ee1b5833ea8eb51d40518023003e20a430c87b5028601ec24b84e909ea15eaa3cc023003e18640a1807b092e51de27b84e90bd951d635880a5004620a43738223092e071403e827ca8e751b401186f9092e028ca38c01f28d551be5d88f4b175551b605183d5003e008c24e946b80f6050ca34c3db28cf332c30c546588a22704a309463a8825172a30cb9d17062e6c5b2945f89562212a2ec6a71552516e59681d31629516621284210fed515e39d9236a8ab2ec49708baaa8a72124a26944b005a2aa456b8a9b16ae446c5965451975e4b845d4544fa8962122a26d4411092) (ReplayFast.packedGroup 6 0x2ea4598859d1ca61a341878fdea7cf4f9c1ed85f7032210047608752a9ff2df457f8b3101ca0c3c90b54fd804617b451bc3db28a23754a7d88350742532c17f83f9146d53d61ed945101f253d2a7dcb7f01662e32a7cd2e116ed53d61a2880913fe33cc72e9454a9d705a4a7540fb883e189c07d440581461012a40d481165d10965d88b6f171a2eac7c68bb481f70b44358841f0a9236f478a918f09d213d437387010df2209c2a480fb07fa17b42128e6b17db4d0c19f44258846109434040fb8a922fb40b494f528fa03eaa7ac8650d0206249a84bed8f6a18b4a7a83f907f62fb2a7bc00b16453c7683a880713fe21246798e871e392fb630884190af62fb2a7ac8650d0206240d454eb82d60d12a07cb1917662cc4a078b5aa9cb0ea45a642d190520b42a65c3af07522c7aa56cb4917562edc6698b1aa957341c5a954998bda13dc2a4849f0b7a17b29f3c2d927cd0b4620f862705a151369a18340880b029420249aba89a32d4a4989aaa89b2e845db8bf517650b4641382d0a6f7215463c51ff85fe526271ecb7501662e824fbc9b917fa32c450282d5900e2df47298b8a85a30f6c6658465083e15241ea948d294636cc24f84f70c360b4416a87030e121bc43da8e3d0af62e8c5d88bb51636007464f818916ba218434042d58bda186c62d802307b60b54a4989f70dea21243c2857b0dc20074113818907f6219434042d587b61bb4760857b003a51041ed945113ee0b541fd944f1f421cec5bc8b871c2f0c549c042d587b620244ff8cf3106a2124789873b28950b4620f8549093e5234232861b05b20b54370944105a21c0c3848e3d17462ec45da8e17163626c464f8c2b16ba0fe4a734e3da9260f6c4fbd44113ed0b4620f8549093e13dca4685ed08ca186c1688c5b96fe2e340598bb693ef20c450a84510d46513a168c41f0a920b64a4682d50dc20b2c168846507b6514430d944d038e18b403f8e91055d26ae6a18cf31062385a20fc829083d13ee5d08bb729562ea2215c9f513ee276c4e991ff135508ce62d8232883f209c71e937b09f610ac2498495083e1bdc00a8405014a166c3038861295a207220fc3db1996107a9b9cbaf176e2ecca018b30883f13ec3588e3d085612549b9848d26f65394a658405013a124c052859b130a0b2c1688619027e01fc157841d083e19faa65c3db19961ac424a801107b6532ca289075100e27fc697884919e63c7498d8ba50f1a2eb2a65c6b1092a00441fc848d26f60f6c374946b013e532c2e094ef026a186406a85730ade502aa72c4fb085638f435883db0dc6539466594ea9cff4d0c73f54eba6f61014052898507b652cc30c85c1026a106461854e587b6332ca72401186d6004419f54e589f61b8c37d842b092638f49bd86b107b61194a7594e528b131a65d78b6d17522c645c58aff0d1a1e5c2558c68a8b3514440389ff140a34bc6798d9910924d1ca2992e126362eaaa29cb69162a2e945c3945315f54c6e18783af20423b3a215ce3d09f61ac421594590dee1b9437f86fd291e4c6aa68d4750b3a5342a73cbb116922eac7718b1aa6374dec20280a51b06261430c948708324c6c735c00b164a2cbc58e8b2d16462c0c7358b2aa8b313ec71e842b291e51628ffc59d23fd51669bd8405014a261435883db0c32521c20c94f3130a186409a8c31a8a220244ff892910924d1c1878c3128a94c6e6ba85f6885738f41fc937b09f61ac49b9842b0dee1b9437f86fd29e2516498d94e386e64612a2cc6e50dfe08a41b986fd0c325164a73860129714c6e005931aa8d71ee497c442ba91e38f41fc937b09f61ac41ed94e529c653cca7a94f70c3204d4215870128a253b4a35442b8e2613dc27a842aa9ef26142b394f109ee10aaa7ac6f910c63e1c2a18591003a125aa79c6e30dce1ba4a788619026a53bea6b94091092201c4ff8929290a422aa71c4fb0d624dec71e937329ca0fe41ed94e329d651dca7781350c3253c629e845f092d53be83a94eda9da201ca0454b98be252e42f65409975e2ecc598830f0e6e5022a76c9ff109224a4a428f1ca9d713ec9bd8e3d26e60fe437c86fb29ce1644431867f084e069c2119491252e15cca74d30f0c31539e9868d830bed5396a3e836b0a7a0d0ca438618a9c74dec1ed93cd298b17dc1af94c4a9c3201ca6fc00b16613c5e59d8f17161953769a18344a9b72cc41878398a9b303cc07883d3055e01faa6bc00b166553560058b24a9a73a145a654d18e6e2e1a71ed48f1c79514e25591409c7b4dec20080a5130a4dcc16582d105aa0b641fe84fb0d620f6c2328619104e521c71e85c90b521234249849528a6027409f807f05060abc83694b70dc25144a2a94cf8742203c7bc89ff140a281c5048cf31b3234e44438e5d1d4214dca6690e902a6104c79854cd800228b2a36cb4f16962d547c68b58a6f7028c4c2946c9c7b0ff427d86b126e60f6c20080a505b20b544c28619026a521c71e802101a604fc1b2937b296e1b84a66918f102e204c2a18678a99b1ac49fb8345293606a4a60c497295f13dc27a867aa7ef514440489ff12522124798934727db0c3c1d18398a6f71ac42fb85f109d2205c24b84cb29361ba41a283849c7b100405289850c32521c16582d105aa0b643588465013a48f40a1845d090e122c0af83451c7a4dec37b859b23bd)) (q (ReplayFast.packedGroup 6 0x16747f354ed900e555ca7654478c8a366e7fc94469b0b1f6407d8d850e2a13d427484f70e1a11946cd9519240a55ac37095432a761914326954706d2033c548556b8e1a1c54232956d09ea13dca9d953d0cf6261443281a70876029407b801f019e0d8c1134d9b8e2a361424784f509ee1c34a8c920501ea03cc03f8d9b0da2550ca9d864f0f720b4c04e81e50389550e2b989849b3713d427484f714d655ac0f286132a7a19ec432843b1b354ebe7128a6a9b0b127403d8db32a861e149d78cf91b094ebeaa1878507aa36cc38a8cf909ea13dca9e86190cf6527c432843b003e03449d75543893a01ec6d9871509d21c3423286e12ade361432286510c9e4be411295429b0b0f5438a84f509d213dc38684652a7a186433d8865261e10ec1b18d8529bd550eaa194deaadf127403e870d0e2a13a4370809907aa36cc27a84f708ca10c4ab580d10c3255b632286510c9e51ac1129546aad729ac7cc949f0ca2193c00d443186860d14a4d8431085e1a0a3ecc8290fb155a6328953caacf069482e5565875e0e72ab1c5f3019e331aab0c3ef17b5557e1c28360aabb521c1a25311861e4c42a54ce8516a9087e1b18361008a087c98647d9904e1f624c9c3ef16711f6607d84650fb21914a5484f709ea1bb4aa486451326552e5d78f4b1751264e23295190ca2193c322954b10c641744c9843905f2556e9868362a9531f6407d8465093201f4a54955a909b54fc426555b8c8a551aaacc7af05f25242aabc9ff2aab350c7da54a98c9a193c32894a90e2219146ee930d05ee0864548801f04fe364416d5553844a0da2a54d4a9190700646418e5906d152a63d78225295155461f78b42aa9f201c65c89ff0b3a350c5c18b8d15522e1aaa6d5252a97201c4ff8d431096211ca9095170f2e2aa45d55549aa3e201c4ff8d432a6e3ed44255547aa86551666b8b46aa87201caa0c9ff1096350c7da953f87de2d227dac3ef0fd91f66a8c87d901f61194431953d2356126424d82530c3201ec2918135261e54e4a9f8fb5136226e45fe8bd718d6319c5028a171d42201c5308e77168d54fe5db8b49171a2c045ecc31507de201c5ec8bfa9f6b3ed45d08aa5175d3ed640389ff140a27f45038cf3125236645eb8d391d423ed2a9ec4f709ea19e2a9bcbab17622d24a53c797179d3ed6a668e770fdb1fb459f4e77862a0fbc7968bcf1fa649ec8848d2507663dc401e8bdc9b0b201c4ff89fd1a862f5c7da8e771b0a2d227dacd85167d39de6c287ed96863e8454e47d981f6546423295371cee13dc27484f50dda1c1c33d86790fb21fb4115942d1f1e529a115c49d07aa01f430c923d0af6061400f8019045609fc16d4e77aa3211948d584990936186403d8543293604d498795392a7617046e886ef2a4a201c4ff8a051a8633cc4948c0328c254c45d58bb10f2e3caa6e8c383068239dc4ff880717422ebc58c8bb716b62cc4343873b1ba139de6a18f8f2a7a3ed45d88b1b16661a1c73b553d9252310c54494cb1e5954ee30c867b030a52caa9cc5f91a8d54de232825309ee13d437687070cf65494a9b942d294e548440489ff1a86545c554952aaa2f0f7c5a9542d8b9203cc91e9517285954de24e83d500f61864a9ac185035154ce58982111655094e8d584990c3201ec2a1930f06d20d8c129871107fe1b4c3688225008e15ec0a08018aa6351043518fa12a2a20bc796552f9f1e3b02a96c619261e3772a95c3df16b954a65d58bb116ba549e3cb8eb6aa4b2d6ca91c3df28a154861ef8b56aa3f2d1c1f79450aa3b074c599551b8032050aa8cc6271b6552b65a48b5d07ba52b2a8bc0a313093ed65d08b5316524fb47da8806a86f2ff4a1b5515a95620d44db8f12aa272124a87d50f0f1a1e245d25511974e2dac5c48c5f1759543e5d3879717595436327857aaa171bdc381849897872df45d78bb317162f0c5db550996ae1cdc5ac543993ee50e45ba8b7b1c3a2de2a1cc9f7287238f40598baf1c3a2ecaa83c6a317fa350c50b89e30f962ed44db8baca9f3524c4fb94390d4638f2a62cb1516d240bc57d5049a0922e0aa2ad2e10e821e7c7fe5389975e2db45d48bb317162edc74f8e8d1f193c565c68b3316922ac45804a3783224c3220fcb430e6e2d1207dc82901f510662de8f1481f7107c30780fa85ab18b403f42d196fe16745c640fb85a21ac420f861b08ca03ec010845f08ba121c2468827146e0b5437286ff08324c9ca6b94f729aa394c4be8a152a092f0e2ce8bc2883353ac20c83fd1f3b0dbc8c245b98b7220d4a2a45b9942a25f478e85b90b3a21249c48b869e3b53e45bc42d5904e1ac430d83db08ca0b54a6287132a0e17dc78e8f9caa0f51446ea94fb2a0b3a1c5978e9f16593c763da88270c360f6c2f685f703220d6c1af866b00ae3c742bd825d05964382a62c61b08ca1ba4a8185f70322531493184051a9e1b82a62c4650c365314a81d4df29ff535400580b3164553161ed94c4a9fb2cc41d794fe85ab186ca7582d508320ff216ad4f505aa17dc1ad8c8485ab316c72e8a1512fa34bc16a54f581f20d1251bc0fb083e008441382d1091a117435885490c360f6c23286fb0dc61bdc3168a3707fa1064a288dd5295a3a1c9f3cb1d268e2f3a20cc0f9083128de316807f0046008430d94f529fa19ac33693e7146d54065be8baf1716) (q (ReplayFast.packedGroup 6 0x51e26e0d5531b820da26dfc64d045b50ec30c41c38dce511ca3b4011831a20a412986b101f6070c11686e92a8612546df801108ca370c0fc9271100e27fc5028cf318061094a408ecf075e56543a68743175956562d49594a4e32ebc5d4927126e5565640389ff140a281c6798c431b32300c69c8ea1084a520441a88330a6e5652acccafd0e6e2beaacad4cd2b0d36fea87846510ca54946ee87d90c9e36fc8b786189b7f543c28585670cfe06a4403814513fe28144e58d9918063a8421288471092548413e868d1bfe221439282c1195a1d0439b874314ba2faa3ecc9850fb236faaa1d4f1092e01eca96d50f108e185e322952c845b20a412980fb0d6206340e1822d092a185c00894df299e53643c494d70b52119440389ff140a33cc75d8d991d4250bc4248a31042228d2a6cc00b165d50be39b8f671d3e1e243e587c902b214bca1754cf80162cb2a5bc6450c31034e06980448c2f094c3588829031a070c3898617296e193ca44809f2ae6034c30c95430ade1b841ae834329ae537c9a7d4cb00163de49a78b2ea96f1c4c4c294b728d60894370878522de36fe67c86188c2f094c07d86b1105206340e1822d092a1c4c23283ff2aa60c24a3582810c9e027c1b494d90da61b4406a86170af615f421e880f175e2db458c8bb717662d6c57f8737205e26d44f5cc6713d510f65028ebb1b32531421e878910921f2439b952a887b2dac58b902f15f908b621e84970a8601eca788713045a4c3c30c86450c9e52dca3582252add08b6aa9822d28d6193c1b1860d087619ea21ec49710ca526c24b854300f653c4389822d261e186432794b728d6089437082d3038a55cc1a2955e845b554ca35864f1f0d070e0c6882904a61ac427b84f509261b9c24887b5045a543c423864509ea13a427b80fb038654f430c867b0af653040ad843b086e10f400c80d300fe0d9c16782ae838713d427b8985014a15c4a9e867b034e10ec21b843d00fe0abc140801f038604741b3422d90ca511c33c418d9052094c35880fb014602844c28659031a1be437186fb09963354acd84951b7e08b4a67865110c60694ace95990fde4d0c1c08446a99f094c0c686fb0dc620a405189850cb21be42658cd50d62566c6df9595014208b409a81410136071414f93831f1e30c26dfc0a3130a1b8c37d86f90cb203ec232836903f236fcace857d18d220345028d991806514c6ff8b67162640bc57c4dbf81421b8c37d80a3130a196407d83690452070c0fc86b108ca16a437186fb0df219446df8d710506567c3f794cf055d567e14185a92b264e94a67cc69101e28146cc8c0328a637fc5d5827d299d566e05189850cb2132c66a84970a86566aacec8632b25566e3288619030a565e306867aaad30f7c5ad427d87be2d520c6c8290146261432c825301f60634249827d0dd2132c9f8cddd19aa4a2ea8f8c23aa1e2f3c6114659832655a213ec82904a60634249827d0cb21ac40518493092a166c9458c25275f002cace46598e264ebc9f8865902321b4c2fb53af8e26028c05087b9130a52dcacb93ae84fb094c414818d0926028c4c284950b36566a0c6c0a3130a09f43748701092e150cacd80a3099619449458619031a567aab4c18d0c3109f6051898501421ac4ab4849700fa150c13e95a12b35568e3228f10ab431c4c328928b0c3205040c6809b038a1b4cacfc5f70c195676845958eab372194ac9c6512b261862ab4c4f709ea4a2cab455998c3236fc0a0818500fe026c222829b0389565e0a095958ca21862ab4c8652ad1563e005958eab27061433f5591875e563e5e78b1cab1b0c54ab04075808a011c03a504fa09e2d62ac5ce8525f556261b6833eab0f447c874528b8ca24a2a0bdc39702f604e2ac2c7cf05221f22ac1c39d07320af41384c23966e2d145a08b4318462ceaac0cc7b1469093e127843eaaff300c71c557d96762d3c1ee8f16a983050c03d815b298128be0b38a2eaaf7039465c4253904e094aabcd3d703ad55de5ac83dd168955c6ab88b38aaeb32e40ab8d5e9f330c545a34a6ba5f23e645355573819e0112ab8c3dd1699094e4148252aaab0ddc1a15551979e2cfaa9accd7168111fe00c930325fa006c23f421384260712a76cb8d16fe2ccc6858b009b9b077c0e24d858282026a641c7451d9d1f663ec8c82935721ac76747d9843245bc1b442538fb203ec2328d8504a6186c2a484990dea51044d54253a9da094c27b86f50b923734a2386f5288213d427b94932a76142ca87951f1a5227343929551109152560f5833ea73b19342f64dcd9bba4e7406788652a7a193454842538b52524c23284990a8655c42e082531b9a50fe5d08baf17662d1c54e83ef287d37362919493100e27fc5028d4319e6366475094831b9a20c4419949502b200b414990e8a8772194a9a867e84a71c2ca4982530c8a50ec7429554aae31c2c8d5953b0c8a1944327864d28d652dc10d956f9b221b82ab6cb3f000e2d129cecddd1b86033c9ce556b96aa545c5ae9545800e2d62a8dd43b2a8a546c40355559d7a4f4ca658f7916b5546e4ff9555109537366e6949b068209641a254ed89361bd424e807b288e1bd43da944109ee52341ea94a329261194a9e867b0bda15ec30c949f10ca069421d84372a3604d498780d124960d04988951f29da2e8c5c68b7f2aaf) (ReplayFast.packedGroup 6 0x2fb600884190ae220a407d8bed2a72046476f4bed8dee1b943da86fd099a172424a86fd0dee44c4309949f0c32543432893510d06204c1b180cf043d184e4c286130146159ca1545718832125400886b10ae20de45f645718832004437e86e50d6203ec8c785712b361bdc37e8495241e527e2cd80a30ad652ca907c5c901e63704a4f457180221ac420c8829130a028c2b88567241e566e2e088170685483e2e480f5035219ea8c7cd0906de0d0c2e080f31052463c32c8edf0239463e4148613012a26142f6920e8833004437e86b101f6463c6de94f100f601f42a1882908320f64acd95a12b3e1b9437f86f71cd547de8fb83af1bbd568637f86f706e60d849d488610881566e37f86e50dee566c735959f8c021934a74559b8dee1bfc372959b102e5652acdc6f70dca1bfca71959586c64c3c30c86451096533cac6cf4b04f9538e409901e883301ec37e94f11b7a1bfc37286f70d6210641bc834329c65632a74d4e90be1563607c80d12b46186220cc07b293653d41a2833f01a20dbc6e0861884a72d541ee8b408023209c008825308321b9cac644198022094c20c86f92b1936fe2508884883300442a48253083256345d48bb30f1a1ac438094df1d6e2d6ca3e8dbe8833004412984192b1b189c6de54ff975653ee5da8b5d09d31e3475b44198832152430d86b108ca13a42498701273a53eca7f8d932aa651f4a6e80d7100e27fc4e885bb2b032ddc5bd90111671554e5a680b3169d539e1028e22a8f3532c41a5459906a20c478987371a0e2d62008c827002131267f6804d033d10c6742904f108d10ae005818d9d6e2c7a008c2531052063400886f90dc61bec218842b08ca3b7ca8f8807140a27f46cc8bd728a631245c28b4115f246c60838fd29893201c5028c03110a4b843cb83ef108e2cdc32291b0885710c412980110df61b8c37c882908561194a78849700f6148c6244e77962a56345a14c498c9a186409a930f0bee12846248baf16322ea45a387970d1a0fbc18a8f0a989320344ff8a0513fa281c67989291b32300c5eb8d391d42539ca668e77168222145a1442b9052094c00886e308621be424b854329e20634624842b1b823e3c30c813527ed39fe5d78b1917522df45a38b8b062a3b8c346859d21453126414825300221be43718431092e150c0c6842b092e53c4358949b1cfd10c612980110dc61bec37c818d105203ec2188edf0c9a125c03d94f128f2186498785f706d2132c05282288863094c00888290862119435886f90dc61bec24a8c492912119437c86e30df61ac424a8c490b52201c5028d9918063a84aa994592a6754ccaaac7970d1a22146ff884700820b042b08183112e26843258927161208445905553900e28146cc8ea113fe310c6798a5917622e1c5d28b1516d22cb47f784ab249a3a1c26c85312b0d31262d4947d18925492a96c7971932249a624c80713fe28145048cf31b32300c4438ea128a654b44428dff0f2e4b8402082c12a8612a44238183112e12ac624554387be2d2aa96ca5516aa09f457c8bab29830ea49768d07082637f43a0819d21d110f60a984168863094c00886f9092e150ca7886e30df6063441486b101f61194218843d0857218c7c386450c9e10aaa44cb1928a20844598442b88560be4a40cd91292110ae00d8019085510f624b807b29e254944048a05180610f43228ed9908e212c0e1c1c32a4110f630c8135261e4fdca90827d0f2e1a3476c44318862521c30c864f087a0dacaad82f929224bfc7cd957306cd10f63229525100e28144238d9928a6212c0e1c79704f900460c6882904a603ec008843d1dbe070aa14c5f1271b15d42654c8b900e322c8174edf8c9a17e4a5989850ade17b26dfcbcf168d070e21e81c30d621194a78849700f636fc76f86e90ba2193430c8135290e4c3caaa85f70942132c2a8938d100e2edc5a383ef28114e364ff8a0519e624a46cc8c031d42543ca9b8f111092060c32589a5271a2d14ac88f2ca71b4e344428737275f3b3c595538d953647a443e534f9ece2d1276fc713092e01f403d94f10c9a1864a43930f298217dc00f86d30d9e4f3413f82db05ba3b7ca7094d7140a3aeca6794d924e31e248fdc7370f953b7e1a1842d068936fe2a1807b29e236fa741d50f1e5539fe79386452aba186221ec1c323f63a0c21e4e7da6863b7a21ec1c3087a1ac42d48e7f2b4639f273fd31129c2535ca6794d913fe28143c48cf318863aecac09177285d39f624a8e7f184a4d0ca598e7d2852159c33d843b067d47ee0e18e832b461ac40e184970a8653c430c9487275e10c63068430a2670e8406b8344887b070c358843d1d071ba49454e7d8cf247eca59443da26610f45d78bb325922d6a21ecdc108ca10f473e8e82887b15f421e88069cfb219433c85c11cf944ce24b854310ca37047c34e83a69e535a6e0c6451e4d070e0e186e72a3e370424884930dce1c0473593430d6239aca8784f509ee201c4238a05140e19146018d392a7a19ec5e7819908762d145a08b4316762bac1a38e830bb2035c0964dc18dce2194a23953c8023063441482530d6203ec00881c31b821c4c938948106e229f403a913327195206432906d0c9a17e4a1dd3510cf949c6a78849700f654b43894dc18d6203ec6e08117008a52244c2946b1f3629ac2f585e92966))))) (q (q (q (ReplayFast.packedGroup 6 0x1f248e4828f1f65093e4138619247a1c4c127865927e1093e389813514a6266c61885d10bee046c127886526a615444539409176d229ea878807140a36646018ea11b362124a90827d030637fc325803f0582229a618cc3110ca183433e4c318e264a2c127c371049e370a4cdca532ab909fe008802108be1f6491e91a509ee1f64008802108be48f48d2882704fe186409a80231052117407d8c7d014205bc09e86590502335461886bf0dde39fc30691a50f7e008c23285a90912170403f8dd107420f4c50f838306d207e44cd8bb7175e2e8439d8aa58d0e380a4cdc807271627fc5028a09005a350c67989291b32221c7509393154a21249fb868713361a8a552d517154a54aa9c9ca9b2a422d5c4ee8849057210426e8d3a51ba2071c1b481f927162edc5d78ba10e7650dc6c7538b900e27fc5028a07141233cc6cc8d39110e3a84a66938b272650f49fbcba316a6530457b539396d22c549db8afaa717545ca1e95209cff186409a84652b3a56d42be8543268639fc5db8baf17422c64598873b0422519a73fc80713fe28146a18d99298a56945888b65205e2bda618c6590c3204d44138465186256742a18e7ea34b4e2c33d4e7f8e22186441386591bba547c09a959d2b6a15f41d093432b6234a4a9691a512563ed4a424c7d8c3204d4413923d08ca294ca438143294a56d483680792a1630c437781f51ba20d141c2836298631c44a92952d1bba201c4ff8a051a8633cc4948c032a62518213fc01108be1f64413802310521864010923d08ba03ec23286990d62121c24686e30df630c42fb8659261e294ca438079023656d41a2827f070a0d840fc822905ae31f4a90827d1bfe300c50288092ad130c623280fb00220084011845f08ba1f6441486990d62121c246848b0dc61beca4088270c3204d491e9393014204f432c8281045201fc1b495371cfe30c49d283a1100e27fc679892910663e3c1cd8f2b1e5a1c745a153a5855e4e94a8d4c31ab6a4d0c6188809108a28146cc8c031d422f3ca998b42a72704d452994872b6a0d14a928809140a4fdc60195432a42070c13e8c5f272552064138619247a52042fb8659261e294ca43807902360d1413f95b5070a0d8411482d718fa5634a9055b590c61114a8dc7ef0cfd520630c951b0142196411483691db239fca4093432b69546e5298ed92903567c43187ef08891f66413801101f65204ae288290c8a117c01084650c9e1934328801d0fb25724a8d47d990521c34a8787d91e21571624586b11052191422f80210c9e1934328801d2a9a1ba4ae28dc12b930894ae3d50b06d15716ae0947d1e2155364148d9aaa93071ca3e55478a6e20caa40c01110525204322802101f611943278651003a551c27a86ed2a9a1944326864f0c8a218c17c87f725fe04741b49548aa8f0044414948108ba1194ae286510c8a551caa655c5802220a4a4080fb0c9e194400e88290c8a117423295470e224cacaa4548181f61194243848d09161b8c37d864529023b62ae1c8072a4952063278651003a191417c95c30cce5202ae1c6510c9a1914ae19343291256d64038a0513fa36646018cd91d42212ca9995b4aa8f1914327801d0f5e44f4aa355c390c6193c22282f9003950265ad83df28115706a6c8e45299d56fe59181d3161556d6ada8b68ab7b041c56a55bb85920abaadccbaf1c8a2ecaad6c84b2b5a3914abb55b7968e0f945ad531f96fe2dc45af931f16ed56d65bc8ba5170e56ce2ce8de4ab632ca45998cb7165956be2b585790fed56b65ab8d0d168556ae5a18b8711062beaad4cbaf176e32dc5d055a796860f945ab55a5a87a2a7439d951daa3a2c6aad1c789176956866b08a44ab3f218c7c3559b93961c9aacac3b91ecd553e5a9873b16ad54b65db8bab171a2ec45b788070d1a54b265bccb7155154e655e8bdcaa332e84aa78b748f0f1e1c9e74011904e0042a27d517289d542e32c811ca9c72ed4a9f946ba2222ec223fc09d013e026c23f542b9756126e5da8b5d169208ae3c68d5280230044115841901f65464303849b0de21bac8d5849900f6150c414953b0c8a193c328946b0c26005478846138c263c9a426c00b1651184ea71939889370044115860708325464232849b0e0a542c42e807b0a8619e434186451052207480f8379002a10e4a488785109a213c7da89bb12320fbc544449b802208ac30384192a32119424d91ab09321c3c2a1953b28561914309886106fa2072309c8291096545ca95827d000e512224dc01104561c24309849b002a483a76fd573252d184e11580110c0e48a424dc0110456181c90284192a3213d4414950f0c2633e4a9d422b8456004420c849b0de21c2438184f71dbe3ba49074edf8456004420c849b0de21c2438184f7093a01ec1ea94a31b6603ec4148edf29c620a4aca548d967e1ed61f7944e8ae32f3c3f6422b8022106424d86f10e121c0c27b948d294603ec11584f7245108ae24e857100fa0c2c41487b52b4636cc115867a8ae301f41b7900d24520264a4d833e8833209c20c86270ae1483e0058b2f1656404458e4bed90523a0a2b8c419002215c45f68829241d50ae326953aa41f181c2e486e50dee21848989447231f186433c856713092fb62b8841900221bfc37286f71052181c5f68edfaa6e002ca658b2f16562c0c58f89fb1639) (ReplayFast.packedGroup 6 0xebc18782111fde4b84424884b1a4a31ec88f8ad7153631c29c4cb13174a084498d49c3a6222ea45d78b19168e3b8c10283ef1385491e5028ebb13fe33cc4198bab16362d745da82eb248d4a2e32295b8a1c32dbc2558b8ca0db4de42e644378cf210dc33d44fd8cfe13f433e4e8d80324382735c59d1d510b5631482d48a570074986852a9bb3189c2e24c5b913a241c1784c23901234bc3ec4bc3aaaa4b82529c75300fd27de4258d2510924b843d18ad7153629645d88b69170e1f1c25586491d0222746fc83bb1bfa3de23eccf3110924d1c30892e115a62a5c52a911b1755184656b8a9b14b2446c5d844f7a47e51520a1cba9110a2eba008c1430a9203ec00886272395093e1bc8a1e8023209c07d824f0286152430d88290c22004422e84f72932189c232849f0dda50e227bc0210a92186c23286b10dc61ba424684f72a062f0ca758e8d27e113de22e85f70dc61ba430d84f7091a1ba437386e30d6211742a4861b25264f94a6e834507060e841ae86e10f0a1f6458c8bb3176e2d6c9e88bae8fb3201c4ff8cf328b254ac42444f7a9be535ca6c8dd9299d03ee41380fa88332ddc0598b8481f7093c94581430a92106424f849d13ee51dc384906d004613dc07d84651052186c52987d9245239aa529d4932882543c424952b2a2e55aca909507081232da4fbd28b0832050c2a4849f049e186c232882928ee5104a7c846508324a2c41481430c36152424e824f093e51dc62d87072712008c01094a30c5a308c03f875301f227dc5298ec1143e0dac7da538990524fda611c86327ed294e62d89f728c638f45c145b996b60ee45984419904e308c37f81430a924a2c8368419090e117401180210d62093c07d8465264e20a431685b90fb2294c746d34329e9294e37f8e6a8fb321841b98c7906c219bc55082288b73186c529807f0fb253d41d0900d06de07e41a180d70b72543ca95827d2a425164746947e8fb30f4c73587d906d20d844098817023a028c0c385448fb31f641144a53aa6e5164a878a1513823adc5294c23904e1064243845d00421ac4945824f0286152430d80fb08ca20a4a1b871328b64e2462d950f1d6e554c611880728fa27fc6799504a8b717b4a2d950f0a92186c316866f0cda01fc17d8445088e0e841b888492a7e20d45e78a151a522d1aa1bc82925161064358824f028603ec37d84650c3652bc9fb80230a9218b403f94c107424d0ca1b8a151a5e201ca8054c185fe218c22282af0ce60a041698752a95f1524010845d0bda516c30d84650c5a19b4335948100fe1d4c1d093430f0a2124a578b3304222c6aa57c8351baa53f2a40c62d0cde19b434bc69700fd516ea36945b2a5151b650a8d2f2b85516e30d94791cba53aca7a543f961a2e145c38b3b040a51faa1bc83518b54fc69f88c5aa8133adc5ad53f798b654949f8cd932aa54eae3398444a74b2c2c1028b38a7272cb46f08b56a7172ebc0598b78a6a751fc36584ab16d14c7e2c8950c84a72c4c1298f1aa6331cec5a9528b8c4e050a8e5c6e50de2127a836c6f70e06127a765cb17176a2e7c59781d30025380e7018b9c9cff317c2558eca9c07516c6e9499b96122d9c59b94e716951f6616795ba8c1f2cc45db83af2b51093e307814381f60044010802308be11740a18829049e1f647018619247a477c99384f50a86166ca5180a3014a1ac437286ff133608a4ae38e6a9c071f6422f8021247a12142448c7d8c0e527c33d47d988be186437b87030fb25294a518c3190ba564a3ecc45f004248f430391a48c27219c58d424f849e0044414814301f61f6454c864518fa184c37894468c27528c24f8c310c253746a2094c68c271c3c03d8dd10c263c4440b93989ba34c647884c7d8c8a1b946cd47d99532029424284890b36028401087d9102619343228a9106c63c423ecc6070fb21a0a618c6f31b352ab62bc87b89533193c328801c94a751b45ab4a2f945e2a745964a2f953a409458a48a796d22c545c38b2d16f22bec13fc59d0061093e4138011105203ec0a186eb0c9a217432887050e061bdc32280230042119413f86630fb2127c03d81a9245231e412747d9804217240b08aad035109fe375864d10ba1c1438186f70c8a119413f94a3093e1a0c03e881703ea2a446428363049f54dc988824e84ff217430385c90d061fbc13f86eb1db115c656b90e884ff28bc556424fa882093ca2e89b1137230ac49d8c6728a64c7c2ce8b0d170a3b8c59d424f96ca2dd45c193ab1735050e00880fb0fb209fc010845f247a52bc22f8619026a209c414802108ba11940a187150ae2028c05086590f72377438a870b0dc2092c8e59493287e201c12789ff2a8221146a18cf3290620cc1d0833f153115c623288270e161c54a498135290e5294836950b1bba50fc403824f2a821e1442286e12396092c1a18a98849f201c4ff8d430ae2520a0a1c45f10521864010923d08ba1194358848d0916093c0a180a30cb2166c66a959682871ba441386b1026a050c4cd8145114e1744a6b94f729be53bca6c94cf100e1e2439b89ff140a281c6798ebb1a723d9c74f91770f961f24423861d051e333c0c1864b133a53345f548a7904e1ba4a6b84652a065384a6a94f329ee27fc50289fd0b3a18744e88cf31d76366466c90651a2e5704a6c94cf1d42211439b8f670f96)) (q (ReplayFast.packedGroup 6 0x19346a385ed25e2045c25b80488b5f209c038882905e24f443899373251607bc35d951f06da56246fb9247273e31c41e2806d0a821864987948707f63772178c071104e20a49e886990f7e1bec37c82f1291216bc1b58c710bce3e949bc950100fe35c40f4929713d24c3c28b8fc90c3217aca8545e780e2209c9e888290df61be434c87bf05e252242d7836b18e22ea443194b70bce51445c583f3213631a22f3c2d506d61934978867f252e069c08b807f13d2145c91e45af975220a45d78797281113de108884885e32edc73b89c280e3209c41493d100e20bc427b85af06ee07bc63886bb06860cfc3bf806d02ce1504a5188292a26366c1ed86168b5f0bc427b8701104e20a49a7807106e2201c41388292a1e27fc5028cf31806544c6cd83db03060fc44fb8bab174a2caca018ba689ef0bc438991d505e220a44139427294601c438984d1100e0daca878a051806544c6cd83db0306336c1b080fd03f20fc427b85af17562e9439b94c68b5f281475d917707e2060c60189ff19e628242d786c50d962a6c52c8bb116f21ff43ff868f0d2232b48e194c70e96033227bcba71bfe2eb2178c6f90df61efc038882710524f4434c84f705e20dac6388807178650d47358fa526f201fc6b885c50b9a54040f49297261e55cc28b86190bce542a735c82927a201c437d86f909ee1a6441387bf05e20dac63888071786281c69c89ff19e639ac5698a9714aa2c4c5d28b770f3e1e7443182d5296e3e1c42593f1106a20cc30f861d0e863f0a7c3cb670c8a52c47c354b790c60dac2cb87ef0b224d0c9f08440a9632a5c56985d110ea4d4c57c4e6b90521a6441387bf05e20dac63888071786281c69c89fd19b21e5c3d087a3162a2da4735884b07b6461457d8361038e4eb60fc93b69cd719144148b7916d20dac43182d5275a2e1c7c38e6b0b2203f49edd3e106c54eb654d8ad70ba221d457d9353809a50e2638c07d27592f0e34c8829104e1efc178836b108e212432283db19b60d845e18fa50efa4c3c35d81f103d24de403f82292a02186428b809c978721245028c0307b60d840fc83f1108e060c4fb8b1316ce46149ed8af893ef0d840fc88291bfe1b2c9a98ad715362da4254887489ef209c4148c7115c62eac5e18bb080e3209c41493d100e213dc4fb81ef0d763a0c923d39f293656224fbc8271052543c4fb946d16ba2d545ab87370d1a2024a8789ff248e272c39383892a2551b64148f1daa1e3ada4fbceb716b113de038882710524f4434c87bf0df61be417889f70d761dc43be906d09ed27de0f881e9105213dc9bc906d0b9a01fc19c9297261e55cc28b94b71db113de414946d2962209c4148809038627fc5028a0913a233cc6cc88871e3a3b6469289f717562e941d492ed0f8e1d0c27b841293ef34943cb87a313ee2b5c54d8bb11e261744209923f10e951b64148eb7160e2d5453f8abb147a2d5c5a68b4b0d1a201c4ff8a0518061e6c8d7888510923b642528cad20ee535470742f185e254da038c8271052540c37d934f00e21ccca87946d1d6e2c7c7678b5c80e31c0437d93d10d7601c4125836107b6544aa81c8271052509c61186f918e254aaa80c0f30b9953f675b8b4ca9f32f3c5a254f38c3e18746fc45ef8c9a17fc2f7537396da2ebc5d48bb30f1a2b7c5519373142a27040a18f8d1b3621248f484a929df0fcc43a5149971613445d98baf0e6e2ea4346878d15be2a8c5308d9b109247a484d864923aa21f45be89750b3a40cc4df89e3235e050c3e490d724fa0c7430e9148a06733cc4e590331ecd4f3e1d493ce9ddb07bc77686baa9c32b1c5458874a9ab0c7449f54c793fe33cc8e18a051d7645dc41988310f924b741d9852f24fa25bc4b8889d143a2faaa62c6af0eca4a0aa60c78d168152be34786c2a94754dca3bd4771011526696e856113ca27044425477aa1e27fc5028cf313963aec6cd9513179e2d0c53d8a39156e2d145a0841f0d1a3d9c96e903289e317dc27885f09d5712ac7558f3aa69f201ca8789ff19e654dcac88bcf269e2d0aa13d50f0e265364a6b94cf0e6e002c59591d528ee17fc32685ed0942509c42483891ef151dea7b94d729aa53842ce89ff109206f467983871ecd27ce04d89f3013a0dacaad506d81ea41b2a1bc87d12ea50daa2dc55709c150e60c09438a8ab0ebc1878396a21f1a4488750f5840643d2a1cc177026150de26f84e10a5a16128fcc649109d31a65b68ba9175e1e5c5c58c5f138a319c4df89cb09561a3458c8adf15462bfc634804d09c214b42c2896f12ca227493391f8a7ef06745ee503387620ecc1c490331f854fc61d48b5507b60fcc43183a107620ecc19f84431ffa07c40d393e58a4601fa6bfc3db1afd4e264b391069cef547c178c809063e27fc50289fd1a5e33cc4948c0317ae4e2473b8ad3152e2d9c5d28b41062a0fbc93d8bcf06a6442493f81fd11b6076c178902110650bc65d289fd16822f3c54b8ad3062a4e245eb927b24fe241c3cf89ff125233cc1f79109140a34141d482f11f3e2be273bce771dc622146ff92e114722adc59b84a9094a0fcc7fd831d037a030c0648d3b15d54f4635680faa7132c4c58a94a7160931c66388ab3165a2cac5e1c80d140a300c5e14c71901227fc5028d2f19e6310c4948c031d0e3b3c29b938918e22abc5e18b1498e3) (ReplayFast.packedGroup 6 0x350c6ec90371bde2afc5b3845716d1376630f89ff1a8631a45028c0312521cec4178ad714b22e945b48df9112a376455e8c2911f2237c4c481d706360e5a705ccf313a226dc72e951516d22de41bb84771c15514683b9574a85b1cec3a7882f15ae29645b48b7908ee187c6c38beb111a25c402792c2a84f350c4e88cf3136e20d45b48b79165a30a423b83270b75368e0e38da2a807218c63052e5809e138a4d5cd0716a9251643181a518c10cf65d58b6f16fe11dc985400d904e003403887111052552c322833d128a549219ecb7d00e22e845db8baf0e762c645d4952316b60cf459889ab1cf10cf65308aa315be2ea45d7833d168e0dac22a89bf25ca37fa19ec73b0d0a3b8c4df8d4319e64b145548c69136e11c430f833ca7e3285488d847d87ce11f29c5c91322354dce3d084af0d854d3e1b58360a5d707e41b052cfa20621ac26a41b99a8624a4881889917d624045e0817d073606e41cc528b815a02bc20a50e38032438a93bc5950a9d49466208fc31095491e1d98fc2a45733cc71e847ca34b21243d18bc1113a2fac48382ef24ad417e82f8849056e0b0411e4e6b8ebe0044735441996ee11e430e8418a29320245028c03157a282444389ff1c7a33cc3e384d51bb222645f58d25121a2f041778177082942961b584bb096e4f8453e821e9f0f080c3d180b69cef14dc3514e758ec21d4a735c75f0a323946314854e816b282444389ff19e60ef405a88349c7b33cc6a1874f24ee4c2a708c041007e1b226ecc68513fe350c6348a0518062af46bc8cf313a221140c180b70d8600fc2b089f710e90036414800c98470b9497545af99e627445ba8a93159e29444fb861d1c7a114e29a8830871b0f04229400d80e21c44a20800d173a0e342d789e9901227fc6a180fb0bb718146ec40fb88ca39d407d45af962a2e945ce9441104e16ba14ec29d1ca116be4038b79176227fc4fe8cd915ae2a6c52c8c411096211c3d18cf31a86440c634847d16ae16bc5c39041270216740bf80c70bb60c6c86b45af8c9a27a223ec7c7259d0e360068ba500e22e741c694410e22209c40489ff17622c542d786450c0a189c23e91a48b5f350c5bc8c69140a300c55e910319e627443228a5915362b5c6118b570b5e34944fb89e9170d27de3248bc11bba2faa4f4c8630b3233cc4fb85ff0e66429433c45af96f2350c8818cf313a22a6c56b88450b5e27a46eec61f24a220d2611cd4316f231a45028c03157a2824443910319e61f1c2d78c2298d311e43a786a29847349467987c714b22a6c56b8beb1782304691f83a9082516be5bc8a5915362b5c42286c313d23e5c23c861d271500360388711001a2c4c5cd85af196a253c52a8a9715a6350c6798d8f155226dc71481d10a6605645e1c84710961e747e145af973620244ff85af129f209c5d545af8c8a295454b8ad31a8633cc4e58d8f155226dc71482930c3614cc0ac806b1bf225ac1c38c1724fe19241d48b8516aa17fc2cc88630cf10e1e2ae9266801b0e3403887110f2e00341c38847104e2abc5188b1b100e115e4ff8a051a8633cc6018d8f155226dc7148885157a4b84149853302b23e5a1c3d44109a20e1a22acd4319e602a21c3c82710124b845028c03110a27fc6a18d7919e61e5c1f682050406211c1c3894f030615844e58203007e2284626845708aa24fa1c3c5af03061584679803f1142313422b8387127d115e2b085d308ae12c24a7cab715c60dac0544455863a0e4c7fd8455182116be75b8aba870f0e1c714952a801b209c0388b110f2e0e34388800d108e19142cc86050c4e19ec23ed42d0b8900362688b7515262b3c52887972882202442389ff140a274460188850f3646bc9708561195a060c4a39077114224fc626800d21ae21d2006cb751746003406084b10ba23904a8c861d08f9056e0c2815b035111ee2cc85ff0cf10e36413838d17562ec458d8c2316650e362d780710e220e3423d8bc2928b218c2f3c62723e511eea2085e70b525104268879718d232d46a18cf3139651746c78d79136e38a460b85330526056423d8945129e2594035808524cd31a65888b2918470844970438d871a2f0e5ce8b2d162a20244ff8c43144527de2e889f70f0a27a24fbc8630b3217fc326875305aa19e24f4c809140a300c42386c31092270e2b094ee871b51041c685e796262caca2b8b9a871b51043cb8cb51a8633cc4e589c3071a179a4e1c7972882350c67989cb13860e3639d945d1b1e26dc71487272b7e0e342d581bc93872ca443185990bfe193491586788bcf1e5c5288acf16222ca45ba8b8310124e042ce8847140a27f41898ce90c92300c6ff8885095a3fea2e3c1d31b1d16be611952b00e220245028c0313fe310c6798d431846510438889c30b5e2b5c54d8a59173a2e945ab8b2d162a4e4ca2e8abd07d226f493c83b903a6186c232833301ae055c2e38beb0bf62f0484d8b868b5f01c42d78809140a300c4ff8cf318460f6c2f38dff03f2557a4e1c071101227fc6218cf31a86270c2f387971d6e532c5a98b07204e2c7a4e1d441173a2d5c5968b1516f24e4ca2e83b903a616c419945e796562d547088b9a8b5f3e3c61142f181fa04c2038c827105201c417885af0e022c64a8f800b166247542f34617825e03f41b245e7976e2ebc5d487971d6e2d6c8a4836b0bfe))) (q (q (ReplayFast.packedGroup 6 0x13f4424893f058206d495f44fda58a300222bc48f0bb506ee006954d001a01c427d81bb100d08b6414950e837700340038a5d15b6115c8b44185801a219403884fb0e1606140dd8645045a17bc20c84f59af62e7a20cc68513d108b63028627240a171407a84f5203d06ee313953d0bb50616006807109f61c2c26881850c8a19340dd8ba717362eac5aa841909f906ee1168b9f17462d4c5c1878d037508b6342944301d6201c4ff8a05180638449b98d431af233cc34288471096413c3c687a315b62ed471b922a830b003403884fb030a08b42f7cba717362eac595941b16a908b60c2800d10ca01c427d870b0bde510c11688068bdf2e7c5d18b53165220243c689ff037633cc5c18de10bfe186c72e4185801a219403884fb0e1613440c28ba717362eac5bb8b55177e186c30e945d09fb1d145bb8a55152e2b4c4038b8513fe28144fe859d13a233cc75d8ce909aa20cc5f287c90fa21e5420489f7109506160068071030a126e5cf84e916a508b634289ff140a350c4e88cf3180635e470894fb000e38f455e8adb16b210c412c8eb71a0e1e8430d89f728ba03aa0c2c00d28861a14432807109f61c2c38685ef01d6201c4ff849b13a251bc27e8c85030a526c2c9833f045a071c28c94931c4d0616642944328de061403f4c8582c2058c1a0418580f207ac0d48c850146061401086191052147aa37c61b05aa39040f58e2c8bdf0034432807109f61c2ca2e85ef100d51762ff8e5d8cf213b42f645ef940a300c4ff8cf3001a01c438684fb2886126c385861b05aa07ac2f7449b84620db47938e5d093545263c68f2a9cbb1a145028c031c2227fc6a18d79000e2b6c8a48b588bdf380419f85ef1cba12846b48bb483772dd42ce880713fe28144fe8ebb19d206ec423884907ce16baa28c6290b2619e2a21cb7b000e2dfa075cb89000e2e32061c0c301d54cae1fc932aa85b01fc0f5947ca82f401ca0b8be2a84f07e41f6540187e6213a81cc19520714ebe186868503a63b8c80989bea7130c3c49d532d85f21eac996537986d601f41a0947d01f2033c0f29296a63724941ac52e58b3a2ce28e3c7750792210a809cd431886404c49f51b7803e03e2690c80b01ca34844ff51a586ee07ac12e400d904e0032735ce6b16cd41b656184771d413cc644692e49d270c9465c4dd986e2363453e807497870e8c20840a9861e2c92006c0a91052552c41480a900e2510c054882928de01c40068707015220a4a208dd915a62a5c52a8b67174a201c4ff8d4319e638ac71b8e2907662f0a6ecc071001a02a441494411882201c4ff8a051a8633cc71e8c031af238dc7088ed9108e212c18087850f2e0fbc56b8dd91f862d0c59683b310c620cca5b8e929cfb3d2c5c34e6b9e962da271bc7511c4e0a4c4194e0b816202ac56384ab09c1376618783af13fe33cc62189291c7a3a1c12c884b220e3f0c47d8157029a0cc40e69582938738ac3fe82e290d7024c0a994008fd70c942db47818c3e471a307c30106ee218c9a184408287165c73540a980e2003438380a915462b7c5d48ba116da2edc3428829175e1cec3cb87811662183c767847508d6285450b89c1139e050c39288490ac24e2428647e58f6e21ac4de478197521e5c5db8eb716b60ddc22a89bf1bfe21245e781f907b60d845a3433d8b7616cc0738e36815301c40068707046220a4a2080a9159e2a4c5cd944b16ca0cf45ce40a9905201c4a20800d0e0e08c40548aa715c62eac5d88b6f286a0cf640389ff140a272c6018dff110a4b841608561195a12940c188a112ce311470981b307de0832054c33d105201c400688072882191438389ff1a8633cc07d80a90e661f843f287e31062186c3f587810a8218642e69593290d1fae4ff8cf30e6620cc3df8e0b0fd6092e1d78b2c815327fc6a180fb19e63cc4054824b0e761fae9d789ff0e7633cc71489cb0f2e4b841c48726849727fc67982591cf902a69bc89ff19e6350c836807f04961cec6c78e29038e0e84ac480a906ee3762125ca09110e27fc679825904960b741808b572a421c6e789841084b31d448db424b8b9a035ca8086450e0e08c43df89c303c2092c12c833b13b6145c2a78619247a1fac9878449069e1c6a798c70713fe350c07d89cb19e634bc3df828305fa382c73e873b1b1e38a40e383a1055e09a43939347108a4c6a73ecba5165a27fc6798e871c7a296456b8c430b52561a705c07d050627fc67981eb13861cec71483a12b1239f46eccf8f25da3cc24e1cb69174a281460182310c4e015c2e685c501ae17e45c384ab1aca07e412e837706da1c6e5048887140e34e44ff8ad7153629645d295a716ae2bec71e8d25234a060438d433d905201c40068707067a2b3c5498b9b28962d945ce8807140a300c6ff888518be4b8416089c2867b01c44149441001a1c1c40389ff140a37646a18c0314ca2a9c5718bab17622dbc5bf833d1bfe22149708bbd08ee38d439f94509bb3510411887bf13fe2814a2e8d4313a233cc6cc9427063e27fc6798d4328ba51041188e0b1b1e38a44db82931bb1382e4ff8d4328ba51045b48bbd1bde071c14a8e0aa84f509ca448b69165a37bc4de942ca9131cec81b8def157e115c5b35451858206ac2b08f9728a2441a705c31f288208c44ff8e0b1bb251765bb8b791586291422b4dd993fe) (ReplayFast.packedGroup 6 0x32da0e1c00d0dee093ca2087050e06258439e8601264e352c2508cc103862dbc5d18b1b16ba3b7459941c3a882070c3ec91671c051f665ce8b531652545c44289c12549070e4d8845118561f640e186c28e7b51046608dcf171a2ec45328ae316de2e8c2ce84ab286a11dc77286c30e7a1cfc4df8dd193a253547294dcf9c06513c660944108ee373c52c8a9b15ae2c545c38b571e2654849678849213637443a78e9706de4614a2981c71ed2256a74bd46527e24d1a6e8cdd1219d373e6e78b4f26e23ada6e7c477155226c4615945e99832d34a828eb692c3003437b94410e0a1c0c4b09327094233046e78b1b16ba3d245a44dcf9b9e380e5a595071d6d373ea2794411c0611dc6e74e03962a2d0c7a48b569b9f1cec98e4cc1969a2ce47a48b0a92c33ed4701424f801a1c1437b870312c2093c6608b1317362e945bb8b8516ce2eac39d922d08ee3a5c5954cc1849e00344b086f71b9e3c2c1b98c7906c218046da8db703f22e345c38b7126e211dc66080b69e17093c00686f712c21c143818e030c0248b49938d472622128407e8f0b1f7a2ec45bf8b1b16924ebc5994fbda6223c2c6b48fbd22ce2c245b48b37275e2c82785d441167e2c44a2583ef1e15459e23b94629f7b26c44dd8bd712323f4c5444d6996f22ce45ba8b0b16461cec6b44e0396c22e345c38b7117064dc423b943f198333045544dcf849e003437b896128821c1438187bf1b9e31e43008db51b6e2c345c68b8714922a2c5b893712a322bcc23b873b0aa22aa47728dd1136226e425289cd1856319c60b91af205e505c292c52512de16126e7c00d12c21c1437b8703080a546430093271a8e132c0c884cd8042046a127c00d0dee2584a2087050e06174412784cd2a322e6c5d28b7716ce2eaca63859108ee1cec2ce837315523f9c6f489b9061e035c6588b2b0682394c20e861b23bd258631386070b9248a42e29131231d13362e8800d0e0a1bdc381824f2a3213345d88b7f16de2e8c58d8b01286a317c4b09142899b0f6c42485910ba2003438187851c0618a428991df247a4c7c01084cc849f51047de8b9b174a2ddc5b38bab298e11dc39d859d06e63f9c6f4830f01ae0d8c1b08b2b1b9e093a7ded4411f6a0dcc7de8bb116fe2dbca1a8c5f0b3a12ac4df92eb1f7203f46848b329f7b0dcca208fbd16122da45af8b650b3a52dc187836306c22c8470080990786459aa5bc73b06e624ec0de89b1137e363c73c8dff038e2c849bcc1f929393ef61b9944109564de449389bf138a350c4b694b70b3a3ef42ef54b786e62de45ba8d8f038e4614adf537989565104a82859d1f7a4bae97590ee9f6b5104a85937909a654fc49389bf1806350c7da89930b3a11dca5b893ca9ab53542db5519a88254645c28b61171a2e1c5b88b8326e21cec23b86a3136230aca1f83f907f64f22a8cc3db28821744a8c950b298d54661fc83fb27c24c0c00d8019003a43ec4fa89d31352276c187859d08ee1cec7f3550ba8824de442444d396122da45af8b370b3a134c77154b7862a2cfa9bcd5052a0e1e5c2ce84ab162a52dc5a153718f2e2e1a701c00d080a00542c886f728821c1438195050b3a512ca8384771c06186c33f81a7083a109c03f949126f21ccca318fe71bd22ff450b9347064620ca701c47726e2374caa48e02aa0f1e5c5b455058f2e2de24cdc91f1382266aa63d441174a531c5d5499b924e266a7d9cb4d16be2ce47d98b0aaa070a8c1548444a9ab055c4ca54c797362ddc5c28b6716821cec23b83152aad52de18a90a31c7108b6073822ca80f0c541d492ed07ba501a81fd03f171552c60f886baa95715cc28f54a3974a2d5c5a194e7162937de0f78df6a9130aa40af807e9cef14cc73b546f96521a14595545d86ee3bb2775c68d1dd551361d48b52a85f52ac962c831106a1d141d48b58a32b006400d919513514afe1bb944c9ab751d46ad8b44a4fb4bb45ac522b96fe2e345a4859d062a24ea8b6cb7f171a37c45994fb389563d26a738c051c7139769d28e21167138de1d790fa9ad30c541d78efc9ab70c5449f4be595a6382c55f49f7803600744d449e996ca2e6c5ba95b317051c365af8b61164216749c4470b862a0e622f7d439009a0bba2d7c1a70cfd13f6a65883288af2f5c1ac44198e8e37e4047832f200e1a842db422d81be269a0ddc2a9054a0972006c8270019061619286a680e3525403f400d801a01c40dd8b9f17361e3442381bb00e20034386870b09f606141168b8317462e6c5cf878d159e2944268841916522bdc40489ff140a33cc75d8457101227fc6799275140a3aec4e88647159e29445ba85af071a37c48e4861d0f9e2fac4b8927c88af16a4a17916c883306ec038800d0e1a1c2c0c2822d17362e7c3c684190c0a115c2ed92052aa2522c24280f3135110665cf84fb17462e0c40389ff19e6191c8f491c30b5d08b62ff864d17362e7c3c6884907b655442f684b706e229f46c6847e837701c400681bb09f608b45d388291ff108b64038bab174e1d1452a8a9715a627fc5028cf31d7620c4419822d02b21f2c3e48849051e47242978fb2837700340dd84191af62ed220cc00d00e213ec3858419001a01c427d8807001a510c0dd8bb50f1a2b8c5538a650d0a01c4385870d046227fc5028c031ad2356c25085611e9203ac2ce8649095a)) (q (ReplayFast.packedGroup 6 0x48b45c2924f02562f3c5a0412b9faa1bfc5898af9009a2ddc9168b850b3a0de49e8873718e24bc416a929721d636dc07e916f019e18641a083a126863d9c79b85230a76285417382e123be22f46788199213a04ac0718ffc8fc7003406681c3174e2eac4148ba52a1e1cdc5bb8ad3152e29545cd94410fc61c241bd8b6708aa11dc4f18cb717ea1ce43e48159076215fc7decfc310911f8e00680cd03862e9c5d58829174a543c39b870f16264f3c8fb8b54819b00343f186ff019a070ca6b80cd001a1f8c37f81c31f7a20a4a87958e9f7b03347de800d0fc61bfc0e1860110523ba4923d4d92a1e533c005873716064f3c58f4fbd801a1f8c9e88961001a1f8c37f80cd0386535c0e180cd001a1f8c37e86ff1052543c7de800b16422c945968737248d3ef67de8b2ea7831bfc0054fbd97122dec58b8b6b1f7a2bf29dec9eb09c14ebe2ed8011263720a43bd5047980a2ac207dc0fb12c11f8e00690470fc545b60838e1a8fc71f8c006931b0e12070c8b6932710521284a4993af263b4c740038b7b16d6543c992516d801a4c6c38481c3105245b23f1c00d26361c2406681c310525104a49916d264e18042508ee90fc64ebe5d18b7f16de4b3c99247e389fa285422887e3000e1a8c5bd847716d545b68b6938ba926543c9c58b9d173e2d949238b82a71703ac003944316d65114992495794ca2a9c5718bb517462dfc58d8b8d2a3a4b3c18786850b3a3ee4401893b137e24644d88f8726e6255c4758fc31bf2213c324889ca63f001c98ed2a52aa14c6e0e180cd25c7536497194d6a5d729945718bb517462dbc5c692cf1ba14b8e003884ca59f1e345da4d5b800e356a952c78d173d45b65328ae3176a2e8c5bf8b6f171a1e346e850afa2da2c024cdc9c1133650fa066c00d019a42bc8b3d3d112c143ae1b792971b6e0472857c00d019a411e0e18f9d90521dec6e7c01112c136de05083fb14e308a480649618c4e181c2e244f1895616741028fb489a7006c53840cd819a20a400681c309a6543c9168f2a89a7003406684f10dfe1bf40e1836f1f3a4bc40f89297022e0dbc916860129724ef49e08340884b43ac36140cd9052003427886fd038603345bf8b8d16de2ec4212859d095627144b685df01fa25845a4891116010336414800d09e21bfc37e93d1038603346db8b6116d21a342694db7aa1e36dc82391670956491c58a8b79168608142ce83ef1b9d411e39b841f162a2de45c383ef040a16742558dcf9f6a2bea6dbcbad0d1a42ba066d50f1b9e03345208a83157e2d845b4868d1092426c1ed9033201a26fc82340cd9b9e543c1b780cd1b6e459e5c38847109247a4a4c83f329c136de2558db701fa459c923c68d1f1a26fc67989cb1ece47bc393516794b22a6c56b8b790b3a493c2ef8987131627446798d991d02470c4199247109136de1b78db6819b543c399874d0e6e1d2c35d8a5915362b5c58a8b79170e07a4a6884ab249e4a5c07e85df1316263c60191af124e21243ff868f019a441a6e7d50f06de2e245d69475288a1a3446091669b6f4bc494b4961a5c63422278c1c3001a25846db8bb517462dfc3c684f10e122dbc4149493264a128499344f19b6e2e8c34281c3176a25843c6800d0e1e2c6c414860309e2524c2f680fd0942359c4df89c71a86249435281c71f3a373c5a44db792c200342e881c3254a2e7c3c68eb716a636dc91452a592c2070c0068829245a001c5ac9527175948f615182a5068925864b08b7f171a2e8c0e18bb515c62994006878d1ba22dbc3058829176248a4a9591109ba3167423b8eb5262626fc3a487471ba125860e1800d105251044b08a5115262e7c5678b9d1706512c75b8b5310c248f43849461137e493c8198848a47b1c3ca46860b1a95258641481c3001a2584384800728862dac23b944892c3070c4149441001a1c3c4b090d923ef182c9144961801a070c4b0518fa5da2d3a6adcb8928ea511457e8b451222356c4c351679a1203f497550d9800e4362857cb17168a356c85749f7803227da86ccb17168a356c5ac891d29cd38b60e38e2c92c30dbc00389611759070e41481c29f7b0c3c8fb4fb59222041c98d898e9ed3243c5094f0b961a2c941878e68998329145618a8716162c8c5a68a1307be4e2a2f1c47709563e3c3428f0b2286093c4ad895912c628e459a8d4313a230ac66c8887259e38ac92985e319813c2e5768f4915d537961bc93430715321e34287050956004c23b859d21363c2c6438b03061e3f7c6854c878b3a11dc342914312b625646a189d11f7230ac66c8c871c561a8c7298a7715663ad47c38de50c3e20bc42281b89e172ba4573830f1dbb074c49d89b11851004e3428a4515862a1c5858b232b7e2bc418783af1dfa3a7400990d90e9e243c48b90e9233224ec69c80e102a617540964ea388ee093a1c5c47706820cfc06b81c707153a5e0df80469c07426c1ef83a90d0a26fc4e28d4319e625b471587c7109237943d181b8836f06dc5864dcf840a21e2660c6851c223e1c66084ab09522b1c5ee421fa7c2087a660ce111c721b0c55b87a117b9070e006885d0385258622a89bf1bfe4b840fc83db20191f8e5ce951725c1093e02683ef1d45070e00681c30c4e181c33c85c50fc600420e1c24f001a1bdc38181c317362e945bb8b6717562d543ecc4770752) (q (ReplayFast.packedGroup 6 0x330c5794287850e2d345a58b1f16ae1674187868d19bf1e5c66f4287a99636d42ce94cb050e18449a38eb68c230c3c6ef890f122624ec34695210c210a1e574830f07be0a1a6daca4515862a1c5af8b2315e22c2c1ef911b09560134489895d09be3f8c74e4877819a33049888db510ee295454b8ad316ee2d545958b4129960f748b38af89b6b4c445b88a49158e2a2c59d8b4f164a532c1ee916715e5356ea398fb299870f7c7014877a62220a443b8b4d15da2d2c59a8b1f299645b243bd311299621dc6618a39156e29ec58e929d15d5330e1ee859d050e36dc48e8c43037a377c596428795d228b45378aab15f60a1c88d4877948a2b0c5438b23167255c4578810710ed330642e8a4697ab23dc4f64a27923e250434694a292af07a460e42878d1a25020dcc0cd03720a1c67786011756033461d94fa8fb34b3c75b428783722e8c5bf8bab019a2e3414388610fb22dbc975849b062a44ea3ecc86117461a1498b860b10460dcc1bc837d24562ccc4ab8b1b121e3fba143c1b916fe2eac06694fb171a2e8c5d5885d050e2dbc24d8315061e2d247308b32893716743428cc2850f21743058a27104506e6066828719de06e43ec849b17351f661439327094218040dc80cd17aa20a440f8cc116ee2d545b387d917493306a498cc126392f560dc8e1b050e4c9c30085f101fa12840dc80cd288636d40038b59168a55dc5ea8afc90ef0c5443b4bd595b62a7c52e8e03165e3f4c6938921162e300c747428783720334143886117aa2e6c4aa931f173d2f56066828710c225545ea81b9050e356c41494c69ab72184066860b10461cf61b9873c97ab0a1c43080cd12aa06e45ea86851ab52f5614388610372033430588230e7b0de41be920e850f0a1c5cd81b909350a1e39e81b917aa3c2c5d38b55170a2d9c3a283a908ee36b4976861f0c3a2854507845118d6414c35187ff249e09f48f48e85072e19241438ffc9e172f540dc8829271539861b7881a97ab06e45ea8e1ba8da2d52701c3a9061e459a6dbc3151c912f5630581b9019a2f546daccc1103d35e6003947499830dd41b792e297ab06e407586850c161cf40dc80cd17aa23fc86c4bd58b3a4c444a08a1509fa1d145ac8afd168a2fdc597473d83720fae8b78b768373033442e93af198206e41b9931706f20df4677931107d62cfc5c18b2915ee2d9408383af1c350fae988873d0d0a0fac5b08b251b6e2c321f5c6850b3a24ec49f90a31362243c4ac8987137e465c6348d7915122f948328c6317aa0fac584915d16411cf65c28b2b16262be413f8b668373217406681b90e1b180440c45e3830e06a20dcd3af0bc64e8c1ba836f1982532c0dc8b9b170a2cac5898af90b3a0c3c01890c516ce1194305907c83734ebc2f1836f299633040dc8a5115262b3c5a98af716520c3ca8b91668373217406688190d0a4ebc2f1836f29960dd466081b91e1636d20dcd3af0bc60dd4305836f2996330442e80cd0b3a1c3439e8a3514ee2acc58f8ae916422c0c38b84ab07be426c8a18e031faa256c4ac8f870c3e18740dc91988bc74ebc66085e317362d545a08b8507ba0c542ce8e6117f62be2730c91d127e20a473045e3a75e330406685e316a62cfc1ee831523714f4648f911aa3732e0c2ce91b915ee041c5fd892312da177c2558a2716c946e63058b6515ee12ac8dc8bfa8bc74ebc660943f0bc62cec18a8b4f07ba0ea45458ac7149221740668af3144e2d8423b9167049e2c941bd8b0c8bc733042ce885d019a289c2f193d0944f21742cc86810cf2059416a81a90146028451394538ff61fe43b087bca87f4ebc660885d019a182c9e8945314922b1c5458b4f16760ea418a83dd287e459c1bd8b24a8a7217430593d10b3a178e7c7919726220c541bd8b370bc62c128cbc59d0d0a24fc48e89bf17f62f5459b4cc196ee33041b9837906fa20a46b44cc199822174066881899832dd43058601232e0dbc1ba8cc0a89f39a4586544981ca0ebc187859d127625e4507890f1a163b3c350833080272d7c5b884ab00253d96180826504ce06fc9bb81f708920aac7b2543f9b6a2cec7518b0ca7a32bac18a90a2a7831a1448e8921127e300c2d185a526e635947918c00a53b0f7c8b350a38d0a2bbc579859d1987428c5ea470d861e532c661870d169e2bb48d08b4a8e1b1a14187929d01ca0cb448a890f1226300c3868bd5158e2a2c1ef911aa53b0c3c5378aab15de2bcc1ef929ca75f03348cd53358b3a3f7a94ed11b13822f528cdc85d1035465e5bb8a4515862dd45a68af12ae22ce45af8b710d0a0ea418a8bfb123a350c67989291c56341c8849197073145bea218b7490ef446c48f8876a2cf0394875d19b22353f7e18a893f123a39227eac59d0d0a341c75b8e85142a1e843d1864912fa250445085b306360c7494e4f3781a20d041a1949b2911374e154807e97ab1674342893d17fa11dc75a8bd50d461e1499a40d181a2057407c47e38d0a11dc3f14db7875e39a2066c827019932de08b92968fc73f7c2d942e188ee374a066c00d019a459c0e180cd001a189c3038961275e46ac008854b0257527ca9d40cd819a2eac5bb81c3001a04ac5958829174a0b845d383af1ece285422891e700161c245b342e1a7822e6a095c1c3019a2eac5d3800d10522e94a8787370fc61bfc58993cf16aa) (ReplayFast.packedGroup 6 0x20845998ae916421b1c4bd8b1d0f2e321c4aa4f418e063d0285ac82916d13d6e37f88fe9e8321743058599104649ac9664ed58c16280a735c37b0dfe4dba6bcd54516a535ce0dc864510523b626b4c70126dd2a460f786111107099c13182c9045d13d6114801f152110c61bd8f5a850f218c17c875b0f561fca009cd73050e193c32886450862209c0098b77170a4bf45d583af09ea2e9c00588831ece45aa441ca1519e24104a9a80fd249513d697e8b8516ee218432282f915f2220c5a0837311b20fe4a208669088d004e41387ff063e1a1434680131ad235e427a88611f16002a27ac68509e935e66bc88d9105246926bccba317062d9457b83af2b66261c6218dde9ad3218430588211483002c4a7c37d1e8110c632294a90c8a1a34414952110950a1e143894f16ee2e142ce830f1276243c1d78ddf15f10a1e413830f1ae6193c3288645063e10c40098287171a16744a1896d2b662dbc3058821259e213c774953e90431c0c41049e98b3a250c76a896d095627a48208aef11b2041c59b4287863e194432786450862004c1438d791482002c37f87091ad22e0a6bcc8610c8a002c1be88230cc6182c02b8d6927920bd42238d4f04c935a6187859d1daa35eca224a41861e35e449d8a0f1d0e0e3476789bd0c3a1d1454f8a5d15b64942143c31f0862004c18782871ad216744a1896d2b66290437b870316c929064108a409ad32e0c46c91969483167476a84ab105239aa410c60b0b32005c24dc05525990a1e1d7830f050e1c14381849b161a39a45b0449b861e167476a944909562bba143c699075e0c3c18f82872792126c5b080571eca513a24dc60b1b3a005c3998efd16190a1e430830f0b3a126c49d8a0f1d0e0e3476789bd0c3618743998287157e29045419250850f2184305859920ba459c4104013a32a2dfc430801322de53dc37f89552b01004e5b8801316ea2364414828680271a646b4869910c2015c00987051ec9004e00988f29ecb0df47b280169ad30be443087030c163ce441180170f560dcc6b44431a9a642d42ce830f063e47c44a1893b12da283cad984fd2b161ccc8e384311b3b217438185991b39471e7428b4aa373377c57b51a597620ebcad551999cf22c5a8cbccd71675465600c801d2329274e00c801d0036274a8cac01b13e9460e384929aa2db0e8c1878ddf14262b9a85ace85169d35ce0dc8ba91ae642d28b3c4390ff542d641381b9176e20a40dc8b7d061e2e2c2ce893b141e2ea45518adf14c22ebc1d78833071a4b8484d87430e823f0a49ec9cf127935ce34690b48b2b16546b9515d8e920754613513ba38649b2856c30d215932de00f8cb688331d2420c4c7d8c4e31f27b2c8631ec941ae057906a843f0dac10f4c5b815e316a86cc02d244d42c63149480a14705a49dd507d840a4db2004c31f00113f5600e91948cd319a499649f3813e27ca7dac5a929a11e6e346879a9967218c6594ef5861e3bd27d9c2fb23493d4e3ba91fe9e9f0c3cab24ed38bf24e72320c54d0c8121661128ed28a4f21648e343878a4e0e1a78dc36b1b4d17962ba85e49e2f149c9334f0b8b864a4a52fc45f14bd01b6156806c9d1f02b405784169c371d8c35b42b58f220ad43624e038f1e2f020dcc827037136d65b88b4d15e236dc59c4d5b865a33069c4890e97db3d4c5b841b9819a06e43008cef1032207c42e8cc106de2fb2660c1b9019a180440f881910ba33bc66083751052491ca6b4cc183721804066881910ba33bc5f64a27886a099a129c26f1c2506e606682530372266e4308ce691e72ddc5b88af11672264c5af8b0b274a041c25588791f6a24843fe957e90ef07bcac447d98b4a23ca308c1e9251d13c62a486b48373094c06681b9037b21844aa41b984a606e498881bd14ca2b8c5bf8b8d16662d2458081072a7e3f4c856891d07560eb44e88df129da14cc4ca41bd837a21847c5920e837b21849888829037a2dc459d8b2515e60fbc1d780e5065a243c5eb8f8b1e2d06f69888287037a2cac5a08af9075e0fbc85641bd850e167498884f1163a2cb457483ef037a0d32278c59d075e13c45758b430d1a200c48c8dde89e30ebc2ce886107de42b457d868d037a24744df84f10c162bbc2558f8b1c722b9a278c0171e362b9a143d31116ee29145618a8716462ce44c98b792a0a2bc41d78ab1123a310c49481bd13aa30bca2a85a3109e06b413686470c922f12129c1b9019a094c5d58b7f171a2d742ce82870fb22d745c68bab10ba33047308b6f16922c0451390e516350a1e1298b33171a2dfc5d5882916ba0e8c2ce86111601094e0dc80cd050e094c278836f1cc2207c79b860b0cda1864a78882918e23d3c35a44f183720a1c1298e0303720a1ca368253819a217466088291cc2289c7c7825316aa2d345a78b3515da2d2c2788b0684a739845138d5b123e55f443b859d13362d0418a8252944f07bc1bd928e9337356c48f8a2729461ffc3cb899a9ab70f7c1d48935142a1044976884905ba1ccc858487796ee3c3c6ad4287819a21dc6da82871c362d545ac8b4d163e1674187800b06ea207c3058b4b09564c248c14e1b850e51b243bc829050e21dc701cb35209e2f3a43bcf1d050f06e4066885d198221dc95b88291b6a0a1c52a8a9715a62ddc5aa8b2b19862be26dacb7114922b1c5458b4f164a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3040aa8be0a54f0ee417592a70821575e1f293d11c9157567678b1caba73bd459855d190ae47caae7c6e926dd5646ac88b7cab772cd45a98aed062a56eaae6d2ed279e285458a8b11161211448f3513f854e0ab422244d3803a134a1a7d30d1cb20d3a0b8c6e92131051e0b88147227d572e4f187d0ab931d043a1889493b7007400c801b13b5571e2c187c8a4d31d2c93455c5833e10526a4cd4906a5570e0ec8332ab830074a8c55bd8de6390aaddcb4f16ae2fec34390d0a29f2dc459c8bed229e36d2adcc96d0bbd56d63b887f4a9e71b8c36b529380324a4a89dd1c329e644eaad8c205048556a634395a891932f8c4378df9119209ac1d58139073956ae8bb8d170f961f2492a82b2ab530c349c055a5843a504295ac041007a4ad4545559d808200f49d38a8aab1f563c5ab5597842e27a2ac9c477197156465b684771741563e5a591e716a5563660f81ed00fd562e1d28beaab0f1b9460c434fa1f60d3c871410d807a0432ac1c6f3233952f65be8b7916ea52f45bf55818746409aa9dc6f52a7555fe5b88b7b16be3e345bb557182622aaaab6c6ed0019478655991e1155d4dd603693749acf2e8c6b38baaaad72e345808b332b7a2d22ab4c1e90d7530563928c15294155965da83af165d557e5d886871745557625c84628fb3015428144d78fb224fa178c4a109ae0bc27bec2fb1ef9556e17e81eb04cd555e02b8260aaab079c35b4ab5956a201aaa9cba3166648dc58d531f998a261435a8f63263d1ab63568010aa9b1cd4854554b878243a2aa4cbaf17421cec5db55458772439aaa0c011104e1deaa9dc21b0db54f8e23086d6a78708749e1530596ba2c6c5d1930516651e1e9f18786aa6f1a14a9255339b6e54c61d4952d94222472695c3551a564fe2a92d51b10024392850c60921410e5637e8394aa47546c25587fd1221547e2468ff4aa3712ac10281071d8638e28cec7b3233954662648c18aa1730747fa81f300fa125a9f5c60127d5541e10e837526023ccaa82c853103151964f484bd0b1a5192a70ccc508c23062a6ac6f3043a0dd406e86dd18263cca8e5c013239600429dcd3b9143d534e40d8661103d534639986b52925531e7108b44a973217c4aa54b7844a1b6aa57cdc50035127e2a4849ea9531ccc81554a396ba0f945a4549f8aea15e436b51cb8a96472aa46c2cd05921b62a44c65f0cca2062a40c2cf05a61b62a36c61f17b942068408ba2a7474e8c5bd546b898e4c9aa32c60b0a0e094440f546388a21aa41928940a89f19ac40c541d9b1e5072998d331169151265b5878916d14cc65ae83e52661511623b86871bd1510e60c8d4f18261b62a1fc2d90f71011e02380490db92f1e2618bc6a527007400d9292a83b414c5b453f596520c3459f53bb8dba1b5c16b87b8a75f1bcc10d86dca74b4fd453553a38f122de29c5c3751e65306636e92ff0dad23ce37984c9183223ca662c5730ade1b5a4f4c6d90aee1b72479c4c9008e1b72363d50716cd06e69868cc48027004c32681b88287507465387308027201447980131ae61b1c430837913d2050a24dc8610c16253c24d536d8d1a1c9a998d46b17694cb61758b049d5f3abc72448f3900a23cc0098d730d8e42f40a153198b22193c3fc82ff084e0b5433f48a7914e2e727b2c70500ae3d928cacfa12b4e0f9498c427f971a2dfc5d18b6f16662c6c13f8b00a28f26b487189f72792274c8ca827f21f53fe68568b0092f7008c7fa48f3900a004c0dc8d730c9e1944363897b0286201400986c70372191402b8a9111e620a47fc8b891c8a2e1a7fcc59d1ff2451a662c375198a353c1b1531fa5d61ad42a0807ea5cb4b9459d40eb81d62e1298ec30d1bbd4c5e57c8afd000e2bda2ebc7450bad35e66bc8b54a61348fc20952eb8d720aac35a52e390422d023c3d4930f0e2e7a967cb2b16664cc4594529d94b22a6c56b8bdca53729445498acf17b94a4e02480450bed49b65998b49061a2ccc933ce6d16013d1e1be885f1e8d494617b821904c9420e5d590831745491e3fd87f1059a0c0a915c8010061489e39d8b2ca3ff046498651f185ee09928e3c0e502652a4637f837b1521469661c8d4f1a113cfe1ba8f3e9e8b0dd47a2508197622ccc5ae8bb521022c6a178c2f10bed465e39a8866a2df01348b3c0e52509446630190a18e122062849c68507151e1e5cd8b5316222e8c3c38b9c8c272d743098bb49e6b1dbc79a4f6380f601e43bf4f4180f207c460f4e7d8d76004435b4de5895a52ba643c6f722a12a86020803d007e43ba259d0a1096527a630586fd1045050e0dc86510c9e25ec32281432a6a209c4f440eb81d62e0a4f4ccd7104355b45a4414383721944327897b0c8a54d40dc86510c9e25ec0a1882092f70de44308ee927c20d843318aa12ab5050e0dc864f06f22184328864512f64f2473e82f90f5619a4224934302863d8a4bdc1b90c9e3d0441386510c8a25ec342911892f7167466b8b49167e448c59b82f92b6611dc4c38de512f6350c03d85970f0a1fb4653949090430de4430919505f2208477493e10cc6111a410c64519ae2ce2363c1b90c8a1b1c410908d108d20866b9869916462c9459581b90c9e191446c882110524c44596868d13d11b1e0dc8b2b1ae6193c3228b290d8e2cbc00390928d8f51bc5948b23164a16745958861104e) (ReplayFast.packedGroup 6 0x1c0c37b89d3135258949e48cc72771589697e8685040a12ac6b289c512da26b4a8d88011221588eb108c5721f532f63828cbc9cc7081418681072a46398c56a55fd8c1257f2b10d61f22460c3418f801b003a00641f793a5198e4f244d68ab1123a310c4d18827260638dc19680d722e1587eb0f885f12aa1bac00a95f4ac3f4c3472c840106d1331e2fe8cc6ac37012472c86eb0db94e9600d801d00320124afa86eb274957be30595eea5bf0f9418690ea93df4b7c4f755f580263c02af7c7032185570600c801b198d14062cc8500ab17168c349893ea58f4b1c4ed501b86d227c269ac5ff1a6930260848c090d961b243c8901a8c8705ac32154458a86152433f5369986603d483953638bd6064c60c535986f2403466d8223135d3e9e9b48fa6a6af3f34966d3630db93ea65dc84c5043a1ba44f495a526b2011c1ff935723fd059696680a31f5219e43408165035148962bb8506a31f0dd448d494f90c2182c4a750cf901a30346c746ad8d5a258282ad055219d45c63039204a1fb33cc87e514f874e562a794c2231b6b4c041b04d95a7c633146ca49af943e033c9dc484180463f423e9c02308ba48923bac85110861dd4619877301ea17344d780230931047e4ba92c281f30a643758c5710ba32ec72188191036182c30380f90042008c794811f104e209444087d30e661dd442089af01ae321a08fc6eb197621747308e4301f2008c91284a11032181c305829918ae047c3d386d903f2089ca4687f30e6620a459e88811f1e45c4b0f8e21142a248c4b6918f154b2a142ef411f85321bac42e88190c0e03e4011860b1c86398465d8c571f1e047c8a782d1154a51145bc8b751b6a464c71454e58f0a3ada552caa529c9047e618811ea29f1bac42e88190c0e315c7308e4301f2008c91284a11976453c14c860b22e25116a978f8f0db207e4113961f291a285455287f325ff1ccc419523b92222bd28b8cb6f16022c6c5a48b7f171a36e4026891122e2137a794c0f90dd621747308e430046206c14c8c57067207d491e82ab2a5e1fca618cb3507522d22552c3a90e1503e6375885d1032182c7218cbb18ae2a9407c923b0dd621747308e4318ae32ec40c860b244a2a9626493b1014a30c207cc6eb10ba390c73080f924491c2e5a784e78b3a56ea08fcb39167e2d0c59b8b4929ea11dc55240f98dd6405c42e881b1032181c7218e611976315c00f811f0dae1b743c287ad25fe07e427387d3288a19441fe80f9068a0e84a4d95f12b8204d47c78f291c422474494870aab83194430c866f032d53d67d08b4881f3034407c8161032d5116375885d1032181c62b8e431036007c3e9882aa7b32e3c5cc873b1725488e5428b809b732dbc23b8ba2990f2e3c5b98b93288a2d8a3e9c7d3068a0f341e78597248d1f4e19b80f902d2210a273c7850dd6217440c86071cc20a6462b87d509ce30cc31e81a30cfe19147c7884e89cf007c88594f5055a0f5a14cc6eb0532008c0f4902b09ce53cc3e988190c16181c60e44e790ba1bac14c81e90d7239ac6e2802318ae20642738c1d1ffe4ec42648c318f5a4f6214cc85d05312206aef8b7285331bac40c86072c361bac7218e612446117435a877d0986118425c8db918ae0a6436c87af0faa570444087852c2522063168c308533586c3758e431cc2488c40c8db91036117435c86b50efa1db439983350672071c64384a118ae07e41138db10cd619dc0b681352bea220414c961f12563cac79388451c423cb4491896d2bde177c0838aed07522c02af7c59d169a501c5bf429994f628e455b8b39166a2d0c5828b4915d618741d488332bde2864172826b05312206b108b39166a2d2457592e5106e0ea47c78a15143225f467888871c8222042ef5621ac3e28547958f27108a3884491896d2c422bb441b8b00abeb57d45c65621820e177c2ce883116fd587e48f961d9f1e3882b0dc6eb1cd630fc42e8e611032488c30593b1099236c411389e89b6352346d85223a44653cab0cd4f30f5a561a41bc3a9106d4a1e32a9286ac2f1c1447f50439c76360c05193649f570c3482140f78bfa03dc2e485cb0a921264010845d1f56046c0c985ec81ef17f4b0b86451f8a308406793ff01ee117403d8498ac2f17f440f837d1e4d400e49a891f1e4e400c7e956098be617b40c99608ac17582c9b250438746410c703560d8bfa5832b0ad577165e21c45a25613909258465a883e51679583e429960e9c7717f471d560f8bfa42847ff881d0dfe1bcc1bd83752c1b4e34b068e3b9c763082b06c5fd2c12582e05181931b063f12b04d36502361724010863f09314e362e593ff019e0084610938d0be5025e3a38096ac0f07c403f5605837e3f42b01c21d18a558060e9874520a957fe25284a9178957f642f8d36a1d70ee487555fb8de6206aafcc6f32a0d57de71685b6abeb2ceca038b4eabe71184af8ccc50a3d57be1d483df142224cc208841320d606745f54a11875228429fbc41108260b7c9fb55ed84ca098c17d81f6abd7343c5dc95e987f6304aaf3c4b9090e140aaf2c6851c4d578e5cc8b91171e001c5ca55e19f6601faaefc59d1701577610d82f504c9162625e85890a05504e9a1941300fd576e0f0821504c5552e799821d26014ba618992e8936f350c3db8cf30d0e26dc7148e772a95576637386b497c3)) (q (ReplayFast.packedGroup 6 0x14ae3009504843f2d448ed8b0e8093214c3ed944e80730de465740258a96171200ec36f0681006e5a191e7167d006600c8e5900360074986803925fa0094024821e893b18743a0883088ff49a45f540498f0a4be2012c047004a438c00e801b003201241ed821107de43ec4f989f08093007400c801b00724bf40248a6b1091087e24e88488073007400d8019261a396401c89f11c2a087a183c04d286d087e00e801900364b849634039808e3a3401290e3043e4bec40789fd17ae2814601801b003a00640248997125e00e4986820507ca496c1ac89b30ffe0c6468684d310921b2432285d903021e8c9e48bc10bea383c25285ff13a5087e00c801d00364abc01290e3008e3a3400e801b0032201c4fe8bd7060e27d423f84e9043e27c2274c20525e511fe02389ff19e643ec1c6802521c624a4621801d003600644cb80391c6e084491a8848860f011c746802521c6201c4fe8bd7140a300c00e801b0032265c4978039060e0814269847f0ffe0c6418b8de70f4626b4274886f11420fdc081835889d3007400c801b060e11fc0238e8d004a438c1028807140a300c3ff86c900924c3425284ad13a6311c9e4447f88fe0c1a269cc410f421584365447f804a438c02395611d19100e3ff8311062621bc7fd88a10f461b12183c01d0032006c4f883070b52011c746802521c6201c4ff8929188633cc4cb892f043e43ec7dc87ff1c6e0844a428fef1d0e4934873814912e50c1e0238019003600744d18e8d100e2814601830719790d3e30290c2860f1afc00d801d003201249868f4b110a19142e993c9188e14aa028c9fd17ae08145028c030d8a1ffc1ab835302fe1a3c36591af19b2341475581070212435c5f1805121e9010e1538306804b010c97d801d003600649868e59093a00920dcc9910a6e37e4310829525dd009600d801d003221240dc89f9004906e600e801b003200e4497899700864bec6048d2f03724c0c88d847f080608c41a7447f80864bec0dc9303109211fc97e87a3181227f4692884b1412221c5eb89ff1252007400d8019132e24bc01c84d322460c541d4927b08260e6443a814719b22f5c5fd810710020c6418b90d70bbd134e0dc9303181234bc02192fb003a006c00c8997125e00e49868e5906ce0db488d90fa893b0f6c1f2901a83734c3400e801b1cb2006424e89f11c2a006c00c801d0372009402192fb0092396476086e109d24bf20dcc04325f60f7c23f92fd25c206e224ecc091412221c023804325f60f9424e92fd25c2276c2f384d30eba24143c28f0110ae18ac00688430fe60e8496b49059d6e4bea2f3c22b25f5127602192fb07ca007400d801908fe0094412911113b511fe00d801d0032012472c86ef1d821b6a14dc29b04c1010e02193c918de4a4a021c01d0036006402192ae80eb0c043838f38808701d4268801b003a006402480431cb220b44fb847f0dea1b6c4d18785108e19143248647120a1ee418088630b3221b42f387fb0a961272482c01d003600644d480471d1a201c5028ebb0092265c01c8e59120a00947ea8bbf0f921f2c297858323922f4223fc04308fe0c0443185990e0e0994130945306ee07da4fbc07525ce1c040238e8d100e281475d89ff1886006c00e801913b6268c8ea89f513ee0b741809271004901d600d801d0032012472c89d300ea268c60489ff140a3aec4139303198e192432393f3188633cc4e88d430036007400c8049132e010c4978e5913522ae43778301283e24144fb837713b626dc87d4ab9880e08c4986801d003600647ea8833157227c46aa8e369573011c7468fd51066007400d8019135200945df8159132e00e46be8bc1113a25dc4838ab90c4201a42c091909573011c7468fd51066007400d8019135200945df81590b3a0b8c55c49058dde241255cc01d003600644d48997125e00e40128fd51afa20cc55c9052998f006400d801d0092211c535c78514d5302602388071d1901d678089d325fa12ac0238e8d003a006c00c80431cb200344038a0513fa300c5eb8cd900ea134c180826506ee0dc487d9123135a3e8c0838ab1108a3cea03ad09b0956265c49780390f1a35ec79d8de51092192460483db00ea27c265ec82913b527de00e801b0032010c72c826504c20ddc1b881c721f6448c4d689ef861a39b20dcc82513b5011e02392fb261a06e487d91a522460f9400d8019003a27bc01289f9109106e64f7800b0372448c00d8019003a27bc01289f9179d205e1878d02808f011c430881913ee4f2402388610036006400e89ef004a012491489f9272a43ec1be837321c6448c4d68107102e274c73192fd2b0e451c4d189611052550240bc01d003600647dd86fd25fa26a41028ec7016d011e4fb801b003a006402486070c16011c40b8cbd2b0e1bcc9dc9146808f007400d8019008e32f630395f493ef180400e95c093df27bc4e9801b003a006402480432bdd27be4d6801b003a0064024953713ee586497e93a5198e4f2465e92fb2c3e448c4f790e321cb54943fe90e4aa6f587c8918cbd25f6006400d801d274a331c9e489ad13de438ca9b961b25f927be00e801b003227bc38293a5197a4becb0f9123003a006c00c8997125e00e442e860710460dec87d9621861a575a65ece59003a006c00c8043197a438cb0f91232c4243ec1bc80f92c46) (ReplayFast.packedGroup 6 0x3c1e8a2891d234224fa4fcc9f91649330658e8b0500622ce24d6c049248e209c4408cdf104a229c4d68b6516422d7c5a58687198126b60248827171e337c4d68b071606423c1d18f06935b337c0248825248e229c3438827110226b49868b2327123da2986c8271102337c0188b2699bf209c440924710a2206c412804906de03e47878fe506f23e3ca2095bb19be0c547ef893f123a55f266fcaf315f62bbc57c831519bd491e4288036a3431a1c5c7516d814602843de4cc1998245b2847c30f16053c1e5738b0b161a468458149ad95da2c7c0188b4c89e72c54584945f1619035606a809a8227423c59440458226011212ac3ef2985012637b88511032012437b876d0d6e0a8c35a88510c0e293c42189ad1036095421681f3248e008ca1940498eda1bdc42888250ff61fcc02480a10f5e0b6416b88270d6a1adc23281c7135a206465d86070cd62204a19884300420e8408e836926222c9c195890f122e24ec65894731e0e16da024c76d10a21bdc7c287f30ff6209435a89ad10321ef427986070cd60122981c2d705921fca8afc6030de212fc8af85791cb14c0659091e716454bf6a1292089e6b1be479a44358fea10d43f852fb962a1cec58852f9891a1aea977ca4f07924cea973c2f9284106d6348893f036a1b227b5d00d1ed630e296bcb1725922c52966cb6b16d2550c8884e3f8c6e38fa963d2cd0dad4afe1e392af90b6210a758c0cd164d324e0838eb119254a4eade805710c2486e1bd81ef02e2099c153921aa4e3180440f521b83de486a4abc02312ad498e245807ea46b1bfc7214f19917a04ca719c0131731012671988510dee206c3b686b50d6e210c78c84970092117412493f2a4670a8c18140cfa78a008406794292ac526b64d6876d217a1bdc7a083cf90ae293c92388430b2e0f3a8fcc1ab03b503be077809a89cb1394a184e338dd61db435b885112aa315c7a38cb3197600cc3d789a912f50126375876d0d6e1ad44288033197603e4719837f12f6088ca8581f308ba0aa415194f3108601243fd51db83f225ea8ebc0d10681464622e93569a330bac1d483df1a3220427edc75b1fb5451e0e087309ab313249d88d589e133c242e251238aea064c00c4943ab72250a890c6ef21f70db4aa54fd186da4c049e94e978c0e30ea572c89d120e2b926c3c60926b525ee4f486dd1fa251a44bd47ab8046007c74b86d10d6d1ea63d487ab0031106640589ff18862744072874921f632e46c38801083143ee072808f0d424ba4199815922c9438e37a83752187182c40f447f926a285417487c708fd2a165428b511dc22cf2237ce0f08de2faa80dc31521a238827c4c7b11f113f561dc92ee9f47131ca4f8fc48803028c05284009ba31bcc37f860700261c1441688252a1e29345658b73172a2d8c5c88dd1171d3e6e3038e370b9242e4078c0f1013529c61b79297014206445384f3b8f460fc442445af90c616ba6e6c829026e1cc214dc41d2795077e0ef829b1b993c0625c848509fd3b1e00c822104f21ecc16d4eab84423e6c36c4e8d898a3a1e2f686531cb317cc9b185ec9c6f4d7c9df4e15803219542f881870cf519062e493750c8136a635b86b503e2125403f4d4981ea18e42e44a279f362ab43dc85770bd91da63c48afa85eb0aac0fa4247a06e294204fc09f0ed2110417a8247128b1b644f487b88ed306242029442813f1124221824724c61b62036c37700e2152c2a085470a9a3ae4a80806d0ee61da41e3833f03c2026caae846300ae130c04f95dd0032216c0d293390885027e1bb83c7067e071c3798827013d1cbe3c48bb2813f2e5c5c78b93013b2b045ca406d80e2152c2a695011d720ddc399809d074201b410b81e1038a25143bd872f01ba027a4a2c6ef0602097a036c09d074201c42a58eb90a820ddc04d955d00da0cec02b8945144e1bbc9194a278e661dec04fc829013d25161bb86f3144e339a12bd3e127a5027e5cb880713fe33cc4198b98813b01c42a58eb90a820ddc1a0833f01e6071c0f0809b08c6027c25084c327f61bbc37982570ef620a44a28019034a10fc1fd809c928b4cac04ecb97100e27f45ca8b8117322a945c787fd2845026e04d809c813f01c42a5854d0b8a181c038854b1d720ddc2a0955d068203cc19f81e108c64fec02b95dd098600644a2809e954b3364552409f8ef6552c414872d172e1b640fc880713fa2f5c6a48b8080e30ddc7d2934300e1027604f809d003135265428879167901b61bb8341257e01b42a585cc9a0754c4b0e441982b21062663c21d0dde416265ec0e503a60c34736878b14b532763d787ad003131be33f867d0b321832623cc7f0bed304e88391f91781302642d8c5508852f4625e8f94957314bc4da4a6b96aa2d046db8af893f32bcc5868b6116e200c45c149f7862a2cea4fac605217d27ce5eb8cd70baa3f4a4f8c6e3101627f45eb8f2b0f0a35224edc4cb1b0600849ff49d3a242407a4d6c76d057526a60df82269347475c5ae44e99dc630142744997ab4a3ea410e8bb9182606441b2499186ea1bfcaa54973807a00fc56a8a7a9297211c162884a925f1bac379800a920b074c31b894b0b8a035c2328da88fb7004c59e468f9a0a36647258c9d09bd19c61bc8861104517d637e8a0b09260e5493585090ce2455a2f3cb1506ea2d0a2ecc7c3082d))) (q (q (ReplayFast.packedGroup 6 0xd7ea2189e9293e0d7c9e3443f878a10fa54cc195288528b637880768f7320a4166470b859a1c3a2c6c0210c0e0b3424fc7051875027e1668705013e008441394350f2e29545698a970c0e45c442e801701ae4adc4118b5516820dec96f9346859b0084413877b1b9e0b32140cf4b05022212166c8270042524c04f858d06f60dd496792e3061a45c44b082cd01ae11940758ef5093d16360108607103d127ea49944117622e8c5da94351756391477285d31fcd0b3631386070c9a23fc8aa42818c8a12847e2409f8042181c04f4251908257b20a0cc9d0db503de132826310820bf40fb40dd87ca2c7a04fc09f0f0a4a7c1ba87b8813f008494f86f301ba027c07b80190db21b5c10b84b90136050431386511e1103de25e86db04a2163428340dd804203dc04f80dc81ef4a7c1ba926f0de603da06ec0210de649bc8b889610c4e44c48d586191532527c3289518813f086c06e4077a2be355a010c0771e8e004c01080770de632ea010c02100261bcc413828100ae027c1ba821d14ce372442082a303ed027e988809f169a29145618a8716fe2dc4578849f1645027e04f8b1f15d2044c59293351639027e7c79311013e0b345a68a4515862a1c5b88af1093f575c59c42cda6221c2c24f80e5059a3e8477a449f94de2aac5168afb15de2bdc579911b21d61a1c39d84770b3a518a166c3b901ca377c5fb8ef5122640845c3428180ee004c08ac60b1879027e1668b0080ef00840098827013e01dc08a90e32926127c166828111e50b36aaf82d1171a2d747ef8b4885030a04166411580ee027c41394930042045416688f30502127e24f8afc91e72d349d18eb6893f1da475b8aec859b2c7c8458eb68503039477a4115a9262e8caaf8b7f16020b445998db91bd501de04f807700261bcc300864d1a8e51ac9f5811507fa006410d9481291a54bc16d424d90c233f204fc86119fa004a03bc8f3104e538c00988f30de601dc5e38f2a80ef008441394930ef6004c37982cd1ed6008c479849f01ba1b5c25c821b15320a0412680572116027c13382dd178e3e3c8258bcb00ee42ea5e3c86119f5027e84593110de6071c9bb8bc72096218404f4bc797960ee4744424d904e0df4124824d07a63e3c15782d50c3204d442494672115127e00982cd11e61bcc3c2849f275e086ca4684b900ae09943dcc37d1e55127e00986f31ed62a643dc80a3178e519424f94a50c3123ce00986f329aa343c05180a10f710b3600986f30136565c10b86d90f720b34a1f80a10026026c10b86f311e618046298d4700ae046c1ba826491e7004c379809b042e1b643c2959711e604744a783ff1e550086010837b002649bc3798e4301f2209c330860b0cda218402b932901363dac79b86189ed7145c7b5402186f6004c93786f31c8603e441380210cc2182c33688610c023cdc30c8cc509924eea847c60b00ad41a68348b5880372d1400d8b36a11b0dd494f506997122bf45a294751fbd3dae7b593e32be1412626286d69ed715cc3dc94ab014253821e8c16705520cec1e84f698c022e02797c6bf163e42346a94ea3979a0ee4b008a149af31bfca0a4cdf8146069432a854498f335e45ae49ada60a2ed2482cb2f26022ca2428c01316e5205e10b8c528b7f1bfc29543cd8dd6217430080f906fe208a024c8511d46012463c860719bd01261e6882716e616fc41389ad0dd61c140248905171e2c3c5c88b51102e2c9a482c851120a3a8e75189ad0dd6209c5c84ea3904e2cf44d686eb009220942df88270e0a2c3c102944107de406a66fc3cd1e5d32de8348ae689eb0d8c27a8360981f19bc97747758c7631521e6c827135a1c0c5b187751d46209c4d686eb0e0a16a4381804910a233046a586010b5216fc4d686eb0e0a01241b79185104a51041c583cd01324d747b547758b7e209c4d6870500922e3c5878b2700622bd22dfc775135a1c0c41385bf0dd61c14024885119811dd64d686eb104e16fc5c880490e0a22043ba8b2706de461465b93b9037e403441283db0f174b845c94775904e2bd44d6870316c601245c78705161e20043fe81d30eea30a43c58e6c8eeb209c5b985bf90a216fc3ba89058c0e352a3bac6071002209c4d686eb0e0a01245c78b0f164e24145c845bf935a1c0c37580490e0a1ff42df88271e0e1dd44128f8f0bfa303c2508cdf16824b845a14cdf97223e3c40087fd19be2fe49708b1499bf24846018cde981f17b42f9960903264d942e54775969e2cec5868b8529ce24846018de7104a4dc22dfc827135a1c0c3758705009221446078f071ed22c941bc8d23078e0d042df87749ed326b438186eb009217f477b960c9e0f20043fe8b63161e2bd459e951b1721303e4128827135a1c0c3758049063e583459e8827135a1c0c37587051d463c1c5b08b0d170a2e1c57981d3009a08146078ee29e0f2d8c5878af51cc62e4276ec47716cd3a8e02491ce99bf38e458749ad90a2206430389ac99832e3c5b18b0f15ea2dcc59e8ea3172126b642888190c02337c413888110a2209402489ad19f64adc9888f8f164e56ec8948cc116e2412407283a31ab533064408b931e0e2cf24d6ccdf104e220492388250092229c4d68ae915e22bdc5738aef061e1a1c76e49ad8092491c413888119be27e4428881b104a229c4d6837326222d8c7838cc1167d) (ReplayFast.packedGroup 6 0xdd4aa4836d244e52cc4078df5140e14dc69c8849108e0f6c1f38647279654e407e8e18995713ac54642f7843a4df43768019193a0bdc2cc87f489df08749be86ed1e6632ac0c88019193a0b2c928953b09de1fd275ecb9d0e862b3c54983492a4a05bc35f8a8d0f7e201c5028d051092211c1ed86472a2e101c75e83f129664bec0498c5b009a4f529fad5c10e762a6c56b93f5174957065498acf17364fd679d8874a6d71fcc7c287bc9d872e6c39d8ba489372a3424d86eb2b81126e41694c329662e6ca208a8d105a005430394f5002e4bec102849b0aef48b41bc952508ce041ca71951b09562004877449b905a2a34303801700aa4bec00a94f529662e6c42f8b9d0e66489c9fa8ec32a4a398ca7187030b3257bc24d85770fe13b0e102860726d64e3471d8ee301fa3b0aab0c6351dfd47e6ab0882d0e662a34ae095490b32538c2cb857d10c62e743a08acf14a24ae43f992fb05ba0bfc03f880d028a2814ae48d99129247e47b9956f809a52ca8fccb9d159e29440a295c911be2a342cc94e3101a281468294b325f62e743a1804d1f3e090cadc91f8a513218c64e92892add5706ab08cdd2966540454680f9244e56e6a92859d173a1d043a18acf14a22a4c1d7830f1bbe260448789130c3e2fac6749107204155865468863105a1cccabe95b9098e55bcadd85e92ac22064aa45561951a1ccc43195b9098e55bcabe95bb2aba5582addc82d034a13142e892872a9256ec9ef819707fe361441555bb905a53d40b78acf1526202c4fe8bd72aa20c5466b85651ee221d2adcc82d0e662a34abe93272a9217dcab081191c12565e64e9049022d55f643186530caa55baab0c82d2ac253d2ab7cc9d00320be43f9556181fa202c4fe8bd71fa5557626284c7023252bc08b554b905a4f62aa0cc9d0fe954e6a868b9d0ea24a72a86c7430e764a6a16ac8630b22543432787530a260b52a9bc8631ca21d4c16ac07f05aa16baa98c73b0ea22b5c8188ba4915319244545525970e1cec5c1550196f21cec5ba54e396d21cec5b254db87f20fec00c54d5801a4f62a62c5a92987004c9ec5227a44e2ca2a59cafb0e762bdaa55c8632686110c22081a705fe01faa52c315267951ce376858f0fe14f26a2c934d2a294aae2fc93c89e63152424c4c4198821e84955486b940a300c55e8a09110e21ac4ff452f80d214dc297846f204a3cc2a33c4770ffa32546f781d303aa0734803888b1bf214dc29885bb09c603940275465a47e0682a31c80719ea0e32a2fc30d24f5514e3d08c909edb0c341e08f6d1be532fe3d18cbf07d9490e34f9242a89f214c019544386ea265aa1dc607187933763038cdca34f071c8d354338c0e0ce40f886b326be173aa18c6b71b5207c40f49128a853013472581f91d823afa1f1c3e303361052a11c36f06c230e40c89354a8430dbc111942084ef25849af882b03ca09dc0e2542186c230e4a0ac19102394ffe42c83689e7b181c914925f1a92407c2a18f3c87171a1c1c553fb88fe2f027f1c04d1a0a1a3c7f1881097bb285c26a8bdca5ef040406d92858b6e4bdc09751db809a476c94253f390c200ca9cec4bf27390c2613b82af038a0b2418453eb8dee30ea9f1c465271915ae2cd80a30ad650ea9f0c1cd20260d2a9e8c9b91962394a46bce7711ad4f2e10e8368a793131c2f653c78aca0ae444e53c58e92074482953bf830e4d929dcc6031a4e01548288e73097e19949934c0d900e303454e53af8c3e038c6f14453901627fc679861d08a602ca9d2c7c7093a37e423e927f109121ae43590319c7a54e25eed35d26ee2f721dac749076a0754818537787d23c829aec79507ce212299dc6450bd655ba99cc6e92bd63af2809c7fd1002404a237d07f0d4a1a8c0e6846ea66b3c146d453298bf2351c32686270cb252ca986ca15123e2f3c54a8878a60b05f40c194daa43b3b3c90e9454a603121caae52ef834a19fa962c4bf0bfe3a1a936c04502360352923c3712a953cf62cd85691e7940ce3c49032a0070d248014c158e2e30528e7c3491e5534ae1868d2a97c300ac5f04787905a1e1a6bcc80504211c2e385800c8277008c6bc40f38c6e574204dc0f30135046e09d809a822f045c04d40bb8176026a00fc01f0235047600f811ca3032c6c9db8b6ea2bf2c0458d8d3b16dd43365998b4916fe528c936830d23011d8e86688291e0a1d8c39986390c0e172406b9145173145560058b26a29320a48668b270eb6002a06ec0dd1639451677a8b269b0f1bf46c351298c723e6a887c1e9038943f633d88150cfd43363b188290eca1d6c86694c52506206c4308b991cd6433476a90e3838e2e545878af516a234645b150cd86f20dbc5c8914917293f7e5a48b8d19262c02182c449060a110a53eca7d1b1a026a7d0ca051d761f248f48847144221227bdcf21113904fe09f809a9eeb184407783408427078c1094f6b8be217dc2ff84ca9e13002c5744e8b8b3a33a20dcc61d0772282444389ff188634bc9f8889d017223340dc819e9b4b00643d88da49d131ff441885ab0d450c16165830480a328144fe805118062f5c66c907d1c72042c3fe87ff221e3a2c7b888a09cf701b40b84deb861a1a1473d4d57840a23bc48e89bf047a49ec7c384d318b533ee9e88f7498a72e7c87e92c4978f446c1dc8f7a93d3378496f861b2199)) (q (ReplayFast.packedGroup 6 0x80415c8090822320b4546808929ea1afc65587bf056204441ed880913fa34bc5eb8d25062a49eca9c80590766408417b4111951a0be405080a5105a0224a7a8733101227f45eb81112a4a09441fb945f1096489c43195590c8a165c76d93d92686147c22286770ce6069ca7442f795362772128c1112a4a20b454686ef1012281c69c89ff18860be415880a10dda538c97d808929ea32ac39988632ab2165c1289539028a3db403f9227078611140cc86670cee19cca599367009a172409980e32a010946416808929ea0fbc6924111905a2a3437782f905621bb4a7192fb011253d465587331e4655642cb81112a72191c4048a051b32211c88294b282232a344318809140e34e44ff8c43028a3db403f9227078611140cc94b3020e43da044ca8d0e6620b412881112a4a19641c29549101202244fe816f0c923364425817f0bc24f6425082d5227a0062044c089151a0bdc12884eb25f632ac4048a071a72129c9138c19116a54e260cc805042234925f7c3c101c237cc0a98daa894f2a3417b82510222196427592fb1012281c69c8a051b323414a928089080e32ac3df836b094e54e403294b3009a2fbc0e38f9f189600fc62d4089905a2a3417b82510222196427592fb070a55240448809140a281c6828d3920be071c45a922706d652cc5f7c04d067e0d0c1d080d71be6279e0a98132916b0f0445a8df2812355bc1214089aa4a024404480831956279c3a1873b0f3e29447de49e79016252c5038d39140a3664041840719562a343df8a59173a1d445f588cf12e2068492c94b3009a279a32cc1112a4a20b417b8cab2a9e196497d83852a9220245028a091a0a221c9bb8c1901060b7c1f38415016a212461182c30f3e090c52c804d17dd30664048a051b32129c9bb8cab183254e41de8df299571d3c3a08b9c983320249bb8a071a7228146cc8537094e54e445ac15302ae36aca5944a7894e333cab784e0870b1964088952505ee2a3407c9227287654042ce83848cb3094465541118cb2044445a811906d2087497d86d30942094417b928702320da40fc8a8d0e6620b4aa48809140a34146cc94b3009a090c96c84e0916b22d40888659098e128417b8a8d105a216400c8369056203f4aae86eb0dde52ccaa492fb009a202469d8a05140e366469c84e1026243cc2988ccf183122d60888659098e128417b8a8d105a22d442c801906d20ac407e955d0dd61bbca59954925f601344048d3b140a281c6cc8d3909c2349442581310a6250e460cc14f2a7122d608c9287105a552432c811102320da410e92fb05ee202442586451a4a07e40b788b519b652cc91393b703a656ea45aca09110e27fc679954f2a2a02d441785371a35044632c8251151a20b41ed93df2a9e044437586ef0da6552497d8c1910120b7c4ff8a0919e6221c9e4882f0821044632c84c719aa00640c7811907b6131417b8d9d043a088c97d80bb01aa035c08c816f0ba20d2441692872966552469d8111116a3494425899f0c95367612886d899ab19649ef83db04a20ac411286d918332a344168c190dd6552260cd54f04a220244ff8a09016a33cc44393c91a4a20bc29b93092a71196612886590bee44f45e8c6530caa006232cca8d04a220b47128119022e44f400c92390a364f621eac6ef043a1b6a128c659151a32741289525105a04641ea4659951a32741289525023236721eaccd527b10946546825101f2489c2e882f710ba50eca80859d070a0dd4afd4251905a2a342e88c9d02de1e1417b84d10d7e552475e873b0ea22a6c56b8849108e0f6c32383f1114231141ea95210dde08749e9837100ae09421eac3f1105a55244038a051a0a05bc1a48a8d0f7e4bec6d9840718b652cc0268fec870b540497d94b3006256e217bca8d29c60bdc1a7c7ad17a10bdea7182f7151a0e1425c834f00aa57ba1a7d4b3105a2a3425c86ed0dae552470c95250f0a30641ea82f7101e01544ff89d110920f6c436834f08ca54046858f3319b6489a1c2ca8d29c61bb41c28659193a52dc00c465985ee0154a598e192a4a20b454686ed0cb2489c91e954910da0d3c23295010b3a55ea91ed5ef15191966546882d01f2552432c836b101e3cce0b78e192a4a0bdc97d8db393fe33cca8a8537105e2824443954f1d0a0f7c32380b51a37104416f95388cb32a341ea836307b621243c28f94870b538c1c2864507aa20b442583db06d24f64112865100310e16546859905ee0154a5984a107aa3864a92882d0dda1ccc32c95491b661fc43fa886305ba203caa78a09110e346ca8086051e660f6c1ff836306d20e14112809b247a0c0a799c41527b20664313867a9a37203c50488870b3a391c68d93af020a191c229953907ce10542088123105e378a6d9c3d51b3b1e1436a88c106d119662cc860b10ba50ec6d943d59c32549441682f7151a1ccc1ea84a1097a12e402a86592a923674305859910ba50ec8918db3a1ba36cc33c465981fa203c72389fd19b217843228a8d0b321bb4416859d2a024f6430286270cf6061ca57957324090f5670c82f71e6601544169525151a1bb4af7834f10da5524a8083d508ca02cc30d865927b13cce5468c9d1f29386654684ef8dda12fc70484ef0232565a277c4bf0bfe17ca17bc2f72c06549217bca8d195620b43c2873305ee05bc27783712a9e) (ReplayFast.packedGroup 6 0xfde5a18b352876549c5a0438590ba0e12063ca8d105a0fd4aa483f72a02217441683f52a922a3406394e30c1234da12dd2250f79059638185990c161fec411825b02c90fde41683f52a920224a6243f5900a022441694d5018e538c5468599101228244438a05180627fc048954f07ea0224a2087330ae24bec2d98c4107ee0fa491f8849082a1e146b545b38122553c1ef8809012202d4aa7457184620fd4048954f1012240c5048887140a300c044944119562a343df8e11188215c41f495392966019402c83bd033a2b922b8c3f50122553c40489031412221c6b18cab151a1efc94580b51bfa2faca9c8909046f48fc11b449b8caa425a063c82d0936552440380c729650a5e41785b2818f0224048954f018e0fa4424944b0ea20fd497080b50ae1031e1fa80912a9e240c0449441140a300ca298e1113fe33cc06385d1195654e402c83bd106a21d432c94b2818f20b414b84d10112126caa480912a9e0fd4a208d631956549440384ab154227fc50289fd1776426c6cc8c0319b2382c0da86c328c222149bb8ea91782031c4b38e0f0a1e11ac45246c38d920b0c3614297852e21aa45ac3e9261121ae044882d09365524048954f07ea51046b18a8d0f7e549440384ab0b4616944ff8a0519e636646018e0b1c22249c364944b28a64ddc3a88ffb20620ef44358834852f0a5c41785d10122553c416849b2a9202244048a09110e51041fa8a051806514c76c83df26124fd232cc82d09365524048954f105e02244048a09110e3a3ca2083f5140a300c7088a071a72358c54687bf28a6211c3cb944b10961d441f4857110d617be0ce857782ae36aa14bc82d093655246f9882d09365524048954f07ea358c6558297077a52cc4078a05180615c439d888525c23d2c56792128ae30fd4044882d09365524a2080912a9e203c5028c0328a638445048887140e34e44ff8d6319562a343df8ad7173a2fac8188cbf12120fa40cd884b0bde1052271c5fd06de4e3224dc82d27b2022400987330936258430380111031126e42e8a8c870b181c41142f78bfa3bda088c94f1ec9024641681112a920224a61882d151a0444aa4840707ea0224a2087bf09360054303873b0ea253d400b8a9b29664bec102809105630c340e98deb1aad094677b938c82231ccc546808910c609442cc882d0222191440284e284a32a34a7182b10602044432294e3105a212c1ed88470f0a0ac454688630e6652442cb86670c1e1114128844685ab218c18082d482232a34431880501121ccc41681110562538c2cc838505fe0bda1c2ca8d02220ac4a718599011220b44048a05180651041fa8c4113fe4beca598863100a1ccc1c283f70ae2138e27188468ae3201439981831092138e9ec8785001a1fc2253c7431e964b847cb888487ef0224a2083f51c22358c65595392a621e6c5ce4385951a0e14a80882d028a01fc9d7859d2a4a4f642ff9450870b4d7c8f942b1811220245028c0328820fd46208e111b32341497d94b3151a218c4028cab0e661344026871105620b7417f82f91f3e090c10183850fe21e144238849124e060ca9c805910e90e1614a857d0b2e1644817807f00321a840a2816f25350ac6a598809140a300c0449441105a0fd46208a071a722a344318cab0e661fec3f9936b0b2e1e1415882d9108e21246f3818329ea54e45f7922704cb0daca5541118222099216ac599267d099616a81a5151a0c04416886307ea0224a208d63070a165c2cc85910c1e538c02b8019244e203c15889ff140a27f46018bd71c2231041fb8b9d04ca0e841e084412a620dc4a2f94f484cb02244168805151a535418087332606098413281c706e228a4a7a43f78e763d2c3cb92e1159e249ca7743f581123b0a1c2ca8d060220b4431880501121ccc17bd4d50ff50b56546830110c620b40888445088e018c128c371244e53d4a5983a1061a302c6b18cab101e0fbc6f98a2921ce34bc810829502ae15c2088c3db151a20b4431880501121ccc424878529aa4ae2048c577244d0226416808929ea0fbca59882d0122552454680f9244e0ebca1d95010dd60224a7a90ad19765492048c0912a9e02248ca8111016a202a11bc2ef082904460488089232a32ac69281110102020ca9c4111812202248ca954f1016044450488871bf9044665580912a9e358c5f588cf1bf233fc416808929ea34348ca8d251092202c4fe8a0917ae221c088808d05860ae41ac8415033e041c3254111905a0224a7a80912a9e202c504888713fa2f5c5028d991a1a19148ca8d250d7e358c6558a8d0f7e54e49bb923f030249eca92841506b20c6418b81111792538a088c03f1bf22fac4718be312e2083c92c823709c211342714091905a02443c28089179e53d2048c25102de0444416808929ea1afc54687bf0e66218c95c87f125f616648fc873b15362b5c4048a051a0a02441f789dc84a31ccc546928902232a3439981112a96004416a864504a20e1456b882d011253d454686ed0dde4bec4048a051a0a024435f87bf02de0fbc17b4385905a0224a7a8a8d0dda1bbc97d8809140a34140488d2f19561cec1c2816f07ea54e43ce955087eb0fbc18a83b320410e1616a8645151a0444aa587330022094664e825100310b56416808919ae53d2048c3f501222122128c59105aa15bca9b4091a9c6)))) (q (q (q (ReplayFast.packedGroup 6 0xf7c0058cc3223643ac1ba8b7b123e2d14b0a91b102462e248018e068633520499787f4861734ec68f93b6858f2c0c1848b31058e2cac58e8b1f101227f45eb94e6858f0c245988b03164e0c2c6648b1d15d2041c59882c70f0a2c7c06e8ab3146a29dc724925b06b21ffc400831903f20b0c40589ff13fa28246a18cd919d2221c79185df178222742508e0f0db611345f38b212ada1b9c5978b2905d61a8c92b809686170c2459382c701ba2ba44148b250f0a2cc45818ab314ee2cb4845879f0f3a4214590804d101e281c69c884b287221d2184c37f16060c241858b25058e2c9c1e68bee86172ba41858b2301ba50ec19bcb2721f22cba185cb1d163e0c2c5908107009a167406e889f1242248c682896d0bbe212425087850dc21b5c0fc86eb1c962cba185c6f121850c261848013164d0c2658e8b2b06fe2c7c1848609103e1c0c1158b2e86132c745818b1f06fe0c245958ae91642439459285fd271a207c40e870f0fc200445934309965608145748ab3146a29dc5058b21009a439459285fd271a33b471d86f701fa2cbc1758e4b11da34145eb907d126e0d641ab83e307c20c6418b95fe859730145fc42c781ba2122117c057003e028c6c186e519d60dfc10b81de844b07b413041f78c02010c11781f70cba18d431c8c211f8a3edc90385ca83ef010c11788610c02497c89781f708ba126403d921f2ae6308471d92870c8a4f34112908d2b0656b2112c043045e214c6b141f7808644bc06b925f045e214c4308601264e17cc13b86530caa01ec03c801926ca126401181f7044a207c72c8375259e535c63c82cb16222e7c17582c6859753640038ea31625089606b805710260894379821904ba4b3c16e82c7861e31e41d183df065a3204208422581ae1c3c89e87850f664204a498224845f180411793270be6195416381bb26ca5582163c22f264e18042f98fff103a0dd41ae933b0e1d09de534921f2ac508be300881d1ffe010c13b80d7045e238c1ba849b0e1e4d4426386d30a8a17ac1b483db058e4bf492f42c78c3618dc4d691f51d961d1411242778c02482a117c601103a3ffc021822f08ba3c2c904904317e201eca1285430de6407c21788431ac509d65da9281176108be06b8601103a3ffc021938d12c2171437984c70d9e131431a935f0c6e0dfc28e8cdf003220ac13a87310e66535c112cef50d91010e30080431ffe207479e8d4b06f618d431b870f0376482426286d307fa172a0ddc601264e17cc32a9365099a12642e540438c02352402b8043264e17cc32986550cba4ff400c912f26ca0dbc6c081bb0e1e08949cc8a370dc106ee10c9307059609740f581e100fe122408b404390a6180491480431b0206ec117861b25c63e3ca7f831518f23344666422fa4be410c89741bb8c02010c40f8e8d098e06ec92f912f09320ce404d8543042b3aac70a41bb8c023a3447f881f1b02214c914861b0c4e197431a935f1842126407e85cb066e0ce404d8f8f04ee20ac0fc83090e6608bc16381bb15d62c0498692ec837708540dd932c858f2ed46298b44845f2cd45ae930d285d08560dd8b49186228ea0ddc359261a248441b8d0516de242c58d40438c02015c409830b27fa172c2e2935f0086126c0dd85e30e1d06eea4a81bb04320854a64404392c218d409b860126be204c914805726ce028c05085e30e1e132c0f58023045e097474187bb00860b1c39845e390a6131436983fd84ee026a185c8530c0248a4904845d00fa18d42a1854b225e373c04d85e30ca619542f584cb234a1bcc18583fd1d8e20aa2f1c6011a9248a461085e323bd35ae0038b909ac7535c00586c89a6f2cac7978b1c8f231e447014d1b80fe4d7c33c85430b8928de16c8a3699ab1d149764cbf834a0062655d4690d71166e6e3859a983333cc6a192ed2b1e2d32572d57f16f12a864bd8aa1014a028411095192b0e11747fa4aa19fc225ea546d5bd12ae4b1a53ccaf501ca2dca364d2cf16522cbc3a28ab314ee28d455084fd14f22b9460c8a8d262257541f788611f762ba45908ccd1a86274465586c9164532ae30d925f1dfe46ac06b9329228930665978aa115ca2ca43a28833076629e412c92cf16623064655939d164d32ae5818b21101216a43a28ab3146a27fc5028d431d76366459390e91da614cc2c084a10d561f4411c84dc98332cc45978b290e8a20cc1d98a7904b22acc53b8a35164618745f58b27100e3e845f7c82921152b965948745156629dc51a86011662201c4ff85f90bfe350c4e88b2316422ba4364cdef22761b2495d4aa1942a34bc55088070c022cc2550ca151a5e46d46798aa126222c741f78ccc954328644438b2f16063ba4a658f1f163d2a36594874509fa238e3008ee88cb35364a6b884d0e8a002c51a8a7715662c9432c825909fa20cc53c801507662c8c30e913b249e3f0c8f48f7a90d711444be86a30b6e1b2606d92208cb35364426800b164a2c0c50a8a1908a233c444391e90cb215c4a658f1e8cb32acc53b8a351dd200543058b2315d22c842ce8dad0c3a4f14950909d28d916ce3798d0e8ae3002c58f40f781f20dd410e80f687ef031c59f8b4307ee50ec3038b41002e01543cb8571166e1664af790dd0942119477245718c0e005c582857116760bdc58e939b0b8d15c6a1d8b410f2e4c4c23289611679) (ReplayFast.packedGroup 6 0x4840d193f30241068e90786fd0379048609081a3024e10aa0d1c82922aa048637e87bb0242049c795416395fa2d645a28db71711048637e87bb0f5604840f486b71d563c146d294eb03461cb437e81e90d72008c76a84e51b8243f2090c6fd14c61eec7c780550c16297c3d58ed510524d5c25c84bf097a058c19a8345024207c403f811b00321ecca408ebf1b9a07e43998b9916a2340c59e4335867203bc78286b68243035409080a1044e54bc9a54163866a190c35c86b709ca3c140b18ccb21f9297e2c984910a111eee3058d808f57298c8a486fd0d6e1ad40f881e90f56124402a87bb1f1e3144a7287311b9a159c30585068f57004c52f87ab0f761cc43c282d705b2403479547bb802609a4519827b201a53fc7c78c510f762e52628d04f10911eee1d48b0f05d644b4a608f2a8f571eec8a3472da6ae1b747e6872d0f55298e37e8a6298331df46d44a3b863226b6181807d1b991c6e7f9897a84a317f477c82508d9f351464646619002546a320c9750b05179e42e80368bb3182c9f543cd8c36455a166c8611f15092e304940c842b31447254127824e027c4d68bb4813f08549d18127013e422c5d6824b168a2bf418680e5105a5594a5a86cf07de244c810424b824e027c5d6824b2a1d027e0938bad2a1e1e141e6809f1d7e07e4166904b168a55dca6383151a060ea448f9020813f049c1e6809f042a413438785b3975a1a1c4cd9068813f049c5d685b3013e1f822d9d04d042a4e8c093950f2772512423b8afd175a1a1c41694930e1e1e1458b804d0d4626e46338f5509bd0f363878d810c021c3ca8787850dae049ca879421042a51d41e6882d292616cc5d6904d0d0e1c3c6c0836f1cc24e8c430860b2892015c2648477014a4f0c50f80d71bd116ce0938bad209a1a1c387836f2746543c3c280230dae412425c85b328ea512450f847f81ae22421e6c70f06de0854416950f0f0a3f3494781f1059a0f3422e86b51ec64a4477943cd8e1e20b41b782cd24e23604730860b0cda1984a8787851f9a184498f84c90802342406986190fc10b36387899a842b1c3c10a8cdd2095092e3c28b9529b2569404f4215824e543c38787850496422c303881f059a2e2482493b91a9207dc7e694311c6e131ca19864125d6166c2e1821501350b36093824b21161c3c3038d81168a2bf408387e1105a101ca87870f0c0e2584093824b21163604abb8b45175a0ea47e9930d123e38a449a904d08263c9c98f85f5092a06643228c7c8497181c20381270e1e0f3440f41278f12543c387824b024e2c54937860b25260b343f041278e1e543c3c4824b1336412c09393a30ed226b45d88ad714b22a6c3c987950d7e0bac2ec83491b02182c3009449170e01349bb809308fe23a41ed88451fda342447680fd19b2410223fc2eb01262f04474847f11e23fb22ecc70f0f12092c4cd904b0ed2049c9d189ad17622b5c52c8a9b0f261e545a195a70bb2247c2f3893319e61f1c934871b19024a7238dc1031fa5179e38787890496266c8258b43135a3bc45d845d985d624d423f83e31781092e09393a30f121da44d68bb10f261e5484580e50496176482585e729263bd22f3c8611f16533a2ecc30f01ca377c77a8c4312661762093c7890ed226b45d88ad714b22a6c3878cdd0c0e412c40f871b024e422c9c98a19110e28ec2f383e525be39945f7c12327f128ee3c489ad17621c3c66e904b024e422c38d9521254d049e387950f0f1233748258607103e0dec58a82eb06de2d0cad3871b0ed226b45d887850db207e451d94931062285450c88f1123e221c7258359024e105251dc7890e1e543c303881f06de0dec58a8cdd2b4e1c6c8258769135a2ec42fa943128921ccca148d1310611c6e38787890c0e207c66e904b0b5226b45d88a3b06de0decad38b1505d61c6c4998cf317de314c60c8c8187764702629c145077a20cca5087331b51306656b8a5921d12fbe3a58f13106528ee38787890c0e207c66e904b0ed226b45d887930f2a422c1dc8a3b1432221c2ec8bef0fc130161f4819b27f12fbe8b88be181ae3bd22ecc7c30e961d342ec907903364a7251dc789135a2ec41dc950f0e1e1e145e594a10e661f047e68d770bc6128475f86b72892119412481c7162a20440269210935b209c3f0490b9a862744afb86a68e1f1c3c4138b930e1e209c7f8470faa1e1b943f0904d12161deca49870f0f122dac4d68a9d08ee373c5bd49ad9372319c3f0890b0f1226b45c4950f0de62c5c3878b6b15fa0134372904d0ef6373c32693272746128484349ad92161e2457e870f16d6543c3798b17009a1f84372904d2b46524c3bd8dcf0ba21e2456d8a9f0d0e4e8ca3a84771bd22a747f389b917fa0c6c6588c67142e0b8c5ef883304b22f82485d50f0dca1f8482694930ef61c3c3798bad17621e543c98dcf27462bec5b48477162a2b5c52c8a9b009a21ac5c386010c9a4c9c25084df12b6350c60c9229145d21ae23b8dad0b3a187430f890b142a114443593c51bf1242e89d91c3113a3f0c79048378c0e48a23f0cb950f122e4a387c6f12a1d1b4e3038dcf103d133630093270be6195426646cf875e4c722f5c4771539178e37286b48a8b536c9cc8018891320a4010444d81de03521fec78925310f861df91bb20590f36187831f16b22b6c52e8a9f15fa)) (q (ReplayFast.packedGroup 6 0x13dc3e681150dce1b747ca87850f5e26a456f8f3504c92f56a8181f284cb212475b83db1af22aec1328ab28f9b071c56d86e7015e02ac36e86d703f21e1411f835197aa45da11dc4f7038e08c411d94190346322456f423b8476045456f423ba8322b0c25f8ac70b3a128427b81c7015e02ac4058a0513fa341466c823b0bbe07e407e934d0f0a21241ed835106d22ada27bc7cd15be34b455984f715c60cc6404833113fd13de3e68adf1a5a2acc6ed8adb00b6021402e808300b20204664929d0f1213da6edc05b010a01740418059010230dc94d81d319111f364c68d2d1566016c042805d010601640408cc9253a376c5158abb015e02c46f48adb024e1f344f2845112fa3acc56786e50d723374677846515562b0c6858ac69bd302ac056943b15562b0c0728133066222ea515c3b914563a3a6edc0850106020402e80590e6646cca864d2d999234b456f8ddb06860d141bc83a115763a3c49b8ebb1bd1376e6968adf1992376c6f4cde901f22b6a6f4c7bf024e45da6edcaab01ae02ac0568f1913c934b669680d7015602b44038a071a7204cc5554dc19d1e2aea696cdc115c649741a28abb074234b26e0ccc9101627fc679805b010a0174041805901024a741a283a11ef23d9c39980c720562b6a6d9c107026104de3ad91510f4e20a4398853d026e405a644c8091912418a6cecabf0c0e41b26b5c11927b9297e1d080af016234b455d83c714be2b8a696c8091a5a3a3a6b1c6e127ba0d926a2c849108e060c6a28a8f15962f026a2c64717010bb68e482ec9a3f50d46b34563873232d2258d1af03fe35942b184b09a27069433987a92921288e17d807e931301fc9af8d3091fb214c40d41e38d6a1adc24a81e303da44a403f48c59052163238fc5ff27391b36302905c884b1a342124399988633cc1d788350732447c187833118ca00b467983af106a3b3c29b86c1127e0a546218d1306590e666328cf31d9e0a541d788350a6e00b4065833118860c3c511832d223e27646898cf31d9e0444494830f127e084438f9454835b231457d417b93821b32065ccf30f7e3b3c3a29275075e3d9c41a892918ca0024065814d1e9e0e640d692ad11f9032e0168cf31d9e1d141d788350a6e49d47b3833112520c3c43d88990d82232c4708901127e07641cc80cb035a05ea1ccc3af061e0e647a782bd1311344e2d690e8978b2a8c5308bc4958b1fc43f986d90dae16442cc948d158a089a684cc43161e340e5118b8e99bf1bec95c46c1852a4f5c3604a99a93e2a622b8c37d123504462b888610222337c303881d06fa002a2b8ccdf043e310c6798b591d9e1d143998b53063e30bc0e386b70dfe15c266fc111043e337c62183af061e181c19680d7240a2d4266fc1110c0e310c1d7830f002e0cb406b9205161e288c5c78c838c0e4faa63bcb5111b22cf2632cc43185d1d568b58b9089af20a459e411198ca135c009831f10c21d540888b7527e633f4372895519de2a82088c75518ca310c679831f0d32320c5bd81110a751d5663284d7002633cc63b8c8318861d54430830f075e206c375920098ef319426b801318861d54430806f075e0c3c8dc4755875e0c3c1be8373185e0cb429d81c701ca2bdc37286b927e61d52632c21f169a310c1d7830f23191d5660e8023232114ee1d7830f065a30bc18f8a23200a56fa26bcc43075e0c3c63b8b72843f24a46798bcb07be1ccca2a826909ae1d5434c80c718ca14ec4288cf317961d5434c80c710521d542038cdf0d32310c10f4cdf89ae31ee3828e968a771bac3d390170e62373429d885d0fe1319662183af061e377c462c82915e91d5626b87bf19e6378449483df290a05345e585370e660c3c8848331188631ec6178899038e275c3aa8717018e40ac46285a900264b845c848c599e62f2c187892907be44246f08537066252140a68c4318f601ac4cc8cf31bc224a41ef9485029a2f2c29b862089af33cc6f0892907be52140a68bcb0a6e515418791090662310c1d7832d005602fc44c8df911c2240446284d719be2f3474e81ad18ca076266fd20116f531966f0814d063e08c4a6c95951312023409c44d799e62f2c6f0853712520f7ca42814d061e442419883af18865154196802b113223846fc80d70c363bfc61781ad001207643608745153e135c5c4433198ca2b0c1988adf18860ebc1878f5d22e22b2a668d173159533264148aca86630cc45654a5f8e8a297a63ec6ef25710cc61988cf31d9e20a41fa433198ca2b0c6218cf3075e0c3c5658ecf106a1ccc30d83310b9a11942498c7d10150cc606b8331038e39f2212c4ab0f2e109263eca051b323a82632cc4318ca03945554c65875e3bba360c69d0d81314e7188ad498a31ccc6eb4a639dce31d40c9801e89670a4cabc8df90796254408084b31c8d297e4038c650fa11dfe35a92eb0efd1eee3458155863624ea0a8c15102aa04ca253c741094d1eae154816700fd19c641481268b67068c33886f10f764ee43d58b9f172a20a42d947ab8f56049c41487ab0f261e543c28671277247dc37887bb16a22e645b986df97024ddc5479611167a488c36f8a4d15964fea3d5c67123ee1bc43dd8f2a8ce3004c3388b948e5b1d3c6ed8c688ce3068c0098b8f1ad62e62321d4db26b110ae1ed9358866b182c33841a38242068c37e899a8347) (ReplayFast.packedGroup 6 0x475417b821e81572b2c0488adf015e004c4b0846522e2035c555823f158e0204041805b010a016402e8ffd015602b405884ab09b6258c461813285ef024461d8ade847f02bc0488adf02522abc11f8ae32c1e133211fc129155e024456f82f706f62acc1ba8ab7061a2aac11f8abb0772178449a8933122633cc1968ddf01ae2b0c77f861b1bc10bde17b809115be0204041805b010a016402e80af1ffa04a4557885310ba18045718adb1236001c94d42f781222b7c0578ce5099908fe0488adf0102020c02d808500b201740578ffd02522abc8338ae30c020b3400b821fa536001c56d40af81222b7c0948aaf043e2acc07c8adb0de623fc11f8ae3015e0214041808100ba0164058805b0c164a4c94d87451b3a27ac3e8421f82522abc0488adf0de6087ca838ab6843f04a4557809115be1bcc10f8abb19ba0bdc563823f15c62b0c1d783ef215a2aaa10fc23f15c6024456f80ad07ca4fe410f893285ef024456f8129155e18048468ab70de623fc559823f15c602b45658d4701fa33bc7c78d2b157508fe0948aaf01222b7c37988fd02522abc0488adf015e02ac056837b06fa0dd45598aab15762adc1f2830d082a24d445e891f1c922b1cb07823e812320244fe8bd705ee07e404892f3156d1dde3b68c551c7d1b762c8801889ef0e6466643318c6a22da17bc80f140a36645038d3905ee2b1c198864d15950bde27b8abf0ba204a455780ab0162202c5028d9917ca138425086dd0dde2b6c51f82f686632b1c27b8abf015602b405884e109420cc42fb44f789ee2b6c3bb878505ed1dde0948aaf0eee2b4c37a86d889ef1ddc56980ab015a224c3c28aab1016281c69c884709ee04c43228ac701fa34d2449c129155e1ddc56986f501222adc03a93b315762b1c1f2889315551dde0488ab707de4b8466844f781222adc05580ad1b650cc607e95708123263404883311565024604280830102017402c805b09ee024494d44f7955604a455780ab015a37dc06b8d3c81232aac0948aaf06da02ac056880d140e34e409980d706822034504888702522abc1b683a114be2b6c0488dc089bb0db46b4423b8eee4afa048c23b02522abc26e8ae309ee201c031c863060227fc679884907b6018ca558441034a0e843d4883301221f3637d8d4089ef218c0948aaf09ba2b8c180823b100e27fc679884907b652ac220859707424bfc3fb423b82522abc11d8adb0f0a01d455f80ab010a020c040805d00b202c402d8807140a366475084e108ca12841ea8ffd17ca1e5c56b8eed253611dc56185f91b3e01c226ec8630602070c1e381eb107a133e52781a718664afa11dcc590f0a04a455780ab01621e34569821d0dc2343c25086f5222d04a6040808300b6021402c805d04763ff40948acb0f2e45ca094c0810106016c042805900ba08ec7fe80af015604a456f8809140a34141218205156e21241ed81f9140e34e40568aab099e04c217bd0a722ed070e1e3947a82532634040808300b6021402c805d04763ff4118882d02522b6c0e18ab305ee182c2d980070bea2b3a17bc2f7158e04a456d823b157e0204041805b010a016402e8ffd095602ac058878d22ee2794565895d0026258423284dc85ef0bdc47884f712ba04a456d80810106016c042805900ba08ec7fe80ab01621e340038acf1ce22afc42384e10c8a2b2c2508fc5002513de0e18ab30102020c02d808500b2017411d8ffd015e02ac1b78243040a2ada17bc12915b60204041805b010a016402e823b1ffa02bc05882f6838704a456d80810106016c042805900ba08ec7fe80af0162070c17bc9e51f21070e11d81c305ee257445e8abf063e02b455591eb15863a849f18be485ef257445e823b015602b45f285fd155608fe8e38ac28387182c0948adb03862b3c37e823f038e0bdc4f289ed11e2221c27b8ab714060dcc55d85e187723a3a17bcadb015e02c474c87d0847f418c63288ee83870204041805b010a016402e823b1ffa02bc05881d30e8a08fc68e412982522aec11d81c315660bdc2f08ea117ca119412884cc8bc3070c559839912b513de040808300b6021402c805d04763ff405780ab2b610bde040808300b6021402c805d04763ff405580ad0e063c0ca5c8aab158e2adc083820518a5070e0948abb05ee42f40e142f78e060cd20e1c0810106016c042805900ba08ec7fe929b0d0a070c55b820502522aec55f82f709ed070e0948abb10be20b4040808300b6021402c805d04763ff44aa88d90e064a6c55f868505ee2b1c70584f7095625640fc8cd9187203f456585e10c8a070a17bc2f7099913de5638e0b095634544ac44cd80262b2a094c12907523a3a094c4cd126a23c445e8ab30102020c02d808500b2017411d8ffd015e02ac05690630486071c0fc8205156e0dbc61c834301fa035c0948aaa899b08c418f83b91d1e24d447891e1099a2b5c1dc8e8f126a23c47ed81c720c513361dc8e8f126a23c40408083010a016402e8a2b0e66543437b8ff720c50d4624285c484cb1314266423f9a86572a11dc98d00b601740408083010a016411d929b09ee071c664929d1b1e26ec47b9062847713dc0e38cc9015e02ac058823b157e099456f86e50f9a2b6c0938351047e07e436e84a1277a45da3e6c26515be012414c8ae31bd22aca132c4f7038e322211dc23b0462))) (q (q (ReplayFast.packedGroup 6 0x1a0201fc39913fd00f632992aa8077010c5518087150600ec01e804114de203c5028a071b3234e426f812f08ca035c01f9295151d021e5378043154600fc01d803d101618145038d39025e48bc547403f80862a8c0488a97007600f4543808714e629bc4058a0513fa281c6cc8cd91a724ad4097808b01ae29dc01f8a7b043a37dc1b68d5527a62a4c08c823f150612fc5e493b31ac6194c64e943e807f010c55180af14fe202c4fe8bd7007e00f472a40af848202bc5494241950e010c551808714e6024454b803f007a201cace8a0513fa36645eb823f1506580c36f40af810e29cc5438091152e09044fe8bd719b202bc95a824386e2265a120c04321bd08fe01d8041210d02be01e803f0dbd02ae64e93b4810f2a1c0218aa32b3a010c5518809150e281c69c8087230e29da045c03b007a35ba043c059015629ec01d803f140a341412081c704860a345038d39150e021c01e8a1d011629fc1b58a6f025e04c407180d7068e4d0c291887b23c5022e01d803f140a34141208243051a281c69c89ff19e60f7c42585d100b22a3c543808b0076021c01e8a1d14de04bc071864b104e26745538beb015b187468340ab807e27f45eb8892808702b45eb8091152e02ac54186f1007e00f43059505154e010ca1d8cdd153e29fc0578a930e8a08fc5398ea314ee360472a8a7a815f02ac541804323aa2a3a021c043015a336495a8a86815b024454b80ab15061bc401d803d117202b453f833519ba29dc8ba8a86815b02bc53d88ed01222a5c0558a830de2010c01f803b0c165414553829914ee03e469380ad153d0a6602c83e51262283c01f803d143a28046f08bcb1a56248c0a98dfd0a6e25b495a90e8815f283c0488a9701562a0c37880af0c1654146c0908d154e29dc2f381a317962a7c3a28a92815f024454b80ab15061bc49d086091b0229dc0558a8301222a5c5398a0f0bce513c54f8aa71d4637841e68a92815729bc055803b007a0104547896122e2119406b84df12c6230c09740ad9c9629ca055ca6f00862a2c543859d007601040558a7f015e2a4c23b84df015a2562057ca8700862a2c0488a970dca02bc4cd8a768157134402b804315162a1c2ce8091152e101c0558a930dca02bc53b829924362a7c5398fe313164192057c59d007600f4072812f117202b666c90648157010c5458a870076010423b84df12b23364056404381222a5c01f803b008202ac549804320a22a0c0578a7f08ae29cc2df8a8708ee137c4b188f71c9630fc54f45bf81222a5c0219051015617f46a681f688af29bc0488a97008600fc01d803d2b7a1bccafc8a771ffe29ec543830d22cd02be0488a97008633f4539860101222a5c0219051150602ac5498a6f1a4629dc8f688ef1a8602bc53d837319ca2a1c10ac0e514b502be05591ed11da2f5c01f803d15a9010e0558a9301222a5c01f803b0082217442988610c022a7c5538a7f0e8a08fc5398ea3015e29dc378804315062a1c23b821509bd08fe0488a97007a42349378a7b1dc229da057c0ab152600fc01d803d1d4629dc6c08a7b1c960f9422b88ec8157024454b86e5015602bca21836f06e629cc53b8a7f047e205442e885309363a1c54f8aa706be216436c83690f0a4f748bc8737153508fe0488a9701f7180463640af951e29ec0558091152e03ec1bc80af239d03ee4138aa714ee25cc088891c815f0a6433840ab81222a5c3008cea81230244545823f007e01040558685152616fc365878d01f502ae70889c711ee16fc2f080ab0bc238442df8a93138e24944e28c67047e02bc0488a8b12363d343018a8292370dd44b9460381222a2c11f80af0076010430145e19c2216fc54989c518ce0244545823f015e00ec0208a770bc244641bd8a830c0733948438a868bc308fc53b8e110b7e2a4c4df8d43138e02bc0488a8b0d7e246c53d836f1a9617846728603038e2a1c6148a829237249401f8893807a21e22dfc9c7124a23dc0488a8b047e02bc35f803f007600f42df8a77246a29cc12081c70bc21b7e43c8a7a8bc30dbc67291848b7f271c4e28d390b7e461c54345bf924a23dc11f80af01222a2c01f803b1ffe339437b86ff153e29cc4b98e4b06e629fa26dc68d0f2e326a266cf3526850bde1bb8ca10df607bc1e28c1e815f02bc11fcaa3007e01044048a05180634cc54d8829151d087e2fd8d3e82531c049ad40af815e2a4c42e8a9f000e1e3455388551d6e29fa07dca9f01631bdc65d40af815e29cc01f803b008221744308a9f14fe1e3436589c711ee392a057c0af1cd629da057c09115161afc0578013151d02be2df8aa7007a17f48c7857114f625cc53f830d1df624741dc861b188642ca048ca8f01221e5c057409181222a8c01f8041221a201a048c0910d7e00fc01d80410026181c4b0862708ca02c454f878d0d9627146338827154e001c54990bf1fd502c674b8012815f20a454d40918d7e00fc0208091154602bc54986851aca26fc4e28d4312da02b454380fb151d02be0488aa30dee2a7c01f80410f1a1b2c4e2896d015a2a1c3568a8e815b174495a40aba3da29ca048c6bf100a00345474085827e0352041cb9500922e5a040c6df16a1017635c845d1839016e30e8fae80b3016c02c805d0102020c0428129155e024456f80af1ffa419c5718acb0026181c0558abf0e12) (ReplayFast.packedGroup 6 0xdec76a422b9d6e0124412812681f7315c07d8b911a8a03ec5c88af518ae29c45a88b9904562e5437b881b151a2c9c1bd8b0f0e1a2e0487285e716c51c361158b950dee1c32546caf5149a2a5c5518b811ffe29e2115ca7116a203ec5c8822b18ad03ee57a8c57069229c45a886e500de31b407d8b810066181c5b18b731102339c5cc8adf01f20dec5468b95161e12847f1898b122137e60418deb904a37a68888b929a8b1afc4028d450105376e9708fb098af315c5cc8ce7809220940938a7118ef3adc5a84c57967a3d1462b8de914e231dc1b78d4b00de181c871918498ef2cf47a2915518af29c45a88a4d0dee398457a8b27190629ec5b94a719bb62e5401b8ddb172a1bdc57a8c57164e101c63b8ce717223e2c587880516c629c47318fff1701376e7c588050f7e37a453888371bb537a61ca81a29bb73e2c3df915494e329c46ed8b9094e32d8c5cb8f8b1bd248b45384da7967a35161f7906e94e342f45ca878d06f24bc45b98af50d7e2c3c5268881170212ac4c78b3d14e24a5c9aa80fd2ae6177c1a08da7130e4d0c5cc89d119e6148c6ee91c323d21b7c6a24de9964e2d8c5cb8f8b161e101c57a8de91702398c63b91549bd32e5c7c58cef0dee45526edcb9719cf3e2c3728ce712aa2c9c59e830d15ea1b9458793f319ba33bc5b18a792446476a6e0c899188a08326d9d6050d6d367e37181369b3b19d433b83049af3517424a807093cf055c4f34d6f958e180a6b4cc55255d358e8428ee718ea1bb43d693629aaf4da471f4d4d8abe1dda6a0d355013534fe48f91b085970fbc1654d3dac1638ea2bac57526cd31fe7d18217043631fc00c93371841346658f8d19164109de13b8fb727fe132a696c60710ba352a4ebc117252d15262a4920903751d664b286028c2b224c4eb875885970b2c30a4d2b81361722694d111170d348e19d85cc8c7f18fc3b9848f24ed34764b3889c9a2b1e14ad24cfb812624341774ce58be2428c7db4225854e0892420c217108133461ae80d48ab701e4ada82a3183d154e0f7926f06f63ae42e0834289c3156c2a984e0999322b440a4cc38df632b61b6936e9913581ca3e4c6581ea52c403f4c5b81fa3f4a62ccd97193a4c8400c4bc78df2431a359c4950a9d159e2a586b328f9001600282898f1a526442340059c8a001469489cc800b159c647818310fa25ac44e878d1dd64db46ea88331062056414485290dbe001428645678d1a1e3488891c9057a2f1c8fd443ba3921f2a006d1d50556003424682ad068a20a403e843a801b258400692ea88770cfc2e094470257189c095851f0ace028c33c867b08764d42095c6270255314e414872f824e1cba609c53317d530061498beb82b223b25f4c0c710611cbe3978bae97cb2edc7148ba097c73e6449d4bdd8e861d043014bc7ab36278a5e2c86f113129ae5358b8497830de44a784670b652b8e450860295bf2fdc5934adb912e180a4c7c4ab040a041c48890ef131e1ffc93243858e0a0dec1c24ad796c61a1478384ab1c7227144b6923a93b32c4c0038b1080b301645e246c180b21b02259c05913b100ee01d805909652b5601d805928cd14be01d80590a5d2b4e02c9056894f01642534acf80760164922486b80b200ec43542b180760ac23c8c03b00b21e420dcc059007606e2565c03b00b22f72237c059007611ba563c05900764f1a561c03b1aad2afe01d805919f52aee02c803b178d014601d805900a12ade01d8059274927a601d805913d12ace02c914e883300ec02c8418812f016404b4aaf80b200ec60941cf80b200ec0e74aab80760164aff440380b200ec2014aa7807601648b24aa38076016496f4a9f807601648754a9b807601649fb49b780b226da183c03b00b20c1a54bc05900765882464c059007623220a3c03b00b2051a549c0592af12a3e01d95aa9517016489d4a8780b25722541c0592781043602c810c94ff01645f4475780b21d5a159c03b00b20aca53dc03b00b2330a53bc03b282d08b602c803b0459265602c899494e700ec62d4a6f807601649f84a5f8076436243ac059007621d223ec03b00b211f252dc059007650da51fc059007640ca19ec05900760cf24eec05900762772515c05900764e5a510c0590076446a50ec03b2441280e01d805924fd27de02c914c93db01649bf49eb807641aa1e5c03b00b20f2a4d3c03b00b2269a4cbc03b1441253601d80591299263602c8cac92e7016486b496380b23e5a4aec03b20ed256601d9006926300ec83f491b80760164883490180b200ec7e148ed80b243a2439c03b10e522e601d8e0e90df00ec43748a180762f8a44ec03b00b22f0244cc03b00b2228244bc0590076227243ec03b00b221f244ac03b00b2225a049c03b00b2024a43dc05910f5224e02c889880d70164035481580b2225236fc05917d5180e02c8df88bc301647fd45bf80b2300229fceb7160d02260448dd6879b363c1e644579a8633cc1e6808910610f365d18b7f2abe36e435343358e6214fc6e642998dda4b12146c96f258509061b2941506c108fe9af912e821f30e4a0a900c81932d4c6c78b56818b0ddc9b740af80b200ec4948315179e335c1f78fd3249249ec2b2810f012603240628901127e3cb41cf8289215502464fb927a81170e5c1cf814b02f1021e7f28b488087209c5a44041a072)) (q (ReplayFast.packedGroup 6 0x1a148a1890b12b50dee14e8b99021e218400b8b0f01f62e3c5938d09061e24741bd8b9507a224545fe8af507a62dcc10a803716c50f4e00b8b0f002a50ec7ec43d1853a2e6400b8b0f01f6340a1bdc0170f7e002a14ec10f0742005c58780fb171e201404183c7104a2c9c5c981d31d2a3aca087c8051f5a37e400b8b0f16a2043c59e8fad074203ec5c78b9907a609345ca80f9172208ac3428f4909423444993410f8742005c07d829d07a6043c1bd900d0552026214ecfad16a2005c58780fb171e2014041804905d6104449b8ebb104a2e4c0939196821f10045a883a1002e03ec1e9949b06de0dec14e83d10552287c04c80231872147451b843110ba352c300810e886303ec5c78b99002e2c3c5ca87830e8a1cc409393ce86f72d445cc8fad002e2c3c07d8b8f06f609345ca437b86de03e4696918484c7074c186832b1dfa310c3a88ac2849b1d146b6422b97022cf400b8b0f01f62e3c07c85e715ae2e420b2c017161e03ec5c781d3022a50ec5b18b7315ea48ac73640f78f262272040d155002f03dc379808116a2005c1318b7301f62e3c42988fd2a0a00cc3008e4306ea2bd45b18b81164e2cf423b8d0b061a3aba07bcb91100a005c041878d18ee020600b8049100a020c1318b7301f62e3c1be8855195e4b0441295fb0e122e4c3878b9116c61cd498a8f68802f05945c8824d173203ec5c78017172a1d14131822b02ca2e443798b730c3e18745268b5101ee2c9c93786010c162e045b1805726ee493c1598acb17fa3aec82987cb038e1e143ca8a67010103de5a88017172a03ec5c78b9904c608ac5e68a19110e2854489897d077205945c88b730c3e2bd44ea8fd5263a30144d38b3d2716342c9ae83db159d005e0b28b910de6098c5cc8b7301f603e45938af5002e18043058b8100ae03dc7b28b3d17ee2d4200bc165172203e4593885d0de62e648468017167a2a345a8416584c62e645b980fb171e29340038b950e0a21747218af5164e03940b28b810c02005c4118b5106ea0dea0b2cb9901f62e3c0038b9510ba1c147218b270d7e17442188b630c16253c0b288230e660dd4542443184c62dcc2ce822b173203ec5c78007172a2bd442e87051c862c9c07286850c3a2934268847711223d94685909b0ea22d444be8a6e84c7098c57a4385a4be34f477f437b95462cf2131c0fb171e181c131885d10a621845ca8b9916a21d140038b9124de42345938b3d2c222a14770810326ba2b3a131c60701f62e3c52690a1103a20645b1837d06ea0dec38286f316a22cf459381f717220c345c08e4909562a0a115c0fb171e098c5b98385164e08ac8508b6315ea16d45ca84310de62e4430381f7103a2e043c6837d06ea3ad459e9611208d10c61318b73045610c22dac26316e608ac38284318c0e2062115c85d0456214c5cc422b972a03ec1c28b2704c62dcc5c78a4d0e8a10c45c886f315ea08ac50c888719ba181c5a8908d167a58445518bef1dc110c65ca80fb0817001c5c7438584c62dcc1c2843106f6098c5b980fb171e2e543038853081510c61318b7306f64b42131c26315e9102e5cc8007253e2e42131c263164e0dec2058b9910a623f4218881d1ba23da2205c263164e102c5b1860b1a4d102e1318b2708162e5442e8f0e8817102c07d8b8f0c0236b45c0440b84c62c9c07d8b8f2c2e49bc5ca85d71721098e07280fb171e20142058b631dae25fc5fe82631732020c295d1e71f61102e38485b51732102c1be92c0881716d45cc8b510dee25e44c18bd7118624642958b8108162cf44299182881703940398ab108164c72295c7090a551bde2da8b990e1237c42958b808b6b03941318df10b6a2e044008f4306fa462c1dc8b5084c725f450a822b1e8e37845a8422b81f62e3c5708b9481f703ec115886116a104ee09d805704c5178e0fc8785269908ae37b8b0f04562e6407d8a4d15ea21745ca82eb0bc62e443c6935d1092211c3868d0511e224dc4f2907910ce1f3c8bd874b0dbe265a386caf50dee2c3c07d84070bc6206c5b1804d10ba2e545c8878d045621241ed870d1732204472581c703f240341b08b2710263a648bc481b90ba361c090470dac2241ba2f1c6f7161e03ec42e8b9505d62bd41158b99080e2934372870d16e6068c5b1804d1fc622fc49b8a17211249a42f18b3d2c220f8c6118d2526ba2b6a2f1c0fb045621745ca870d16e62e6437286f7161e2bd40d18b631fc6285c934804d117e42244c58a4d0bc61ccc5e58833164e0eec6c086030c022e04440937725424d7444b45e381f608ac42e8b950e1a2dcc5cc86e50dee2c3c57a81a316c63f8c50b9269149a178c35b8465038e204447a88f118ce27948a0902f094215fc7e68785109245ec23e470d8dca03ec42e86f704562e64203870d0d6e35dc871470d8c0e33ac37286f701f6217420387330e1a58441bf881b10d3352499a481b9bd22e52386c60719d61bdc58780fb10ba2e541158b9906de2c9c5e58a19110e456a37bc6f71cd62c9a131c1ef0dfe0dec13182670592486c52b886911051bde37b8b7304562e645268a7b15e91bde37b8607231d1bde37b805704562e643868b270aa62a42386caf5167a101cb088a4d061a2a5c5c085fd22fe27a237bc22b1732101c52686f7164e1c3459e9611061a2a8c55d91a714f11c361ba8ed48def) (q (ReplayFast.packedGroup 6 0x17f461d8705003e2dbc1af803700ee02c41c2825116922c6c18a81ba84a317f442f82510a9220620ddc037169202c45d5820516de0d7c1c2801f17461a145ae89b30c6a24840dd8c031d350d7e01b8b49003e2e8c0588bab0d0a2c045c6835f163619844c7435f98f601da01bc01f174602c45d58077160221746968037256e54745b78b1b009a0d7c87086cf08ca258400b435f80ee217495b8b1b003e2e8c0588037002a2d74696951d1666181c5d5938d08ca32344dd8919142502c6a1d8077803e02c403b8a2d03ed0d767738e730de25222125c3f92816536c3d88aac80ef02c4580801f17462e341258b1b00ee4fcc00a883716de2d24599951d009a041c18690c101ae45c400b4277912a234a03bcbb5003e092c58d8b8d01622c045d18a65100a2d7413b807728420dbc50f8a1b01ae026c5b79423009a07e472588f511e2493c69c89e526ee4d740998897033a025c30991d10e5d09de8e893308497181c5c680b116021bcc937908d19ba2ccc5a494a316ba0c34558891d188635441d190b2845f20a400b40b18162005a110c583037f01ac4ba40b1803e408c4b080b110521dec00886d319ba50ac1b790808163007c3dc40778cb2007e110801f0c0e02c46418bb50dca2d7403b8b6f160208bc58d8fe3126e06fc6c0915b166506fe00f8c83176a02c40df422f8442007c3038ceb0162320c5da8375037f528c8e9401f803e08bc0df8b98845f02c4a95401f816254ac110885d160203e45998b7f0dca02c45ae801f171a01dc1d1830f215a43145a484651e8a1c6a110d1d12a5202c600b80b103cf1ab466e40b1803e2e3403b8b6f16fe004c37282cd10c2266c58d8955166625ec5808b49262207e4083916e803f02c400f41bf900a314c424401f803e2dfc5da807716de29943008b0103ce1b947468cef183a2d740e38221163601341758fe3102222fc490893711ea319c0df8d8112ae2d24a5192c70176496c1f18d2509424d7444e84df08d222e20dfcb0100ee2dbc30086e519de3a3460e81c704422c6c0268ceb16fe2ccca85837f01ca126c0df835f226d08868c78f5b2199079e00f81878026005a00fc01f19ba04ee3568016803f007c37294fe803f01dc5ae85fd176a33b47ff813b003e0dd41b78b1b1666061c32e952b061e0e8c8ac8935122642ca0c3cced06de17f424d8c211f8a0d740c384e313b612542b481e726be01fc9a4823e83cf079caaa82a10389061e95586d919ca4f7451381e7047d007e09d807719da17f41098c211f8a007c05181870b3643f49af92eb2aaa08bc2e1937484273ffc676865d0ca619541c2801929020884887821306fd04ee03b8fff19da015c2fe813b0cba194c32a8eff21723e6c00c809b2ac603c4265948d153209dc1bf81ed18fe098209dcced184204ec1ba836f2a3e045a09dcfc518422ed42fe94a320ea3a3499b9573279a44bca4086350c7244444248bb10f0a3c146e641218e3e004a03bc12109e2361c5cc86fd00ee35ca090c5d90496048423386fd034612f45808b7f16922e345ae94a302762ccc1d190ac8497092c233412188ce092c76a837508ce0dcc2f3812086e70dcc46c93391436068a233c46709f20dcc5058e3289f3119c37e8ed50c160dd440d881888cf119c278c6fd097b218452344678c164faca154229837e08a222fc45f0d6910c63b784f087a3279450a91fb0e723a7c7b3828f17d504ee0f786f311fe486c35c855309f204ea1c8c0df01ce2b8a14ec495116108ae449890c837312f42c7850682cb3f3c5c6410f83a60e42041c083002e2e5c4058a09110e0fa46084083802e2e5c40589ff19e61f1c5048887140a36645c08a4d1d0a192c43a89a5133e0b7c48183e711aa31345c88c23109210540358785033e1874842883116c614c48b04081901627f49bb89ff19e61f1c2ce8ce91a5e37d45108bcb07ce06e200bc017161e03ec5c78805149a02040418b9902ca2d447d6810f164e074c1878aba821f005c0408b9502ca179c5a88b0f01f62e3c07c8b910d0a043c5b98d2d167a08ac7a48385094218d40dd410f81022e5407c8b9110ba005c2f38b63021e03ec5c785a91982352c1b786011102424a0b2c8050102020c5ca810f01f62e3c14e8b7302ca2c9c916837901f22f044408b9121262d8a0b2c081053a2dcc5ca8017161e03ec5c783d11722059408a891516c62bd45fe821487a32014040808317320ebc1878017161e03ec5c7829d16e6101c5ca8263167a0dcc233909f16c50a76203880501062e645ca8017161e03ec5c7943b106e00545c88b27167a0ebc13140818f7e0204218829d106e0f42218c0fb171e1d1439a900087a3005c58780fb171e2d447d6911117262094218429d95ea005c3df91550a3a47a41e8829c8a3b1efc00b91f70b663eb46f543d1802e1efc8aa8b0f01f62e3c91683d116a23eb4429843197320f4e1d4824c853b2e04440829c87a3005c3df9155161e18049168d4b16a22cf41758f2b1f4e049c1bdc82517310a7607d8b8f16e62d8c23b8017161e2934927886b173220945c98c87193e405406b8b511e362cf2087c017161e03ec5c78a4d021e0a745cc837b106e48b457a8b7317822e045b183d1172a1d1492791e910d50f4607d8b8f021e0dec41b8b73053a2f045b18477245a22045c08af506f2005c58780f91722) (ReplayFast.packedGroup 6 0x22143228f61169d05a642e92b7160e320c5a981d3063e05a4a65905482d3217495b85e716962c1c3038fbf009a320c5a981d30d0a1efc3a8811107e20fcc47789bf048a514c53940fb813e2d540908607166a03ec58381690f7e320c5a98263077e0ac20b4c00b01f7027c0908607105a127c5ac8c7906122d5c39b80fb17c2481204fc22f013e0484303882d02d2127c2c695e282d305a404f80c7179628544e0845102420c7c14085e70f0e001c8cc4281870a39e458a828109e50e165ce828128c105a604f80c7179628545cd9095013e163400b409f824205a404f83098dfe1d8c0f1409f8242320c04f8eb6849304448de41698242320c005412180362142019caf723622cfa010cb2d01ca2bea00ec86f12d1006e01085a900360de4430801d00de061a00ec021003621840b485a9003a2e7c00b8013105233f404f8b9d202a10ac59f401d802e006c0b48829013e16a40108861002633f44cd91cb06f205a4019882d018e1dec00e8451283a071c19f93430242190c289858b1ca104865e794f91686479c59b401d8b520084430801319fa00cc916837902d22854a508bcf074210ac5a18b3725ca0e2a00dc169004200cc41685a90242092430080170026351c326926f0bda51ac41484c5013e0c2400d8a1529422f3c1d08c31022e007485191b68037031c07e8169004200cc2d48451123e50740e38e0106de3f4c00d4309818e2d4cae68b9e849305a41248b8909922d3a124c01702d209245ac882907be0c22124c59d004209241b78121006616a41c283db201a005c009848907a6088ca8b88292a862d5c50f87450d0e11fa264c01707a704840b480330b52122441480c7013e57321c2c01710520c260b4809f109109465a78b8307a62c32124c017049204840b48f8f1052027c6948eb709cd092609081690b522e7c5ca90690d0e45a2090c24902d20482124c02106de092441685a902d20e143728ceb29a619b400b86e506de20a479b931f0c3109262d482490dca061a124c02102d239840904169804216a4233414782d21a0a01bc65328d5008600b80370042217495b8147006616a40098c3d0dd618040de88292996031c45384fd142a11444898249165217ac59042498b520c3c29d91b8806f00840a38033105a00dc00b865929b2238c3648829018e027c77a95cd20b500de0a385a9006d008601088610b52092467e8186849309240a3800b105a09442ce86c916490946574803316422cbc5948745160628d441685a90d9247a44fc924f10d5092600b8033028e16a40108f65105a004c61e860110520c24128878504910c2606393111d9e57540898ae9164a0b1e1f7859d0819094650a8913179e2a22124c8610dd630f430088291f821b5c36c8ac5221609240118461044e02846d8911d291219ac30c42498c0221842f284c92762356498c842d087242c487e4021845e051c2d4801700260084163837f001624bc8cd4147802e00cc2d480130dca051c0d194cb049209444bd82231fe6542c232845d1f9a1e140c6830f1d6e2bb48628b4e84a316a400986e50066068c0a388290c0219342f68cbb00ba5364093800b1e12071c68c853e849300cc2d480130346051c37282491976002c18442498dca2a820d1c6e519de06f41284147859a16a40098033028e217495b8fc12a5e1b94a088fcd049201720a3c5a9059a20a4009812713223caa019c5a90c1600cc9f581a309e23cfc090c0171e5620a404f40338bce16a4090882d0b52182c28e80332996051c5948b2f163e0f7c126801709122c0a0a3c82d0b52182c28e80332996002c2a181111266154c98b8af715da42343a283df15d647a4a038d25028e4fe22a9c543061e03942a48b530e8a46222a4c30f14f600bc8628a488a87297457e8a7b16b100ce41685a90c161474430894f001600cc967451d9a4e16ca283c30d251913e6a0585f6885710ac42441398272138e463889c897b328475c84912685119e07c818687c71ff473443cda3d22b3a08fc06b023d0e162d4818686eb0ecc480437393a6150c2b5435f996e2c22165c3551c5e04ba13bcb8717122cec58682cb1709094616686e519ba2a820ddc01f00ef209c00b401f80ee007c08a81ba806f122400b401f80ee007c01b81218242005a00fc037002e2e3403b801f04a209dc2d994d684ef00dca9f8b4900ee182c5bf894f1a4e2d7459983a31ff1094624485b30cb1038e0fc8db480ef005c01b8b7f003e2e8c03b8b33061e1224a8e882917620f344dd891924cd01de01b801300ee57e401b801301f22ed400f8b7f1b722e8c58d80e3245a20a45ae8c9f1761038e01b801300ee03e45da836f003e2dfc6dc8b6f17460b44a108a1f01ae16dc4bf8bfd23ce40a203bc017006e2dfc5808b4904ee2c6c03b860105a2007c6dc8b6f009a2e34083928501c6263c5d592f7174632f45998a6504a254fc7ef8407062a3f4c2068649124624c469c88cf034204c213bc01f006e12245cc40b184ee067a03bc037030e2d24580807701622ccc00b825181f220a499840b196922c0403b94a316ba2dbc01b8b7f003e2e8c65e80e516361bcc61d83a3176a42b49ae8fab03362b3a03bc0b100ed06ee01b818681630df401b929f1c6501de5b7801f174600dc5bf8b1b197a48a45994037806e01dc3048703187500de03b8b6f06be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fb415f817d017e052409c4263829e3a120d7c90705dd053e18783a313fe310c1968a09110e24a42038fad0c92104420993ed029e27ac05f8c5c81d321cc46940c1802e2e5c5ca8f79052a293443d88af0dbe25c430189650e66202c5028d9913fe2744416859d06fe0d5c34c873b0d3a16dc9ec8bbb035e030454988a101d20f3c5c887a7006a2d8c37685990fe2218c1318b50879f27f466c8a051806318c256850f11490dfe14a889311c212cc0ed81af0d2a4e021abc017172e29347bc82950d42224c25988e103b606bc34a8bba815b005c5cb8dd501590a5e3508296864f1d1400b8b971a8633cc74489d1149a0b8c4198477257637bc1499575064e1a2c3448a930796036c57a4333802e3f2a074c5b72aea03a215ac80b13fa33a42298ada83630c3440589fd17ae49244ff8c4319e624fc1f0838d06ae0d540d88af308a6391c4b1846c8363202c5038d3913fe310c18680e513de378c0978235036109961fc844484271b9c25f8119022e121ca70846283bb0f6c1fd83f910921e149c240778f4e1fd2021c6851aca1b0c6e0400d967a010c1098b41001a20b441081dd09ae0fda006c00d163a084c0ee8077169203240f38b3c801b07740068c831689003610981dd0f7e005c30386ad1a9250c40068e36844b006c0dd421383ba0894109803704ca286c1bc800b163909961098265037600dc5828b1d168a0ad453a8b3e856b08940d18265906e08961098225166e06ec00d8b39105a2d1413286e51f3a2cf2132cb3d006e06ec00d8b39160a2bac026882d166a0bac4b084650d1e30c47c78937082108960dd801b1672181c59a8b45006e2c1450d837f0bea2cfc00b896108ca327c865421380922d2400d943b1671078e3388016806f0ad43798aeb0376006c59c8607287633749378b45166a2c7401b8b3f179a28644438c0503c628b415a86f30376006c59c8cdd0c0e49bc58e8aeb166a50ec5a28037167e2f3450c8887180a2cec9ae924f113a06ec15a801b167250ec5a28b3b249e06ec15a86f300362ce466e8b350c0e49bc58e83b915d650ec5a28037167e2f3450a891313aa28e4498935d1432221c60281e309a211443a282311132223c02982130d5211942ed8b3c842706ec15a86f300362ce466e8b350c0e49bc58e83b915d650ec5a28037167e2f3450a891313aa28e44988b3b117a11443a281d5039a22e42d18941064a04cc0ce846e83c706ec1dc8aeb168a2cfc5e68a1512262754228874500362ce451c8b3703ee2cec4a6935d039a493c44e88b9126211ac3514037856a06ec00d8b390c0e49bc3798cdd2876503402b81e30666099401b8c7f044a4d7c11f8f9b04263392199c2b50de606ec00d8b3919ba181c9378b1d15d62cd40f18733179628644438c05142a244ca0683b928762d141188b3b10824d74927889d11ba0ccc313935f2c261d9c09343338d32181c8598f9b0b920c4414180d72b850ad63ed81bb0c0e127c41692e30ae23d6c0648b1c83bb2ce400d808682eb1db461b86e303e20f3a040ca4d16e6187436f4029802e2e5c0148b0f16e6187c30e8a4d0e6620bc3a6874503ba020436f8b8f1722239440489ff140a28244e88c03110e05d415a8b2703de1aec232833313ee2cf2199c1ef06da37dc06b85b70ffa4de436242b5901228244438a05180627fc6218a29065640b418882b5041a1b12040c1dd16e6187c526861d0e9a1b7c4468745171e1ccc00b8b9700522c3c3749099164e202451489ff140a2cf46218d99177202047ea833309422d8c02785b109bd020600b8b97149a580c0408b8083bb2dcc30f8a4d0c3a1d3440a88df0e8a005c5cb802903ba1b040ec83112a8a16b45dd41758f861e442088175082d11fe51287c88363187c30e8c4313a216dc197832d248606c41df92ad102910f62c8859710c6183c9a18c610312069c6a795e080c30c0457a8a7916e616645b185910b2e218c62a842b1ad2186c339844529b62cf4405830d13fe2d8c5b989d118863b5c7368b8f038e0182215c7330eba1db45c98b8f058b1a1c6f64137826e1e9c18c42459412221c4ff8cf308fa180c36f8849158e233cae2402990120bac5028a091d7634144438029048a10f4162841105d2105441786df10ce26d446789710ab2160c91f842a858b0bac4048a09110e10f45028ebb048a341401482c522f63fa443386df105e233c20b8175033e11fc4b889970aae0b0481a858288ff0bac4048a09110e10f41628846887b0ef421e42c59012281475d824505d6341401483e9058909163a58ab8805300a40168244858b0b1440489ff19e61e4c44b8c810c0510ae4048a051a0a27fc67982eb033e10ac161903488571f042ac8833112e0eec30143d38e9a3b4441940cb93fe032c593439595ea46c41f78315071749cc567438582b2265204fc09f03750c26049890c8563166430288570c6e1a0c07988250a4e17240d38a6900fe148431f41ed8df2124c3028599050214240f68054850318149af90be84c72034504888713fa27fc67989d126ee3a2c729889708fa20bc4a58849158e1042090c36b0b2e1644a6d94aa81f73d4c52740c9905a0484303809f01f6032463c918f001505a6303918f10360e52064c0fb013e2d5409086071906217495b85e716a62c1c5a581d302d208bc5ab80c90f2e26c4615884f1d6a) (ReplayFast.packedGroup 6 0x109c2108429002e2e5c01d8b270d0219fc60780998ac62e62031c687002e2e5c40489ff1a862e3c7158cf3149a2e4c0638be91c5208ec6c7403b83862e544318099002e2e5c11a8b3d024220244ff8cf300760c0403194910ff2092c377825728062e441ed81a725c2329c5c9403b802e2e5c04c8235167a20245038d3913fa33645028c031b3234144ff8cf313a2070c5ca8121161e04145b98af500aa00ec5c880c1171e036c5c08881213a3a2c6ee813116c61be407181251972119428191511b7e2e4a092c0d7024a4af49d39343094212443ec40e3880e038c44b88cd034204cc06b84cd257904c602684ab060e038e3d190f51091036e04c8235167a04141b580c1171e4bc401d8b9116e62bd45878017172e20245038d39080e29340a189d716c6461494b844b009a06ac0e380fd18964ebc185813103fe036c91f80e90341030601d8b91013208d459e810515ea2c3c00b8b97101227f466c8a05180636644ff8cf313a2350c0e191031f0e03040a1827b16c503065b98017172e29345c08881213a377415a403b813208d459e810516e62bd45878017172e20244fe8cd9140a366468289ff19e627446a181c3063e293435f80e3171e09ec5b181431702220484e8ddd08a600ec82f8259056900ee00b8b97149a03040e5829700761a245ff427b820a2dcc57a8b0f002e2e5c52684770356270c2db9575006a036c4b78971143a1b7c6f782951929038e11a8b3d15ea2c3c00b8b9706d6070c5ca86e3251e071c0ee8b6301c64eda0eec36b03ba3cd4a55425786020ddc220406386ee018a125c3a1268620cc2cb8733292108ee6f78c008387070c59e8235802e092c5cb41c3802e2e5c04c81c3172220245038d390f7e08d4424884b0f0a1f8411d86491702050c5b1825727a62c3c9a98af484af0fe4a6d93df1f123894a058c4684771efc04c8017172e070c5c88235101221243f0878523d234944ff8cf3149a0d5c5678b730ba204149e9825700da355403883fb0a2a047403e827b0e6108d61b58017172e29341ed83f327a64e6466d810510122dcc4ff8cf306ae1544927801902322e020e1c099002e2e5c5268809000e323c3c689ff1a5e2e3c4238cf30306404459e836b07e2070c1ab8b73020a13746bc8b6307a22e4a0e1c017172e20245028c030c8e0e5204ec377097902665cc8825172608ec5c780990e6a1a1c00b8b970f12201caa689ff1a86272c70e83fd0e4e44447228ccf0a5a113c28682bd12ce265a04ccb990132070c59e8825172608ec5c78687078e2e5457a833f06ee2c3c2748b91013a072c5ca8017172e13a45c88a4d294a203c4ff8a0513fa350c6cc8bd723624bcc5c082351aae0a645b98b6312b238d423b828c813b005c5cb833115e902665cc823b171e20945c9885b078e005c5cb81c70132210c6a88a4f054607ac0f28ac1172a0d0c59e836b024226bc7a987fb06ca1b4494b40998476071c5c788251726005c5cb809d055608ec41f885b060a0d0c61982f501322cf40d3836b02424b9c1208bd10b5d0d0e0e38825172608ec5c78687078e005c5cb8af5060a2c3c2748b9106632f4c5eb91b11702355c14c8b73177a2d8a182c3c7280607ac267423b90b60f1c00b8b97066207c40f78a4f04764afc0d3876d060a0dac1644331802e2e5c0e182c9967a092e1988bd2847701fc527823a8287174400b8b9706d6092c5c882c902862e544048c8f140a0fc46018394859317fc1fc94db17a23dfa0a1c12104962e441b58017172e0d8466d94ab03f2046403e8a3302862e4c5e985d118560d0c9708f4b1a660fcc2b08874828701ec3d4875f0286524428a82c900310e56647878d07b60fcc4238361068f21d40fc84d284970dac2ff84ef097e2f242f98bd104964e621a1d1e91e762e542778b9086632f5c1ca8315249106ae00b8b9706620f6c0268017172e202c5038d39140a34144ff892919e606aca1c884a86630dac1b08cdb03f203f49db8d3b038e035c2d68e91068d06ae02685a10b3e20042038a4d07b634944248357237e442444c8a7310de3e7c0d59034820b0dac7d28b0f002e2e5c19892bd067e2bd402a80d7038e0414a458c8900fe026c17a8b8f05460d0c1f08b63090a171430d8bbf172a0484a4885012bd252aa1f0c017172e0dac1854343802e2e5c1b58605101e2d8c503804d276e34e40fc8616820b071c57a8407002e2e5c5268523068618140828b63009a20345028a071a0a34e47cf812f02a204cc1478173034221ec46943438c6a071c57a836b002e2e5c1858d3116c50cc658783a107864d0c9af852315ea0d0c06b81050b8a123c5b18523020a16a400b8b97149a203402689ff140e33cc69c813303320cc45ca91c31be6054c47641058b52101c00b8b970bf218145c08b63101a01345038d39026604bc0828ca31be50d0e57a852326be16a41b58017172e29341a181c70b9218145b1880d009a27fc5028a0719e6341469c8f9f106637cc14889e711d90dfe03886350242218c45b867906fe10746c683cf9a0234aa1bfc07106021104a6d80252b5d0d5e8f488971515018e3c28062864f27fc3a283271a86414a18bc017172e29344fb42bf95920c5c1a942638746101c7d68eb71d0a349409c8413082248fc15c889513420ccc131864a82730e8c18789351266244c494832d072e)) (q (ReplayFast.packedGroup 6 0x1bd410e82631fa22c9a0d5c017172e00ec5a88b9528322e3c5cc880913fe33cc66a419596e600ec5a88b3d032a1bb45ca831703562e620cac19516e506ae06d80f3172a00ecb088dea832b00ec5a88b3d01b63b9c5c09611066627f45eb88490f0a2bd49118e4906b220040fc8f591549052600b8b9717022934aef87c7056904961a88d2a81ff1fcc33287f481b700ec9698b508197166437c87f88133098c593406187722afc18682328077018480e803a80c7169449f403b8076018c04c8b9901962e5204cc09900c62e5400b8b9700762c9c42d8af501b6210c6b483a1061e302c5b98825053a07fa06dc017172e00ec59380db15ea066430d86370cde2dcc53c880b140e378c69c888121fe04b206dc0630076455442d80610f0a036c52783c905f6230422240db90b6018c5ca8017172e01843c2867f0afa202c5028ebb02921f3c42482dd2645026600b8b9710161ccc04c8b9900c62e54030878500762c9c20389ff140a036c6a18ebb034e1dac3bc8b93171e3acc72291110f6e1f2c96e8183056e0c2417640db8e6602645cc885b00c62e540308785140a3aec23f885b00c62e5431e8a4f0ed644fc4af8b928133018c5ca80610f0a00ec5938017172e375c40489ff140a33cc75d927510660f04092406380c2005c5cb803b164e293443180630e661f5406d8b990132186c07f867f0b5e0694653877d193a20245c98b8f28823de47138b9113fe38f43f28ab517d60c842d58bba81ff19146c8806081b71f543eb88630ee630cc62a863d034e111433f82d9032a15e400c409980c61ccc00b8dd7172d018e06d8017172e00ec593806316c6218c04c884307422bd41588b73061e302a04cc017172e018c5b182d5161e1664431861b0c6e293c5b982ff0ff61be45c7880d00762c9c0e98017172e27fc8098e6715e9018e04c806317322e3c07f8b910d0a005c5cb886300c21e1401d8b270356210c1d0830f101627fc5028c4318060cb449380d714f241cc5c041ab80762c9c00b8b970c3618dc5b98af508ee348207fc0610f4e2e4c04c80631732005c5cb8b8f10c600ec59380ff108635a41d08597222a06aa07fc017172e293430d8637149e2dcc1418477101a27fc6a189d127c238d419e40c190c63ddc6b44063802e2e5c5c780610f0a20244238a05180603045c887a700c5030642481830d0a3ad455e8c4110e9026604c8b93002e2e5c0608b9904762e4407f880a84970c043e640ff8d1a01843c28a0513fa281c6018bd71a72317ca3f888528a62e0425084a503f200ec593830f00c2293457a80ff167a092c07e827b1b862c3c026812f01ae41cc53c427b90c60b64a6d835b17a215b42f68c0f1086107433f424b8bee0da416c8bd081ff3f4c93980ff0b7d08ee01d8b27061e005c5cb8c371a9a071c40589ff188629e4197422d861a49220e1c183058221d204cc017172e00ec59388250131050e2cc86f90fe1018e0318b9280c3018406dcb990183005c5cb803b0ac62c9a030c0c1172a218c03080e303862e3c89c876d1966337c37180db18aa165c3fb842d05f22f445c88b0f09d213d459e40db8eda218c0a180da838701840608b9501c6218c0e1822d0286199c3f48444845b070c0608b9510c6018400b8b9700762c9c07d88430e661d746198b93034e1a1c2228301246e2c3a0e1c0c1172a218c00b8b9700762c9c1d08c550b2e1dcc3fb83010357409c58740e390c6038c62a863b0b2e1dcc33f84330fed038e43180e3028630cc3f48f5e8287165c4318cb31ad21fbc9d540e390c603ec42185af186503063df803b164e002c0a4803b164e0c3c0d58b9302862e6442d87bf00c2005c5cb8a4d0182148c31d87e103862cf41168b8f03fe553442383a107560eb42ab890101c508b60d58b9300c2005c5cb95a51b862e440fc8809193237fa0ffcb93002e2e5c5c786870e6a3e4c8738e2708ca08b44588b72838740545c941ab82860dea0a4c017172e0dc416441438076032e0658332824b005c5cb8a4d108e21247c1843b0dbe265c85441058e4e1ca434985290aba1d6428640c190b631546048441034e288a030c03b164e005c5cb809901820f6c0308105172a524407d8c33199616ba082c3db1bd5038e03d863b10861dac6f4406187b6005c5cb803b164e038ca6d8b3d061a01841d08c550b2e2e54873880913fe27f44948bd71e5a49ec8f48d2510e20524271817880c300ec593830d10b6005c5cb8a4d020a37ac5ca859900c22d8c2d488250eee38fc5c98b8f15ea1ccc6198687028a20344ff89fd1a863ee45eb8a9d0f6e21c45fd847508d601ac07f85a6820b18ec2a3884280c32dcc01d8b27061a216c00b8b970b322d8c2158cb31086186c40689ff13fa350c4e88bd7020a2e445fc8061161d041637186ef171e2c3c0e9906081c7164407140c181820f6c0928b9523ca005c5cb80c1024a2e54082857d05ba0f6c01d8b27149a2e646478b9122aa569459e830d101227fc50289fd19e6310c75d8bd724ea3db43e88d7d1a4a49ec3a58ada824b00ec5938017024a2e5a082c0c10afa005c5cb803b164e0414092c7ef0fd232cc04c4105971e0b7400b8b97172a20245028ebb0fa21f3c3a2837b0fc1038e6f58b94818303045ca83db01c647945cc40e3802e2e5c0608b950076032c40540db81f61db442140c1a91e) (ReplayFast.packedGroup 6 0xa40408b8f015a1cd47d840ad83fe2e445c786850106005c5cb80b90b5202b459e8103038e389a081c36d293a38040fc8add04324b2c62340ad971e07fc5c8868504620c7c00b8b9700762d4405c83dd10160c5471389ff13fa28246a18bd7110e0afc9588a5f127d00a60ff8b9101022e64205803b010207fc5c8802916c61c049b7836d035500a60f78017172e00ec5a8808101722e6440489ff13a216a4056873300521aec23285bb226637ca056c1ff172208d401d8b510172005c5cb8081173220244ff8cf3046e07fc5c88a051d7604b405681ef140e34e452687cb056620cc1d09589068a2cf406b810315e908de30f83bd107508d63c68080825b15fc3c787c88207066c081812c83ff020c00b8b9700762d4404080b90b52036c5268bc916c6201c4ff8a0519e63aec0ff8b99015a08d45c781ef1d721ba40b8854b092e1ccc9cf90491db61e140b787cb0f921f1c2bf82b2846b020400b8b9701720c9c40341ff8106036c5e48b6303fe2e3c05c8081002e2e5c40389ff1a8614aa0ffc08100761efc0f78eb90dd21adc70d854b0fc24e7c7954149863a21ba041c08102922e640418dea82930204041803b16a2005c5cb80b91702202c504888705d227fc679937726ba05220e0c17f030641020cfca051806098a041c03b1f59020600b8b971baa005c5cb88091412221c041803b16a202e43e385a91f5a0ea404041958eb61e9c9a68d9f059e053e0e0902a8263031c9764083973200ec7d68082811b390452585b70a6611c4301886f062640ea041c8490f0a02345c0900f159e48fc0418ddb1721020e0418b3d172a215c01d8017172e02e45a884ef16c610ac40589ff140a28246a189d11b32221c20a841305ba0e843fb87f3108615f437186ef0c362e3c587906108ee3a92046c849201e00ec5a880b9002e2e5c5ca8083167a202c4ff89d11412221c9298d43140a4ddc42487851a4a293444b808d104a2e4c3cb8b9109d62c3c0ba8b8f114638d4301408d80762d4400b8b971016212c0a78b2681072e5400b8b97017200ec5a88349101627f45eb83e501062e644128f2b17260c5471187851c1a1e7c93d81f917222b3c9a691a12701020e01d8b5107ca005c5cb80b91016282444389fd17ae27fc67985a9149a1f1c4248d0d1a4a02041dd80830ba23c8c2298149048a0b0c954408380762d4400b8b97017216a45ca880b13fe33cc504888707ca1f1c04083bb1a4a34345268083015a180c36f8cff1212192c04682368103104c4198411106a37f404089ea81730ccc5028d05046a04c435f803b16a202e40cf82eb032a2d8c504888726ba3eb492b884b1a4a10540bb8897113223346228c48826302e45c8878d066628144238c03109202e45c8878d033e06545b1803b16a20fa41f381311d7636647f4857f0b02265c43a894709563794240914115e9067e05c8131171e08d459e803b161e067c5938cad0dd207fc5c8427b8bf238da131c78d249e12ac49382338d961a446e040b980762d445ca8131171e08d459e80b9161e330c04c40b9972a04c45c7803b16a2005c5cb819516c608c40cf8b2715ea203c4ff8a0719e634e41198b9901720ef42f78834846700ec0ba88251f5a1e2c5c840b9802e2e5c0ca8b63101228146cc89ff19e604c401d8b51149a02e441a883107762bd4026819d102a01ac4a4897524b23dca0cec5310a6a322a05cc017172e06545b1880913fe33cc01d8b51149a02e441983bb17d62b4c2998c8b15e902e64048a09110e2814682882f0a6e08cc476862107d202e417282950339067e01d826316a106764cc8f9f11aa067a098c19516c6005c5cb803b16a22dcc5268263101227fc5028a071412350c75d8d39110e3a140ce813107420ea41d28b991aa22bd4146827b11b6180c23a8297172a025c2c086a30d5626d488942979c7e20943998a9d17250a3601d8b5126ee48fc0c08b81280a04b213dc03b16a23adc5018fb082630f7c4048d251d0a3adc504888713fe24a46a18413082205dc4f582b9112e2b3c4b38977119a241c0cf813104f6180c9588dfd050a4e44352427b857220245028d9913fe33cc034847505de3e4c66a87c50f864d04311853909461442098c8091a4a28146cc8d0513fe350c175813105ca277436f86871c99067601d8b5107be0e9c209819d15e908ee1a2834103de0e0a119c9ff141208cc67988871bfa20ca119c9ff016a33ccaa388ec835758446474195832a2e440d58b95007607fe7d68c8e835706545c88b7303562e3c37c849322a22e4c2cc860509fe128400b84db172d06ae06d8b7301e62e6400b8b9700762d44526880913fe33cc0d588331be61d443a788ed1f5a02d20d5c03b01b62dcc0798b9907522d420cacb7301b600ec5a88017172e50640ca81ab01e61bb45cc81ff198e4f646ea8bcb21f62c9a0ffc1ab01b62dcc0798b990dda166401d8017032a50645c78b51172e20244ff8d4319e613540ff87a7202e4c84119873314761fd2119c017172e202450889fe83ff005c5cb8b8f149a2e4c1fa8be91c52304c54e41ab832a2dcc30280db00762d4400b8b97172a06ac31b81ff161e20241758a09110e08ec1198fad1d6e10543c281990dc213b433d423b802e2e5ca0c8b8f1012281468281f90446485409281d3164d08ce01d8b5106523ada0ffc03b16a2))) (q (q (ReplayFast.packedGroup 6 0x9de00695d284a30034ac8424d801a52f2124c00d2a910916006903e846f0034adb4235801a16e2117c00d2b3d089600684fa84230034a5641f7801a4e0a0f3c00d29bd078e0068210839300341c141bd801a2c620ddc00d14c106b60068b5a834700345d7419b801a0e020c3c00d168d05a60068bb282c700345db413b801a2db2095c00d1715049e006860c824700345be4115801a2cc2088c00d15fd03e6006871281d700345d440cd801a2e82064c00d0e2902a60068710813f026c6958f310b9501be0068bb71746560458d4049801a2edc5d88ba3176a2dfc6dc8f928073510440489ff13961c9c58a8b9d246e2cb201bc5930a05007e006940f175d006e43e89de802b0034432837280270c54868889e802346b4398400d801a00dc41b8010801b00dc0088039037648b400d8b7115e2004c5858015001a264c18a8bed06aa248c4b6952316ee005c07c8b7b2222432200ac013002200dc4308379030e03e4037935907b6066a009c1bb003620b401b801113361bcc1668f4707d500460dd80130036005401b8861002233f4a7b40158026012400f801b006e00443758af116460e6448e801516e246c40de800c802b30fc0084013802200dc00986f319b9004e008943b29b2004c0058b02802707fc009801f14ea00dc00a800d202a4712009c84d002200e426881a3006d004600b8013013e320c04f803710be004405488188023005c00980a90c4e0042054c0170c0e004a008c0170026209c01c84d10b9217140088bf11052442c534409f802e20a400b80130072134401b81e70e16337201cc039013e08945af409f807200dc0c3944f003e006c4a78115178253da01cc037013e032401c8837006e57f4516860903fe00dc27892cf0152218401b40a9948200da01cc03727e6182401b95fd019a00e405440cd806e13c407540a9815200dc412937b046a09da064c09f16c217f401b81bb002a48b4006931116420fbc27b409f806e027c0dd8015106e0034577931116420fbc1cc834c813f00dc9f980372bfa182439e9395006d011e85a8016806f06ec00d8805008e2d3401b8b23030e03e475b8f810e5d00de06481bb0036011c5228b4d013e2bc40dd81111266247437983a907be104420982dd019a00dc846908f1c9d03367e98123154503260dd801b008e2bc40dd801b008e2d3458580c916460444499915b16f6179c5af83df0752104416f8413130e0c3c04f8a45180a30fc5b88d2515762a7c44c81c901b2048c5f3886e8193011c0dd801b16162d341d483df01922dec1758411126633cc7b3822f16f1032623380478c0e011ca1d885d103203246968f270c8a033400b40c98c0e011c42e8819037650ec0648b1f07be212c3228eb0808f011c09388c5002d049e0238607231e3e3c0cd404782c6002c02394d925924712023c04702c60f7c09381690c0e06b40958afd16d601340f1813b0019078e57e8607062a2e54083920501ae0b2a0d6c607035a21a496b41ad8d5a2c3a095c607025604ee09d8d80825706ec1d4800d23ba24d448f8db7202a06b2023c12702d2181c02380170d5a04ac6c08b0d03c62e22023c163024e05a430381bb29b207dc5868b03008e0444283800c808f181c0dd882d161a2c0c095809f09361b947438fa310b2011c36c87b3105507de0dd816304924b241178b2c83c7181c0068d49024e06ec0b183a9100a47744fd9003170a1b9475b93350e5d058e00b8b59024e181c356800b163e35246c09335001a40545ab412b8c0e1ab440f8961092a189c85c92050c9a20a4095412782d2058c0f181bb16a61d145a58a3d0036005c4b0846510522d5c0938a9d08a20f420f1c0170376058c1d483df02d207dc303882d240a035c41480c70ef63bd46e782371b020934006416382d207dc0dd882d02c653641b7801726361b4a0cdc1e3109105a60b48607037620b40cd8a1b103e31e41ef884b0c8a0334af1419b848a06ec1b7800d033609441d4901522f9098e4148016833709141b7800d062a3e3c93581690c0e06ec57e8a5d162e2d641d4816306ba400c6668ba70826308c6798d5303364bb4a1787a10a6e2a6a0b1c1bb16b20ea452e800d1f1e2e240b1891d123e33cc494893525da50bc506841326ee14dc0a9810284a309141b78f8f001a05a40dd8263049b09341284263848a0dbc006926b02d206ec416835d200631e477889d8849b098c1268ae7162246c48c98cd484c72bb45a991b10e8a54b2126c24d1de22bdc69f8934848b05a40dd94cb29b2002c11bcb03163e2ca41ef824c82d3181c0dd85f5283203240b48d36846b0df4657420d8c66005a0ffc827002d00962a6802483b314f42e641b3839222e20d5c36515ba4a5a031c9730626018a096c20d0366003c709410387be27ac20788c70dbe0a1488040db8ffa1a7c65c40b98f7611c453b40ad862621ba04cc74305263de2041c74307623de2040ca03179d00ee4048a09110e27fc6218065076e40ec073893910020c441898cb91bc611dc23481531142105c46d82eb03b1005e01d8b51002e0262014c47715aa55ec65c8d5f01be14bc4ca401780522c3c00b8b9700762d4404088091412221c17580830ba23eb41e6923f082900a604180b90b52036c01d81ff005207bc056836d1bee5624700816706c64a442008f6a815b02040ff8da68053) (ReplayFast.packedGroup 6 0x1fda079c591071e19fa040c5991d5901ce1e88863018e068c0dd87330f0a003437192890fe61fc40b782ff0b2e280c03f814517b9004e0ff8163049210a4009829d030e068c399807302ce1b8c94480f302de06ec401892d02f60fbc1cf8397029602045ee417b8e3a2f3a0b3c1cf030d01ce0ff8249002610a40398123030e1ccc2ce812b0706059c0bd81cf801a2f3a0bdc8630dc63a9c14c9289034a51141908023092d059e03981230b3a04ac1c187fd03fe058c124801308520a740d181bb0e6605141c085af17ba16644ac81670dc63a9c94494f102eb04f41594167834609bc0c383ef01d600341048167056604d46ba839f0bee24ac250817a82cf142ca78872b0d7627340e3889a81db17dc07e8354810b11848a94013802604540c381ad07ba068c0ff824902c61a641cc893302c606b40c381bb14424b84489806080270fac0d18733002610a481580848027061c0d683dd0346004c88881688027068c0098085830e06b41ee8166802706b40f781e903e2061c0398123034605d4076813b1e6a01fc07782990256167400980fd0109062e1c185f082eb1ccc2334013802603ce38c8bce81db13443998ea708ca07bc0ba81630dc606b40de81f100e6048c0c381a30376044402680ed0896122c011807f025605142ce810706922f740098695114103b60ba81c91e6e044475394f1035a061c1ee829d092e36f4a4d823b01ae0b2c083812b07060aca039c187034606ec39985a901e604ec1f58073035a10a40ff816303160c7c0e786e3205605c42158da91e8207a40de809b028a02ec11f8a87025604444568107053a013407683dd0595073e14e818b0e660fac039842901d6061c15d81bd040a03ac0c381a3046e06a60068c068317068c1f58073085207fc0b181ad022a061c18681bb0e660f9455d81c72056059e97080ea80e710a41f5807302ce01ec03e8e3682cf01cc39983eb02ce061c75380eb0346172c54080d718ca045418686bb0642071c0de832f185a3b8a039c73307d6059c75380f30276061c0d185f9025604440c58e3f02c61d040e781a900e5073e07584ab131e24440de898705ee4e1c08a419b8d1a12ac4a140739c7e058c40085a30b4a0dec2e680d700e6319408a4073820e218c09d819b121e245c5eb8d3917f604bc03983db009a066467b81bc83373dbc19781c7039e40ac0cd418b822217e4095818b03fe058c11e81a990021ff408885f90256218c2af80eb2a3606a20c5c1110bf204ac431818b0abe03ac4c781a9849606f20c5c1110bf204ac3bb93430352058a0b3c3eb01e6061c39984950eee058c0b385f9025604440c5823da68606a608a8399123a46c20c5c187022217e409585c1092a04ec0c5902b29ba03ac08a8e63033706a40de418b8b7a170424a86b103160bfc03f81a702da1ac40cd813d2511062e4318f850fe61fec4c2865f0cee111416c8019031e0aca0b3c3eb01e61ccc0b3818b01d6061c0d1819b035213a40de41a990c61bec1808cdf00ae4dac16b82608337125443186b103360c0466f832126d60b647af419b8d62071c0758863030e068c0de82051dc6271c47b81a90fe64dac16c84450882069c6d4819a83530b7411e418b892a123443186e320564a240d2818b0c724d7c1908da905fe066c224418ba512069405088630cfa1a0c81c957d0fbe0c049d889a90db5059e1f581870e6612549a181a306f617243d5902b01d6095432284370b2244c44c282b281e71ccc302846f04920f8407988570c6e38fc2cc85c50d0617240b3848f031635a40d4446f83da0f44627816288cf1b8c3e986b487ef008c1fb8dba88c708744a2445d8602555a228c2371091113e37d8f0c84a721f402c896b04a510ee248848726863dd46444207979e061a096c68d1bfe3d449b98207025910ae24686b488530f44210c1ff02c5105e8db8dae882b0c3c08a440f892a348c6b8440b94062122200c0e5207639b404786030d4225642db43f797a21ebc99043f5a7a63554377821d0802046451b94af27de045a1f5c1ff04910fa65c48b870e6e2e321f0c1a302d21cd4066434386862c021e8c1a30e6e05a2140c68d0f3232420f6c1ed05021dc45e343cd8e021af21e4c30f1ab50ef63768db48777201c4ff89d10aae495443a42f386f61712176c2ed05e504de3718136876f1ffc921405189560142002c7370009005e6c28016827f04fc00b43a78a36005a1d2c62f002d04f609e8016872b145c00b43918ca2005a1c7c64f002d0e0e3268016870318b400b437f8c56005a1bec629002d0dee313801686f3195c00b43758a26005a1b9c519002d008e01184c5258d0dbe18788c8801f003c25841378eb604da1aec3a30a910d6e0118db286a340dc237405f87620dd201dc05f00750d361bb837e8693168497b4343a302058a199d15f02c50cc615691348653554c0b143278c0a2622190c6fb2b190c5e0158390839f00b40e74309805e2a9a182c02d152506e637681b885f71bd492342f586d64f6a175c7ad28e50ba61b695da85cb0ddca0942cf8dce579a166c38f03750b26ad081ba857f35840dd429b88ba13920c4c18905350ace30c8016810b021400b400d801a434a11dc00d04750ac60068be4855700345f1429d801a3e6202cc00d00b10a5e006914a852b0034982428d801a5022142c00d18dd)) (q (ReplayFast.packedGroup 6 0x5560ff94a9049103ee00c8c9d2279036603981ad25a60362071c15514ed03661bd80d901c60dfc0b1812b0246186c03981ad04a6341c03981a30b3a283c1468719001a4e243718f410229036606c80e386fe092206cc01306f601cc399825301b2046424d85f70cda19ac2ff80cf0dc613143fd8dbd05461af206cc0c1019f003414640c18dc63162052cea728d253ca039c0cf02460dec06781230406004c399811100e602941fc94db083a109c2c88e3f292209243c285730d660362052c1ff00e6069443180cf0246080c8f987330492059c05285f90bda19e485c85910995029606081a30e66092403981a502ce03ac34680cf0246218c009812b014a006417c8441047e0dac08a40a5825603040d18733049201cc0d2816701d61a34067812310c6004c052823f022a0daca3d8257257a08a40f48d4106cd03060d18733049201cc0d2816302ce03ac34681a7019e048c101886323e604ec21980c10cf252442fc87850256249c4df8399022a4d0c1e1840e8183068c399824900e606940b380eb0d1a218c0678123040647cc2c88677047642e426585ec80e7033c091820310c647cc00981a30e6619fc33e80c1024216442fc824902c6536c03980e304761a3407586e31d4e40ac1ad946917722f52071c8630cfe1644a6d85970222111417c80d8819f080c43180130b52038c06780fb0cfe165c2c894db088a0bfc17c807f00320a1408c813d032d03ee071873310c6033c42182490026069c0d2811102ce03ec1fc94db084e108c9b5859129221bec37c857302e6045419f8587191103ee2d4886301f6045412b82a881f7068c075868d0222069c0cc88631086058c1cc83af11760b5c0de91eb027605ac095859d0479033e1bf80e310c6004c3998249019e03ec371928929b6069414a8444819f058c12480e310c6004c39981890276096c06782950ff64dac3398264819f033c14ac2ff04a5033e37d81110b52218c0678173837a039409d804d02c60e641d788bb02e5033e08a836b107a0cfc0f492bd0cde033a12dc1a301d61a34095825b052a1e1449389bf07320df41c08c8902290a56431875304a70df4129425b90c6165c2c8867329b6111417f8253870201fa0c4c24910c61ccc2cc86f902861fec17c87bd0e660e041cf416b8df2218c2cc87fb05f20b5402a81430bfe096a071c20310c6004c39980e303121dd4124829502d6166437c85ff0ff610cc340416b82d60b5c0de800d0eea058c1d0813b022201341aa83c3022a0e6412988bb07e650e4427435582d60d8216bc3710df60b540e782d380ae3df403f42958eea092439982d28313004c07185a90406218c39983eb05ae06242778c5907f6069408c8fa90cfe336c1ff8dbb0b2e2f5443f418985ae218c0098733052a06241b8830105aa015c928936a852b0fe420d936a83130b5c00980e310c61ccc0c487f10fe6164417c842d004f009c00c41898e66004c2d482a9063e003416b83a110c645b40c482f90ff604442cc80e5061e0cb4487825318d60a54a0041898406004c399818900310b5e1f583a10b52080c00987330dc61bec37c81bd02760444026818929b60aa418780e51bbe245c69c8173a3d604bc0b98253837a0c3c6ef8915139e300c0d180eb0d1a04ec11e85a10b3e0a043cd800d04a50aa6431811506d604848c2934f02f608a20c4c8630b2216bc33f8189085e10cc1b19491261e15cc159423d81ca0f22071c5a90406218c39982a90b220b5c11e822f0cfe09240c4843318aa1654071953d0ae6153a16bc7330552028c16b812b02d603ec075800d073e0d543ba8248873f218c7c282ff06c30df403f43558b3a1be409d8927137e0df49a18fb9022903ee2c888630e661eb407d87f10dc6092216bc1a3052e1a340b380ea855316a410181a30e6608ec14b868d01d60aa4169c16b0dc640ac2188dd285531b8c431928904970694142423b8256092c2ce823a8497048c12583c726860f141e182490c6a103a125c1230e6604ac08a824b0c6e4d7c124823f055240aa125c11502461ccc00982030256218c8f9824b1ad2092411f86e31d4e40ac1ad946905522ee40f9424ba9b6218c2cb83d90cfe038c12582bb834a3272125d4db10c6101c0718c5511661ef42cb80c102f610bc1b0423f801a03ac124816303da0e6409d89bf124d08ee2d4820300261ccc11d8115078e04849a1824906fa08f6431867f045e10cc756423b87420c3c9c4890f1bbe0442101c3eb03fe058c10186f90dc603ac37d822b037a0e0c039813b00260fe4088804d03461a3432288630e6604ac49384251cfe26fc2be80fd02f60d9c1b58399022908ae1c8838f0031080e0d18733040603ac3cb80130e66218c11581a302c6080c075868d0722006417c87fb0b32048409d8115073226fc4938383025508ae2c885790fe1080e1c8928881b3218c4218163034606ec11583db29b616442d7867f191201fc0cc8427022a1d4c7c283990f5a1bec37c88bb137e03aca3f8885037a04ec42791af040601346d5943901b22aaa115c86304560acc11d80190a3e0694222867f0fde117a11dc8630b2215cc2d78a528457218c11581a5027a1a5a115c863003216442d7807f261e196c17f875308821eb41b89230814f029c1158458839f218c125417b85f20b5c3fb41678dc64a220a5c2f905a6) (q (ReplayFast.packedGroup 6 0x6ec0d68163022a048c53d81108133098c0ff8099014e2d345bf83b90499029e40589ff19e6029c4e881a1137a031c5e58aed169e2d5c685859d0d0e0baa0d0c1ff101627fc67980a7140e34e4a668a09110e27f466c8c4313a22e34aaf8b0105a22d7485794ed1d1624fc072834b149611e40e0899507ce494a053c1ff16a62e8c0638bca813307fc4058a071a7253344fe89ff19e62ccc58f8b29165a2c8c59284d526ee3a2c55b402190c6008406681150246044409580e50b3a4fa40de80a714861e9c04c813a814f0a5c091812b0b3a033421381bc804307fc20387bf0042331c3d3810f04fe201c4ff8a05140e350c6798c431a0a34e4a6681a1036e2dd45858af12b7e2d7c4de9279009a029a0dbc1ff04fe201c5038d39299a27f466c89ff18862744a3181b716222bdc5c18b6501ca342c2ce88a91b1611a407441b783fe09fca318807140e34e4a6689fd19b2281468289ff19e6274424f835f137a016c4fc81d30c0622a4674905f112d06860ff8807140a36644ff8cf313a2350c13f8b2916462ba45928b21160611844e1804d1bba11dc25084a306921b841e593ac821f1e9c43180998dda16641a78f9520b24c843f894db0972088c6d28ca7023601140d28391032d00860ff84070042015c05c827f0132022440389ff1a86043c5ba8b0b0b8e2de2087c0c7100e27fc6a18247140e34e44fe8cd913a23de41e083bf08ce187401686df16222bdc5c18b65119e03942ce909d034236aa05cc3010dde372a010c1ff05f602640108b7516162de4207945716fd00860ff82fb01722ec45ce8b150042031c91b87ff021d02e60ff82fb017206dc9268ba2836f07fc3439237163606dc4058f7913fe0efc2158ae705d72eec9d7831106260c2205cc5990dda218c39982eb2ab21fec00c82ff072206941298284813307fc5998b2902262cb45918b25025e031c0ff8b3315d228d440793af08a6433c4ff89fd0132350c30180b91539109e0e9830f2712243c736811081871a1c40689ff1a86310c9f084271f7100be0e986871a86310c01786a71d3a0cbc23a83ad1992030a24fc1b703a6404a163c12b02220c341638122881b0fbc2064497834a0fec223438593fe350c4e88c431c6a1edc76b838526391216377897913062f5c48c92f313de07e4242448986e2015c6e44485838e1172240c6050a1111fe246813e86df1a541b7446fa9b6009a172c0d705c911b61828b7a88cf2e745b480212575118e160903488c32ba458190f116410d563c4911118360e4c99e430596f2264c88840b392ee202c4ff8d430ffe0c7446b88b908e20d54059412f964616745924109901627f48f48bd724f60fbc66b8bcf1fa62b3c07b81090baa0c12080c30d02164e046be93e10d122264626886f22c604249d340e9809a36ac09781a1020203a2224c03d0bf23b9c6724441973e30345d644379f261e24aa84431927a1c9a217c36d2b9d10960fc934c805b350c01687b713a21a1c9f08959127e0c4c18485b7064a50f2017c6870e7e0744352402d9c6a1092015c02f005600b496d8a34859b0b3451a442d9a2e2922215cd4313a224fc3f586a8885311cc23480e30c05109e71a87b7207a256430144258f6e180a211c80d13fa1eec69288491412221c4ff8d430d0e1e7c5018bbb1132227418e886f156611c42089575153a0a44301441ba492277220cc78502861b1a1a9cbd71e56178c1a9440f96f21a1c5ba44018bfe12fc1ec4221a4aa08821f5c3931c250dce2c9849106e50f861f9887487bb12841ecc3830bd90e7e1cf83d90f662f421ecc39f1ad634d21cfc4bf227a0e7a1e7ca5d168a531c18a927b13da24fa04bc89d112e1b7c04b847926150dce1b9854e878f12fc1e343c994ee25ba1e3d53b073f2f445e4437faa2e44421b4c47117890d463a38749083210044008e66838311c418980ad061222640e09252811b201c4ff8d4318860ed44e8859d0f2a1e4c9f0937701ee226444b808d01ce037c1a843679a86274449f87eb18510d8623b859d249e55d444b8097151d0d6e1c8801881230244085c649021611b21aad5750c49006e00d87a486830c5493d8ace860b24c45dd43038dd256947d482d908c50b5e59b8b451686479c59c40ad862202b2154d26d19390a8e18e88b884cb3a14825884684bf0f3c03f425d8b9a119454e425b872a026a12bc00d1d6a03aa120c223048109260518574847f004c0d1813b019a048c12893d10bd5051e37384bf258d049e03f8341024e051a11ec37d04a64d0c17f87611a26112211dc25d04be1c1c02b422984c6003207bc79501ed080e35186ab0d160a4c182401d803a3c5a0c7c263034505ce0ff92e282ab0dec4fa4013802610a2013d399004d03660f7836d2939033e0f685f9225e126c85c85ed26a2132c2c8867a8143128425485ed0bfe04ea009c01300e6033a009c1ff049205543718733002601cc0b583910e66004c03980d903fe0924371815502d602847a081ad02c6028c7538985022a071c1ef8c2f0566243c09a8c6b27d90286399801300e607fc12486e302aa05ac05180a11d4e261406c81731c1206261c882b3027a498c00b41738146261436a8391056604f4987818f06d102961c8828481431b8c0b580a1014613ac18187f30fea166433a849b014905ae64e84eb264200642c892330fe9) (ReplayFast.packedGroup 6 0x3f1c01640a7809e1004007880b09a21afc053802103fe27fc4e8842d13fa2ed45c68b491d160402053c02103fe003c17d94d6809f07fc00792cf166628d45948b2f0e8a013c590880708ee2efc4ff89fd0c3a187c6a189d119e624a466c89051bde4aec82988330d161a2414982030dbe180c11883cb11f247a436480bf017a09c45929041274e2634515404f83fe13445948b33001e2cbc3a28a35177e202430e861f13fe350c6798e89009e2c742008b25101227f46be89ff19e620cc5028ebb02163a2c0168897051e25bc70f404f83fe2ccc594800f165e1d1440489ff19e6350c74489cb13fa07fc66c8a3516660d54596839f164a3a2c45483568043202c4ff89d1188633cc4de80211a8600ac10a40218ffe0082021c3010dde1222010c7fd0d161a2402d831701b60cba007c04f019a00840758123022a003c09d8251008607fc075868502c606ec3df810d0b42167c0d880a7039a21bc10c81d50266187440a42198782187c90b41b181ca0442086c68506ce1f8c086893b1fce402c4ad89bf0c3a26c43a880df28a630a40e681b0808707fc342812310020d9c4df945312b60c340c3816303761efc0218a43112216dc65481bd0e66004c3a8874f12fa071c53781c10359010e0ff831306222004342812302c606ec073832506460b848fe861d142a26f40d8400f809e008409180eb022a03340218415001d04ce2d089590612180c2dd8ca518d1003e0ff811502c608640ff81630d0a09fc08a80530376003c0d68235026616842cf881510de4f840e689bf065631044898a6e84ff187439641338d0a24fc49d8941137e26c45078a21188231a423e40538782187c073918a801f07fc43185ff0ba21664268868502c606ec13f85a10b3e0e0c23d86810c3604440cc872d01ca1b7c40a888d12a621bc9f088bb137e04cc007805284ff07fc268868502c606ec49f893b117626fc4d8890f18822af463486df111a227491f811101ca39b409981d300a508663a88185877e075482a410d8782187c0738c96808707fc095859d01d61a140b181bb213606144c389bf11522af444b8043048a24ec50a89b1137a0e3463486028087167434281bb061a0c44189897300b2177c0218471021a074c5368d0a83a322146ff92e1058225ca0c2cd4313a233cc9f0893f137a0e341898309030a16da0d8c06b0c0625d4450858508d6129426c417f8c92212c0bf8f24809f013c061cb2303fe06c2027c04f0186023e0ff80678ac62e8a027c7bf0042030c0478067009e201c34289ff1a8636240e8404f94aa2d9c23b8807009e27fc3fe868b0d12350c4e88cf32b26270c4de831680cf07fc3df8a6516de36e45d58685009f201c5de89ff140a074c0e681d51a8627441b38d9910022b544ac8067111625bc19e92c302b2302c0274215901a27fc0e8d3e10429023e26880c3004207440478218849b17fc2cc847b0d0619a45e842198bfe098c0ff880d140a300c1ee8d1e83a30744047c80713fe350c6c4880713fe33cc4de89d128c64f8410a87fd0ffe1a1402d869b011e2be210ac80713fe33cc4de8d4328c631a4301895917760c4c1848e93192907460ff8a6516020b445d58b8d01ca1a144068bbb1cbe27fc50289fd140e0c4418989d11806336469c94ed26e642742388403015a22e44688899111a240c029920302650706431830106e2125c11d87a904321b74a4840c38042098c06141a1a1e6212a061c1ff16522cac5998807140a300c55e89ff1c7a33cca378a35018e4d1c5f495e5106621244238c9b0c3e0a4c4b140a7a01230a2018c61b01e500b640589fd19b222a415a402183fe008401681bb02c6033408a81230222039405387a7248204ec0188187154632f40d681bd10c631f43998276806307fc920813b022a03340b18cc7037a00c418783af07c5029e0ff802d0222048c009811502c6039413b4099a7d206f2016c1ff013206c413181ff0132068404c80a70042030c06382cd10163de44ff83c11a8627441c18bc9005a119a061c1ff14ca2d245d88b0101ca0e0c5e48b6f070a202a04cc1ff014e00843df8b3316522c8c58e880b13fe28144fe8d4313a236645eb80990f4e490459089c301861bbc82c81f925e5030e590847715d228d42e886bf160611846458035094215544b789710dc225440fc84b5276e167c0e895750dbd026604c84011641029e0ff8021014e030c0d8c56316fd030e27780c3198e20344ff81ff036206de1cc8ba28363350c1cc81ff16022dbc10a8b1a818707fc27780c303432e8c063924c8187030c06381a115f60b1457741a1818e202c7bc89ff140e0efc1e08d4313a233cc69c8467093a2fa4a66808f811e180a061c1ff14ca030c5d840a783fe008427785d10d7e1efc5998b2916462ba45908477100e27fc5028d4313a236644e18099198e1e9c5818461191600d4250855512de1b8489e8e2512a2311c25a844b022d02660ff8b291666031c0898dee8043008404c8115030e098c14b82c68133008413181ff0132029c5ba8b7916fe1cec92640a7814e031c7bc82cd10160efc1e089ff19e62fa430e860303422bdc5c18b3f0b3a041c0d841a1811e2bec57995a915d5023e40589ff18862744072808f12b216dc1db82ea814f07fc5a4955f05a20c345dd409982262c8c5928e17163900860ff80210132))))) (q (q (q (ReplayFast.packedGroup 6 0x10840d189b7137e004c14b837b0096218c08a8421061e0ebc767809920aa2854507864503a625048f981bd13e6010c0c3404b834603ac12b8f4b009604ea04cc11519ae212c0c381e30131011e2038009022a033421081bb001e16a41318013034606144db89e3008e05a410a872f1c8a44443e592190c8a155c0c182b7132e3b9c44b813b120e1ce417686df03a60f0482a4047801e036c431800f0bf20dec1c18401008d0c5e05384208627280c56c889683ff07fc1a1431183fe0fa200ac1ff00290ac60ff82b085f707fc87042f383fe1dfa177c1ff08ad0bae0ff95a285c307fc81142d183fe0cca166c1ff1b710b1e0ff82d0858b07fc61842bd83fe557a156c1ff1acd0a9e0ff8f14852307fc841428f83fe4c7a13ac1ff29a108b60ff8f62844b07fc857422183fe53ea10cc1ff286908560ff8224842307fc108420f83fe54fa0dbc1ff29d906c60ff952a833b07fca6b419783fe442a0b1c1ff1761056e0ff8baa826707fc5b7412d83fe0f5a089c1ff174504360ff877a81c3012c42340db86f6218c2fc8063070619f433c91f3034e16446c184cb14d2173a004c1ff00122e8c404803f165102b63a8883305261a92004c2630012031c0159441001e16a40568dd7101227fc6a18cf31b12309c73b8c01106502b6004802b001e16a452a8b2b174a20244db89fe80c717e41ec400983fe00ac5d58685166600241188809140a300c55e826303fe2eac4048a05180631044ff8a65286a2ec468f88471092060c4c6896710ea310444c8c45139604b4031400984c6002204bc46505e5023643187a90fe21fcc2c8808c811f0c1c574404b8c8a47ca01cc801063a22a44b9887d113a25ac45c850f08b50026004802b001e16a401c80c72882202491b89ff146226dc58a4039818e00ac9a38809007227fc67991ef106500260ff802b17561a1458d8b3310120ca44ff8a051a86310c601804b001207fc38b8bab16365474646853516661efc0ff8a65011e3fbc3ab404b83fe2eac3428c41157a2994a1a8d1f108e21248d7818300c621d2020c6050dda166404b804b26be0ab415387f9193a0694020408f875a409a015c02b0ac6013a015c02b00d320244ff8d43139600be13181ff17461efc5d8948304ea0ff47229111057a15741c381831a3900ae015802f2996098c0638f7880cf0dec33d815b0566098c66289850b8900be01782310056013c032c1ff16ba2994a95830f07463adc7428d2502722f0c45a841305722b1c48382ef00ca01a495990ed020500be0ff804f005e019a037c3e500c100be015804f001e16a401780a71012375c4ff8d4319e640dc5e589bd10662c1c93c8bea805f07fc027806f16b900ae027802b005e2e7c0ff8ba3021a4932017c04f0056158c0ff800f06f62ed437793e901b62d240708733101227fc4fe8d4318862f5c66c822d28be023c1c185f902263a342f8910b17e200ba047c1ff16de2d2418686ef14ca08c435f8b8d011e07e4564845d041e071c47288e925aa0cbc45c80930c8e436a047c1ff2ad500ae027808f009e00aca6c40478bda17c433c867d098a165c0d38499005f3edc2e7402b801e0dec2d48097101227fc679802f014e20c440489ff19e626f46a18c430056011c7bc8beb08ea098c5174047901227fc4db8046805f07fc40489ff1a86310c0158a071a7227f45028d0506f6025c2038b1b2a3a2dbc96a80ad16020d0c7cf92e9005e2b248128bf310de11d41478814805f3e7c148819d005d02b60ff80ad1602396c026815082271bbc74687a7202e467476293cd17a24cdc2f8410d8dde1ccc06387a72689042e37786050b323c0440b810b078d038637788ab268902b60ff80e11601012e43186ed012e166486a935e805f07fc5da8d430b521d5c44988150d0e2434353845908ca012c0868b6f25aa0134056802f1275043637685990901042e63a93371939036e36682bb00e9013e02781ff16662ca440489ff19e620cc6eb8d43146a003c2d480da82030fbc93d841a81b702fc1318112818716643768318817f05643528e77052623b204bc6ed0c0a559c02a8c9d03723ce4046c2f90031013e0ff80a7166500ee00b819680434d7445a8048801f00840668123001e00ec0b44049913a03dc6679218807707fc0b181150e8a00a60d882768043030c010808f165100860078049004207fc967880913fe28146978d4318063624014803b283631e201dccf3137a2d645d38e3d0d0a3104537402983fe025c9674021809e00840ff8049009e1afc0078a65176a2d7440489ff13fa350c62193e117ae0ed49ae80291692528c1868a0128be349481d88970126180c47488eb041d00a60ff800f00922ed45ae880925922ec44ff8d4318860ed45028d9913a2299405f808d073e2dbc01d8028811b07fc40489fd26ba281475d89ff13a229945c6808d1d164ddc1b08847215221f41dd8640817f07fc0078049101227fc5ae8bb51886274453283511601013e0ff8b33001e2cbc3a28049101227fc67984fc809307fc0078049009e202405f81b713fd02fe010809783fe20244ff8d431b1228146018c4320462ed45d588491ace211c8ae8abd0306158481e809680930124047804e814f098c0634049801e029c027802103fe098c02440a7809e029c04740bd9016281475d89ff13a227f42ce8e8b0442) (ReplayFast.packedGroup 6 0x3c41bd838102461df494481ad051a014c1ef88b521763a1453d8139a7f22b1c7ab40f1805232740218421022a0e6448e800f0dc6044407881872642006421081150732247400786e30b22365c1c7812b2362061c36c95a51b2a1b5c11182b3098604fc2ad81f3183d03c621292f281d332742108399123a1b8c892812b276a061c8d881108163086c8f840438052003c34c87bf008628d48d480b101e22c7ca6583df01d216a44058f7913fe282405a8cf3110e51e46fe812f8a6e23b2074c3df164a46a451a8b2308a6202c7bc89ff13fa282405a89d119e6221c0748dfd096503c6592800f0dc6218c01f8b2d15d2203c4ff8a0513fa27446798d0517ae46c458e93e9160603a4a0c8b2112f607e41119035276e3fd416e81c7091a356460f80f105521b5a074ccd92352020c5928a35164604bc2298e8b1bba22a415a8901203102c68d4800f0ba22ba440589fd14122f5c4438065018200ec0b78b1f299606341ef841105722b3a032d311163a0fbc924838a808700a435f87bf008602c42b18ce1134605940d8806507463a1475b9377061e349409c8bc308260b7c4f589dd224e202c4ff8c432b163a744ea81b2816300a40218563224e268c1d1830f1816439c67180d706f644ba021c00f080e00fc058856319c205940b1814f19c60b1c0bc8133224e03a48958043010e083c24290ad044a06dc1d683ab08e62652074c0e5061e20344ff89fd140e399c621958b19b234e488f8d8b213a03a20bcc8630dc616641a78db1003206941c8867f0702094c3be90d4829f053c406413d86f6218c2af8321034e03cca0c83210dc6467c00c813d056657c46ca850508bd053e0079127283204cc1bd81650dc628144fe8d0517ae46c404393e912f644ac0fc8223276e40d47fa81c705ba123460f81a701e204fc668804a8163003c2b1803b041e30d405840db84a60aca058c00f0076021c37188630162338c405830f080204cc1c187bf140a27f46cc8bd71fa64bcc07e81f90bee4d340d784a10f0a32748959127109e05bc026820128b6296a01dc6e31b2e0e0c9f480c129b60fdc0d2811907fe00ea058c38306f617e48978e8d031619f4ab981a7243d00fe3718d9f0eb60a1c0a74029807e036c08a80eb024600a40584177979e49ec7b88ace816310841cc8933075e0c3c0dd81ad00a629ec1ef8eb7116a104c69287a30161036e01f87bf02ee07340bc880b13fe28145048c431b32221c0ea80db235105e600781792352056c671813302ca0b1c17d880d13fe28144fe89d1188636646018cd91d0240f406795b3254219246708f3b030a22748958fef0dbd05e63df880b13fe28144fe89d119e624a46cc8c0319b2158c51a8b2316562c940978b211bba3cec22984ab213622a47548895113a21f401681b5119625d41d881790b0a3de426c828b08d20a8c1ce41cd82ee00fc0e781cd03ab532c2b18a3516462cac58f8b25025e0f7c40580b51ef228244438f3b1bfa00b20e7c00f03aa46a40ad82c7008e058c346938917a5011e43186f90b321d6c0238081034a0e4417f81ce83ab218c00786f90b3232d44e88cf3073228d45918b2b164a04bc4058ddd13fa33644548f3b056a0a0c0418253165a011c0d283910cfd073e129867e82ef00fc00786990f7e05dc0e694cb039e28d45918b2b163e0f7c40580b51b2628247bc861d110e074e6fe92e10965073e01f81770ac607368d489a319c60c3c1d18c0b224d05de2e8800f04c6023c0bb8b2b16424d1c596868d193612a40c74177801e023c131803f0ac633840ad8ce3026608640b1868d061e20344ff8a05140e310c7dc8c031a72167c2d086c528a607e40d7912b0bc20fcc893884f02ee47aa0d7c08f0df60c0402b91271cde09820c7c84710923cec1f0408f90c60e0c23d808f07021df20c2c75b10c61bec18092b9008e1e140d2884907b6083c1b88446811f218c1c1847b052a020201fc08f007e05860d682291d6d033e0ad813302ca086462f8162807f023c00781ed0f7e033c40489ff141233cc4948887007e28d48d48b1f164a532ca3c883326ee0f7c9518537016a040c208403f9412221c5028d9913fe310c01f80db82b6268c09981650362019417d8f3b26ee2f0c84d8dfb0472296a067c08f06f6003c2fc912f0706035c06793111f1e036c0b0844f030a2cac5818bdb1639061610894cb2622439a0b0c77d02c21f9a06dc37b0bf242e41c1912f2ae617c2047c00f03da036c0478421022a03ac09d812b073212ac4df8885031d023e00780db03da023c0ad82fb101a281460188850041023e06d800f03da1efc0c28809140a36642b18b2b164a2c845818f3b213612ac0bf808e830b003c0c28263101600fc9f3418586021bec0e7837b03da0dc402581a705a5012e43180f329b6111a023c75b011900a6091826300e6045401484208043098c0b1400f801e011c0048421022a06b40b480cd0e8a061411a9055039a2f3450c8887142e3aec01088fb26ba0f7c90e911104e1011e0048421022a003c0d682350376108406687bf061e0e641ef8933109642ec4248abb116a2b1c15c81d303aa06ba007c4070012045406684210376003c2d480470256098c00981a3030a26dc4f1804b02d21cbc722924f0f9619248e48897120e0bb404cc23103cd012e431800f0b52002408a81bb019a)) (q (ReplayFast.packedGroup 6 0x47a074c0e90e8a2e9c18080e481d3002c118880913fe33cc6a18dd71066187430f81291dba080a072c0090242218c1b5849701c71ccc06387a90fed037600485ff093642941ec40ad901227fc71e8d431b12029c027c80913fe350c3428cf3015a27f46eb883326160ecc5f584710c063a24071402f805e013c0ad912b00860266043820f19a5009643180090bf2352424d802529b60fe43298da12976346c31a81e528f90096004812106d617e46a4934f295601f40128d1b02f62f42021c5f906f6172402185c4805f013c0ad81130d0a17444048a0513fa300c5eb8f3b188200bc043831519ae01be93d8874805f00240898809140a300c3428c411e76282444389ff1396350c2fc8d4900ca08c4ac483a1005e268c0d8812d116a323c208828319f500be00485f9069a00bc83d4065801207ac0f0935f04bd013e2fc837b0b921714021880913fe350c2fc837b0b8a1194131804e80c3159415c8874809f031ca2087ed0d461ed2021c38309360f64a4382b304c626141ba808480530e94390401f84c60862007ccf3014e4bb2005c31f0013007c00786990012013c095802902d2002c0d681150376108402186bf030e08dc5518a211226247c03088e7126633cc5e58de124ea493c9ae8098803f003c0328263003d019600480430dd2343c3c28064809f00a40048169001606b408a81bb0842010c35f804f030e08dc007830d1546288434c8913123e01bc4998cf31796378493a935d1a4a49ec04cc74b02ae2b6a027c009001e013c0de802900120262027c0430052039200fc0090842002c014872f003d00264048a09110e00240278b03001200a4597800b163e46a48e6818d299621147eb404f80520024005804f01d2037419b40e98016002402195a50f0a0632073d11100410026021856301ce021c0058029001220244fe8bd713460f94500884903f21e14a08819c81cf158c004800b1346010c014819d1a2a3ada072c2630605010e021802902d203ac3c6806580160a32021c029001603a4110815a8017010c007800b0052098c39780290016079c5e79339030d014e1be876506e5010e0058043024600a408a84210222039401582768087002c021812b005205a4075878d042a045421081e70462039c1cc8bcf027626fc255892701be47a49278232808717e40058029042a05a4075878d03ce039c5e78187108e21241b8864507b617b453e84c1091a33942e5402b84c60f42005c02900160674029802b00ca002c029880713fa2f5c99c804280cb002c029802b005241ec99c8087101227f46be91a917ae517c2e8820f159d002e0c2805300560194014800b146a2cbc5928ae91606203c4ff8a0513a233cc75d8d0501ee2c84a0c86e71646377405e917b152a0f4a07bc80f140e34e45028d0513fe33cc0a7804d01ee054441a81530aed002e0c2800a81ef493c02680f1033e1b7c5028d0501ee227442491c908c5067e4058a071a7219240d0400b8052002a0c2c0650ac62c94574880f13fa2f5c029802b267246c458e417f807a11ba0a7c74d05ce20cc1498f9e80e748fc5684065901627f45eb85d10ac601cc0328ae881e31d2c2c08dd70a66322a039c0530056090c0398563160620245038d39140a36646828ebb13fe33cc51a8ae900561a642e8840101e22c84591804d027250e48ec864b10ea26743ca905f03f623748bd81da8273211c425879321e60d5a078c38300520dec224912e80e7014c015824300e5024e25f86e71c12084c2fb405381d2014c014819c80a703a48d49127005241ec0ad880913fe310c7028231140e34e45028c031b323aec0048699080e0b844238849179e3cec0c1820f00a605949278139112e04cc483896f01ce03c467183bb0b05014e42481830c8a08c420380530266053c44b8093119a241c474946501e20bc4848414f99c2333c96e856105021364ac285350c29014e2ff80530bd904f64038a0518060ab42e988468273201c0bf8f3b033d04a62ff805307b103c6ac282ed0f9d03b656987c881d3158c0748b2b000a4712074c0290ac62cba073c6050251037e32483f3109501ce01494d880a712dc25d94db1bb101465d28a59170e2d0c5b48b1500a22032021c20f054d00fe0d288630b3219542ff8680807733cc44381d325d900a602181150842003c01486e3061e0e641d7893300a605bc078813b0076186c1bd838102461df4074812b130241c42ce80df01ce00fc0d6828d07be42ec09c8e84807f10841d7830f037600fc03981a310722854507897d208a250463582e306dd03a61bd812304a610841cc891d0376053c088866d0cd629ec3fd82ff035900ee0298391008604542108029022200ec07680e9024503b60148043084204541cc891d0222014c01d812b2362061c00780f101460c3c0dd86e301da06b41ef8eb715761e140e38cab0dad03b61c886e310c600fc09e81a507f625ec33e82231fea2f5424685c124da307a01dc391084204541cc891d075e0c3c0dd800f0dc6053c2fc812301ca29ec19681ad121e218c01f803b034a31ac33f81871e5a165c1f7813501da57cc159414f8936062c62d818681e310841d7830f08025064095812301e2186c4c0811081e3506409184010722108408880e986ba06b4431824a80a7010c2108115073224cc1d7830f0376003c01486e301d2) (ReplayFast.packedGroup 6 0x4b72029c37d024e014ca8781290e66150467c80090566034493092bc825300242c9849100a60df409395690a9e0e5409480090176543c1b58d9b2a260fcc40589ff140a27446798c03007e3b7c95e83a110660c44323812d174e2c5c5d691af03a104b67b3835716f104a600481ef0799049e00485a902aa047c64488090a4612544ff8a0719e634e4a66807b0e6620c441980e587622faa03dc0091b521aec0f780f880a3002403d8079034e0f14093403f885a291201bc081006d00c6004800705ee00a440489ff13fa33cc5eb80e5009200c4094803f05921e0474582630b3a114c06f805101d2020c3cf82b482530024431837b04c6047c3be80472ad207a424a8d71184a4d0c17f82af04e604a42c8801907224cca094c8630ea631cc33c4047823e011c3be812900d7002424a848d0d6201aa094c00906f61aec2e68c650136165c1ca8586823f00241bd81a7078a03d40b685cd1b5e11fa023cc19001100c6004802901ca20244fe804910c62f5c4ff8cf3000e0bdc26881ed008e166401f82c90f02114c74580e90f0a106406587330efa0be46eb81a7070216bc018835a81d321245e7890101062d0a072c0090052001c4318121011e02043be8c89006e0df41178645071e0e4442394db00321e1417c817b02960b6a040c00910c60dac03d81a7070252ac07994da806f002417b805504c61be409088630efa3224040814306fa124417c80370a9e15bc3de408f801204841b58fa506f61df464484952ad2153c12d85cc807f2ddc4c98e5c805300a440489fd0ba2001c027808f01c200fc5a2800501d10386004838306d6037497880e100f60f141c092bd10ee034407780f90566098c17983a713090386004836b25e20e0c644837d04c6544c1ed836301c2045a047c80913fa17440278029140a300c003808f01c600fc59b80e501d3098c5a140e58f2e0a040c740e380120bdc1c1836b024206ac8c292f113ae07c412985af1912038698780b5872a0aca014c007005202b62fc838300860dec85c85c90bda092426540a980120dac7d286111912275c94b83a521720e542f48fc8814f002c0ed845880d7026ca6e40298012124c8d1821f0052319430d8c50800f001c00f800700d62e6c5a98a512a2e01be64788091b2627fc504803919e6221c97692e11bfa14dc259406b800e02b452a8b5504fa20246c9806b13fe00e4679825925da1d3c476403987be02d2017c315101227fc4fe89f3127d001e017811302b61a14003816519c201bc67182c7101a27fc50289fd1a8624fc66c87bb0d0a300c9b9831d1152235c79d81d106d200e2037c007005e044c0ad880913fa1a145028c0318823cec0b280df1132338403782e11bca04f45dd87bb029101be1bd8809140a300c431826304320384067402f800e00bc0378b83167e2f6457b408d8c8a08ba037c02f000e02b45a08b8517b22be2024c04f167500ee0048605024900be003802f17362e0c528803b16ea202c2ce89ff19e61e0479d802d010601ba01dc007005e2e0c5cd880f13fe33cc79d909b01be21f44cc8049011a00ec5cf408d800a01be1318b9c80930f6c074403b801216a41b580a72956375c419852307661882017c0ad00120dac40489ff08aa1d52003c049005e01bc0038f8f011a2e6c5a98a5100750236024806f000e3e3c017808d14aa03945aa408d809201bc0038f8f005e174440489ff140a27f46a18c0317ae362455e811f009e01ac59a406f809217440378086800f01242e88007167e01be40489fd009f0fbc18a8bd702ed001e02485d1000e202c4fe803f96820fbc18a8bd72a6a4924692806e800f012401785d10d0a001c40489ff140a27f46018bd7157a310408f803f079e0fbc0b9403f901227fc6a18d891c7a013c0638733070627f45028c03157a2f5c6cc80070ba200fc02b812901c602a4046816f025a0fbc567412d8d0a2cdc23b8bbd160a072c72b83c90069038e0048863018e0ddc180843d047a4bbc071412995d602bc10492f2823f2ce44c98340807f00241c180c710c617fc2cc803f049a1a04071843904790126024802f19c6047c00fc9a3003e3ada08fc0090226056c08f82e125ea0fb208fc0dd224e1efc0ad81130d0a20245028c0313fa31046cc89ff1a86338409982cd052237bc0e38733023e44ac8178e57039614c41e48584823f00241b5815b0602070411d8219284d01260178049023e2e6c5a98a512a2e00ee5ba8c8f1012364c4ff8a09016a187401d411f809200bc0568a5516aa09f4072cb7700d70ea44048d9313fe282405a861d19e6221c12c8e851d6e22d46b784108093002401785d100922e6c5ba8809140a300c79d806b173e4a94647884707b60fcc1a3934e80d700245cd80e5162220245038d39140a36644ff8cf314a21efc431812115ee029c6eb88330c36187430f838301ba0ec433f806b16ca06644ba81159b5616c401a40e590123cec5028c030ba203945cf8c8f1af60f6c1f983471b850396004932b101227fc6798a5106d6218c180849701ca00646eb88330aa2187402f80e984c651c2024c02f015a2ddc52a880913fe28145038cf31d7634e412c80e9162604545d38bbf23d249a430f80dd0dbe2be45b38049009a50e409c4115901228146cc89ff13a2350c52a87bf15f203740538b671bae013423b89c30c3e))) (q (q (ReplayFast.packedGroup 6 0x30c6c78b6516220c2c57b40c396d22bec1858b14817300240108057000a0ddc37783010172507c13381f9038e202c4ff89fd1a862f5c13192f31686363c59f40158bf244bc00a85c4807b00243d385f9007a352424d8ca701f6131404f8279066a0042049c477040501be5eb804901be01bc927835716ea2ce4048c315021101be5a2803f862a0402010c005012201bc010880904c627fc679945904ca191430d86e7007e03e414782b2807f024c0028091283201bc01080c3101227fc4e8803f04c633cca2c84d1106602f493e40f980121ccc13a86b70922121c0f881e9027e01fa061c00904c602440378021000a10bc0b88f8f0e66202c7bc89ff1e2633cc888927c81270014048802100de098c37384bf277644942bc80932a5d02767e98b448123027401082630122030a04ec06f004220244ff8cf3285e186c13180c7000e3c4c30285c508ca11047c9837e80430024010873300de001407f8263021a08b404e81251ef20e84093814701f1049e20b8008824b0024086809d0dce08b4399836b0ace3ca4644828f260220244ff8cf310660e8495e957300aa162417a40f99016281c69c94cd13fe33cc4fe806f01f1008607f802100de202c5038d39299a27f44ff8cf301f20246200800480430024002836b01220014037826301fe202c4ff8cf313fa10045038d39299a13440638be92942056401083b1023602f61d88159101627fc4e580bd020b1e2472291110712041205ecb79170e02f458a411b973e2deca3a8bad08824cf43dd831d0611008637a802081ff098c0029419018e01bc07f811b0c0a0dec2e28465088210dc57d8b8717b22d0a08dc0090bf6298c092861b1bad03fe0048263000a5064063836b008609046eb861b007503e602480df0152493c1ab8b3917b22bc2054cafd17b22d12048c6e708765762037c06f01221ccc4058f7913fe33cc418826301fe3c4a048c00900de001407c80a90122072402a80770b321bb420080c31e6a032c16786111e4e01fc129813f0c8a57c415940cb9e820022061c0c710163de44ff8f1319e6032c41840778b321bb43d38077202e030ca4689ac812301bc08d87330122202c7bc89ff1e2633cc07f88308123046c39980f900de02a47c787bf000a1afc38b924110163de479589fd058a2f5c71082c313ba3c8c0488b7082370024037800502e2098c063880b1ef227fc7898cf32a2a03fe037800501f2100406540f9800a01bc05480f900cf00242cc86ed0c0a0dec6a4803b0b8a0c9c0f281c900ce123c0fb928307220a94aa040f9800a01bc067c0090b321bb4302837b00ce352401d839100ca0c9c10b8c9d038a0bf415080fe815300240378599000a1bb40548055019e04dc7a08f35059e02ac1a7807f0a3e0366129839102e9033e0378005015a202c4ff8cf309de098c06395151ef23c4c065cf7902b2202c4ff89d1007e272c67992ed07622d3c5a680df0b3a0ad44a5879f04da0412056c0a90c0a01540dc86050b321bb41bd806700760e44a5740a9801208741b683bc80df00240028599101627fc679806f013a015416780a90e6620c430d80090dda3d0479a807f034e0a64431804100f603cc64e801905f2032a054c0090dda3d0479a807f26863dd40d39289205607a419c811b04a605b2037c00510c6010440589ff19e6098c14c80c717d23de430d83a100de015403d80a58dda32749448f39032e0be417f807f0032152c2c4407b90c60694052406f801201d415d940280830024020806d05a900e60ee800880531e14a794021a1f6002200fc04505e9001e4048cf529410016010801f005200840028b5504c63c72002c0290042001c34c8263000a323c52e806f16b10016a90800507be2d62014c02100522d5413e83a914aa098c5d2880d1ef2282401c888717ba212445a8a02805302b4014880913fe274401f82631012281460189ff139633cc4e880290042001c34c80a900f63b6484d87970d1a37fc970864929fa3794160887d093a37744b584a70a1a1c92056c5d104c602a601080070d3220245028c031db201ec3468dff25c231040e1407baa422d5c52c806e806313740044029801200840038155015a202c4fe8bd70b521efc0148cc304163e3c5358f2b25c24dc45a18bd915f500a6010880b140e34e4a668a09110e27fc67980070d3200a45aa827d162626ac9768039184604ba014c80b140e34e4a668a051b323cec0148b4f160e2bb45a5909b01be12ac183402987be01ba010c02902b6001c03d82e120f600c44048c8f140a27f410783f1180603840b282c719d22abc6f28967004220244ff89cb0d1a0fac9c740318052056c03d907b000e0554056880f140a323c601820f0062033a04cc0f9015101ee004802902b6001c17b912b01320024003802901b2056c09080370102038c0998c8902ca0b1c03d40d98012056c17b912b011e021c2748020806300241b58fa50062322204ac00906d64bc41c180dd03de37dc99580d928fa38040688c4706fa0254159407b90160df44fe8889045d00c624a807d0eca0c9c03d402984c600c4a3b80090062001c01481a7078a21dc029c263001201e41b5951307b610fc9d4934e8053002400380290062049c644852300a620244ff8a0513fa27446798ebb180600fc131950f2a222b946cd951323861e044808e8b0622) (ReplayFast.packedGroup 6 0x281c69c8a051b3234140028021000e06540008f1313fa1efc34c94cd25da020c5a58b0715da2d34026861d0dbe2054484897111be00d405385ab0d2a10a200dc0090dc6255c75394f1003501ae00486e3019610bc0b88eb903de3e3c3be94f100ba03640a082c503f23882023c009000e008400a80050dc6255c00087331d4e53c400d8f8f00123a9c0b886e310921e14963934d05364834113401b8dc6032c129902b1d4e06240b540159baa0054131801b0b520004a2c927d106605647898789101628145038ebb1a7242a476494cd15a500560048005000e006c131800100421ccc0b8880913fe33cca2c861b105e09949668a09110e281c69c80152b32533418880df0c8e011c39b80f71629011e0448bad16b22c5c3a183df1535006e0048005000e008437180cb032a157c03f80f5041a1734246880b13fe33cc00181e91b5e27848154003827e0354af882b3293e4d8c0c99518800320244ff8cf300d6006c048880913fe27f45038bd71a72011c0018a45057e28e400080ae808f20244fe806b00360244399883104c620cc02383b102b20272023c26300361ccc41983b110620564048806b008e202c4fe8bd701250246004873300d6011c002800706d6159c638880904a627fc679883307424af419f80d125e21abc131822d051e4a4415995731532336a00dc091008e20244fe8bd713fe33cc035801b106620c40ac82630762024c0548a59202a28e2054c04700d620244fe8bd7012227fc679801b106220cc0ac82630762024c04ed1e9060a02a4016804f1685024e52e8bad16f653e404e8b451e2218743ce81810626180a00dc091008e001440489fd17ae27fc679806b0d7e098c20f8f11179e0c540278f23005e191c9d18f7105921c641ab801a805b16740164091801200840238007000a05c44048a071a7227fc679836b04c60244419883107424af419f80d7038e0ec4a6680c3012602a60ac89ff13960412049cb6b162e0c2c57e409180120084023806b1012281c69c8a051b3227fc6798407000a02240498a5d16d62eb45bd8b1701221d0c3c0883510f60e8446992bd28ca566406b8daa812702244048a071a7227fc67984070e6e1d348f48b6914b22c545bc878110f6234ca328093070602fc5668afa81270c447da802c812302242038a5d16d62eb45bd8b170e861e0436f88cf12e2519408a959880d700240108047000e001473d85a9023e20244ff89fd140e33cc69c94cd00d61ccc7828dd71066056404885670a9602e2048c009008e008400380051cf601ac3998dd7101227fc679883302b20e8408f8f05140e34e4a6689fd0b520244357947b076202a2048c2f30a460392035c00906f6001c0028021008e39ec4048a071a7253344ff8cf313fa047c2d48da90126098c03580912ad2375c419849502b2522c05cc07f050602a65f58ad3017202a48548769017b2f6402740a98152013a05ccb0515d62d140788b36812700242e685c90d623092048c009000a001c08f8da9008e39ec40489fd17ae098c0359569092a522c20f8bcf1fa6013c0838769015101ae004837b013601ac97c90b918ca0ce419d83951b3a161a044c74b0e822eb2023c007004200140ca8047001201bc3be81a710c60f1437180cb04a6255c013802300f603cc00c82f9088a0f6c665828480df1b8c35a94f100dd007e004836b003e0fec221402380921b8c1c18023021a01bc159813f0ef9009e0138124803f002437186b52686371c24584350f5a007c64e406f8dc61ad4065886302ce0e440d280d9288a01fa024c0090dc60312023c005000e00ce004855f26861b8c065807f01ea36bc023400784c6031c0108033000e20246eb815913fe28146a18cf31d76091c0248f13011249f43c485a91d9203b2024c03304c60124010880913fe33cc4fe80071a860ec4063824713a2375c0ac83a1000a1afc04880930192046c05e80b908da525c8f3806e817300241b58f2900120dac95e833f135e035c0e38cdb12be030a049c0090462024c5e7884901720f6c9e940938016031c82693a32892270c0494091801200142e88383009e02e41b5809101f3032479480e9935e02fe004836b06ca336c2fb83fb10b102e616b9496812300249e983db1d820422024c5a90066098c0108007101227fc6a183b1018e091c1d08dd717d6148c299804901f203fca4b80910fd9012603880088067098c0108033009232d4044c0c71a8633cc4198f1307522d2c5a985eb169901260198263018e202c7bc89ff1e26350c6798be9048e51342d480be806702e4010810104c620244ff8d4319e6031c41983b10766091c4fe8bd7000a022430d87bf0d7e049407d804901be00cc24e8e8b01d10496004836b024208bc1c8838f0a89040600282630ba2022430d87bf004e098c063880913fe33cc4198d4313fa00840278101166e2cfc23b87ec821b218c01195f10b2e150433f81a52511009e004838310c60dac090867f034a3274084802729560dd491c4109a7be13e205cc7bf017203fe0108263018e20344ff8d43048e27f45eb85a91ef20e8407c803384c6031c6eb80050d7e03ec08080ff0065040613180c7101227fc6a1824713fa2f5c00286bf01f603fc0278b3e81ff20244ff8d43017f1a1c05f40e98c06280c07440fb807e2d0a07cc00906d651ec95e81c701ae)) (q (ReplayFast.packedGroup 6 0x4ec1288057264a03247f38aa9095212942d089b1185627246ff8f510e4a07e443780a312d2094c28685af27c900661c1886300ea11ec1be8040802b039400080db005a048c07580cd0d0a1efc03882630346004c0068015037a0064095859d00861924323801d137e3e1c6ff8de5155e17844b3831d048a3f9c4e68387182d006600080db01ca033408881230d0a03741c1813b04a24c942f580a1094a26c44dc8c2b1392319c8d78c17205e29dc29240158002048c066801502564c5409d80a92656218c0388301092e08ac014801881530b5403880a904a5005600080710246033434280dd0276094400a402d800200fc1bd886301d600b40c3829d04c6068c12a800101ca068c088812b020e033407586450c8e19248f9813b04ae066c4e385a30b4a24942df8878805b000406d803f0256044406680eb00e200b401d81bd0276013413181a30026003412b9313137e27144e58c6726da305c13684e11e2e259c55740e5800206ea06dc001084103563c28d5c8163002437187a7026e454414d86d6813f17e4058827a80cb1bbc2fc8e8d0162027c03282171d8a37140ef826117a24d7c3ee87df0cf1034e0388024801310bc00440d190ee002204fc09f0011033e1058008819310f400440c7a69e0022062c1210011030e6448008817b4af400440b9a956002205bc0ef001102ce21f80088137026c00440b19a920022057c957001101b6036800881530cc400440a7aab60022052cc850011028e7d98008813b11540044093a97e0022048d3430011022e9e9800881134bc400440879c020022041cfa5001101ee66d800880e30dac004400b8016075a035c345001101a61e1800880cf07c4004406386ee0022029c0091912069c029405d801211bc329840101f1013e00482411f4a322424a85cd01360e547e484c329b60bd49cc863122460aca025c44d001101261fa8008808b002408780a501460fec17a94ab008a120c25c886c804b0024012804908de028c3d684c70ca6030471280e880931bbcb0183010911011e3d48ca70fed00b600480710c6a0d34012830110c6125c0258663008e492c00c83750566521c0164047823a18c49aa957303b20aca00ecd4317fe0072021c6851d9a12bc256801d130e26fc2ee80b71afe213a00ecd43139624fc3518725063a0c6c00e40058012020443182f905fe08ac129807f050a01ec219801906ea001201dc00906f6181401d85c50b92123ca45404180124d0c3079403080a0b6465f403f8706218c2fc837b00c611ec6d08d830b89005635189b919620024995801517a2009404080290c360df41728ed6805300240408301009600a41ba82b301a24c3c016d2bd083a336a014d42d0011005600491ff05e900168eb82b28003000400a907b007e000400a80050362039c83d40058052000400a907b005a0014004842f04c6058c4af800906d6336c9a780fd03f20b4471681fe805b000400a907b005a00fe10780e6805b002400280290dce000400a907b04c6058c14782eb108e191488883db0362336c9a7836b04464a3c98081f101a6036a014c001002a01a483d4015802a00a40028001032a058c043820f005a0c544f8402d862a338402480332256338c40489ff13fa24a45eb8d25179e492493d92f31fa6225444e81fd119625740458723127500a60048005002a00a400086e3085e00b44d180031d6e1e1436c94f303f201740e381fe800700240ca86e30196157c03f80f5041a17342468003044636bc6e2829f221d00b637180cb0066094c01340298002001400a802d134600a40438315036227c2014c6e301963cd403f82630156036475b8085005100b600a817900090056002800102260104671880913fa2f5c3df86bf002a021c18a803f009e1a1c9c04015800a000400a89a30362044c016804119c620247428eb7140e34e45028d0513fe350c670804302ca0b1c9bb826302c638d4211404380121e1409985d1224e015c021912b0dde0db41ea93d31aaa02c417481912799010e0269439237e2b3a020c015005a00040898133101227f413182bd224e01040009127134620244fe8eb702c61e7c0d88d251d0a28146cc87bf19c20014021816526ee2274017912b009a0c1c5ef85d30f760a8c5dd402fa2420022016c001002a06c4002802d19c61004163840102ca268c405937713fe350c0898ce104c6058c15e88d7084500b600a8005015a033c03340158002001400a802d0226338c40589fd17ae27fc16687bf0d7e011c043804f007e1a1c01740478012218c4e8836b004e08f430d837d05de16ec9a18da2805b000400a800519c6044c67082630802058c15e8165058e202c9c089fd06363a2c06f80b31236406444e4015800200544048a071a7227f40029127005a010605e8086805b0024893837b10c604cc1b5802527d209048958a1f01ae0b446d580fd033203cc17a40218c0624042054015800a001e4318040800300540108809140a3aec4ff8cf30002001c93e8831106605641318f1311e61e248888e4523f63b240c192dd0812472443a8a3d0059001e0048005000e005401088091412221c4ff892919e60004399817104c65164044882f11e61e04a8483df25ae104445a84131fae29740814021800e008400a80050002011c4058f7913fa2f5c0358f79101627fc679883102b2) (q (ReplayFast.packedGroup 6 0x493c06f911106ae285450b8941139e0e4c393401184c600040068003000e036c002800b01ca01c42038123052e03343978011027609448f3827f17ea26c45fe8d430c3e272450b89e30e4e017412c91fb04da08c453f40118802001a007c0010006098c397828d04c6000400280e5000e036c001800b001a0a5c066872f00e20044095803b0276493c04e837b13c6090439c911107b6246c02f808b12ce3054007844b0a190046003807102fd002e13180010345001e00081610002000c06d800501ca03ac003813b0f1a098c1e881a3001606f40088187108e3b8c4df89c119e62794a898d7d22f61ce43e48e9f1ece265c00e8bea802300041318007027603ac00a8011025500560018001042a001c005809901c1002e0018001000a03ac003813b04c6068c10a80110256002c009d015030d0046001800101b6001407283d103460a243468f8d25c228fc4df400b81a201a404f8094800f000407580070002000c06d80e5000a08540068263034603ac01882890d1a002c09584d10f1a47a4a89805301be21f451f852312ea278cae3400d8006036c000802a8017000406e8007830e4044002c003000205a2001c00101b6001400981a3000e004411b800302460034095859d035a0a741d492ed1d6e2854507894118d61c8c1cb40058016065400240118002036c072800d0256000c09180110276001400586e30196094c2ce8007035a02c400d81a300261df41d483df25da3a1475b8145142a283c32286490c8e1e144be8c6b1b2a0b8c01082b304d604d41cd401181b60004002800b0dc6000c091800d0256167400381ad0022061c0888107002a004c01292ec802b001c002800b0eb6033c03b4011800a002c37180cb1e6a01fc0038003001202c4055834f01b202144c2805510d900360068001030e17440038010801b000c00580050dc6003405780070012030408c86551b76006c00b804b0ef9003614c800a800f000400681870006048c003812b0b3a218c00580050dc6032c129801500de1df40d38285022219146494015800a05e4005400d800e218c00580050dc6000c01c8071018a02bc028877d02ce069400f40078006002c00286e3053202bc06980cb04a6098c01140058002001c0958111002a061c00281ad001a0062012c001046e061c50a891f19e20d642ef80d508a10066a9980da802b00040018005035a001c0959377005206f4131800101b603940d181230b3a033409883df1d6e285450b8a190f3a25f4451888724a6016c01040078002001400381870ba200460d682630026036ca038fa71d0a3adc0be8060800f000406d80e50006002c20082510276044400281ad019a048c3df82630346004c14b8007037a01342f5827f13722ff469c8c67142e422401a84d5037d001e024800a800b000408880030246001c095859d000a061c1318297053a1032003c00101b6002c14c813b0222001c0de804d019a00140c3800304a2048c3df82630346004c14b85eb04fe26e469c8c6700e640bc01a8ccf062625ba003c00b0532015c1c188630dde018c18080c9014e1fec3fc8253193a069428240058002000c005807110c6020401280c502564fa4120800500aa125c0238045047e186c01340038002036c0088003046e061c0d6800b000e0054009829d06a6283c97640158016065400340038016001ca0c80028023002c0198006801f026c00080cd0b9a4d84232807d153a07d45fe806b142e0e8415840078002036c0728111019a16a400381ad0752003c0c3829d002204ac6db891d19e624a497684d51a0e3cb43a7814d11d9004600080db030e06b41ef83a9001617e46b18ccd19e624a497681311a0e0e5c39987a70c3609a4008400f8002001c0d6800f037a044400580ad027600b409582630002036c07280cd07be0ea40d18013052e04c475b8e85002a285c50c879d0c9211d44518018805b0004066800b000e02b40d6803d0bf2004c14b80970029001e000800f037a0444066800b000e04ec026802d030e0a741f7802f0256041c5fd82cb123a00341bd826301ae350c12e81a2805f00b443185f907060dec0c5912f277e19f2016c00f001601c401282410126026c062800b06f600b41fc94db04561eb426183a70af500b60058071004a01ec05c863126aa064c05a400f8002036c088802d035a00a40c3802f025636dc007891c805f002c085805700c900b600586ef06024fa40368863268a1fec2cb8040805300bc005400d80020c5a005c00102c2000401680eb04c6068c346800d0016529c0c3400b800200a409581230b3a002c0758081006e0314061813b06fa02347ee402d8002098c006800b011e081a014c00102c2000401f800b04c600340718206803b036c072861d0c3e1b7a00cc8871535005606d90b725d9002e0008161000200b409180eb019a1a1400a8187053a0fbc00581bd040a0064095859d2035006600080eb040a0fbc00c81a90345006600080cd07de218c342811117f224846018de70f0a006409d8251049d00664318599049a39d4129400b800200540c383ef053a00b409180eb019a1a1411882630346004c0068019025609142ce89cd055610c44278725136209ac137826d0c8e2abc46e896700163c5c35440198002036c0728263001a004c0d18015053a061c016812301d6033434283830032) (ReplayFast.packedGroup 3 0x50002002c00982630002000c397828d0002002c002800f001a048c0388011025600543498695249e47a404491110012001c000837d00e20f6c1f9807b27320164318822b016a02ea004c00700e2002406180910702029405e80b702ba005c1fc94db04560e9c1594017800601e403880c7275202ca008c00700e211bc1bc80bf0112021c08b8067074e094c159930f02ba057c05e400d8006098c0038001000a036c0068009037a1cbc00893cf0359004600380710106030c03e83a5013e013a007c263000600043978297001e048c00a80110519005600182630002001406d80e500160034397812b0b3a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472534 : (runProg 6 (evenMask 217) (s2472534,get4 s2472534 0) p2472534).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h29 h44 h45 h52 h58 h59 h63 h64 h76 h112 h122 h125 h191
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472534 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z2928 57),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z903,Z3860,Z903,Z903⟩,(R (R Z1584 u93 93) u127 127),(R u112 Z2255 112)⟩,⟨⟨(R u7 Z285 7),Z3333,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R Z1056 u69 69) u93 93),Z3954,(R (R Z1056 u69 69) u93 93),(R (R Z1056 u69 69) u93 93)⟩,Z1718,(R u112 Z2486 112)⟩,⟨⟨Z478,Z3524,Z478,Z478⟩,⟨Z1207,(R Z4030 u76 76),Z1207,Z1207⟩,Z1847,Z2689⟩,⟨⟨(R u7 Z704 7),Z3713,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1425 u76 76),(R Z4123 u45 45),(R Z1425 u76 76),(R Z1425 u76 76)⟩,Z2023,Z2804⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3103 u123 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z937,Z3897,Z937,Z937⟩,Z1618,(R (R Z2351 u45 45) u48 48)⟩,⟨⟨(R u71 Z311 71),Z3385,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1093 70),Z3972,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1746,Z2560⟩,⟨⟨(R Z525 u76 76),Z3577,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨Z1274,Z4051,Z1274,Z1274⟩,(R Z1904 u69 69),Z2712⟩,⟨⟨(R Z763 u48 48),Z3754,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨Z1481,Z4150,Z1481,Z1481⟩,(R u57 Z2074 57),(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u125 Z3193 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z975 u28 28) u52 52),Z3915,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1635,Z2374⟩,⟨⟨(R u1 Z376 1),Z3437,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1127 7),Z3992,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1783,Z2606⟩,⟨⟨Z619,Z3627,Z619,Z619⟩,⟨(R (R Z1318 u89 89) u122 122),Z4071,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1941 70),Z2761⟩,⟨⟨(R u65 Z824 65),Z3787,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1500,Z2158,Z2862⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u112 Z3309 112),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1000,Z3933,Z1000,Z1000⟩,(R u65 Z1679 65),(R u112 Z2467 112)⟩,⟨⟨Z433,Z3495,Z433,Z433⟩,⟨Z1170,Z4010,Z1170,Z1170⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z670 70),Z3658,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4103,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1976 7),Z2783⟩,⟨⟨Z873,Z3826,Z873,Z873⟩,Z1539,(R (R Z2195 u44 44) u59 59),Z2896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z913,Z3864,Z913,Z913⟩,Z1589,Z2263⟩,⟨⟨(R u7 Z293 7),Z3341,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1065 6),Z3958,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1724,(R u57 Z2496 57)⟩,⟨⟨Z490,Z3546,Z490,Z490⟩,⟨Z1214,Z4036,Z1214,Z1214⟩,Z1851,Z2693⟩,⟨⟨(R u71 Z720 71),Z3719,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u29 Z1430 29),Z4128,(R u29 Z1430 29),(R u29 Z1430 29)⟩,Z2038,(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u125 (R u121 Z3148 121) 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z947,Z3901,Z947,Z947⟩,Z1622,(R u112 Z2357 112)⟩,⟨⟨Z315,Z3410,Z315,Z315⟩,⟨(R u70 Z1100 70),Z3976,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1752,(R Z2566 u58 58)⟩,⟨⟨(R Z548 u28 28),Z3591,(R Z548 u28 28),(R Z548 u28 28)⟩,⟨(R Z1290 u28 28),Z4056,(R Z1290 u28 28),(R Z1290 u28 28)⟩,(R u6 Z1914 6),(R Z2724 u61 61)⟩,⟨⟨(R Z786 u76 76),Z3767,(R Z786 u76 76),(R Z786 u76 76)⟩,⟨(R u29 Z1485 29),Z4155,(R u29 Z1485 29),(R u29 Z1485 29)⟩,Z2117,Z2835⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z979,Z3919,Z979,Z979⟩,Z1639,(R u63 Z2401 63)⟩,⟨⟨(R u1 Z383 1),Z3445,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1142 71),Z3996,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1794,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u6 Z638 6),Z3635,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1322,Z4075,Z1322,Z1322⟩,(R u70 Z1949 70),Z2766⟩,⟨⟨Z847,Z3801,Z847,Z847⟩,Z1522,(R (R Z2166 u105 105) u122 122),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3318,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1004,Z3940,Z1004,Z1004⟩,Z1695,(R u112 Z2471 112)⟩,⟨⟨Z442,Z3505,Z442,Z442⟩,⟨Z1178,(R Z4016 u76 76),Z1178,Z1178⟩,Z1828,Z2677⟩,⟨⟨(R u70 Z677 70),Z3665,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4108,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1991 71),Z2787⟩,⟨⟨Z880,Z3830,Z880,Z880⟩,(R u63 Z1544 63),Z2205,Z2901⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3095,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z924,Z3874,Z924,Z924⟩,(R (R Z1609 u28 28) u64 64),(R u125 Z2310 125)⟩,⟨⟨(R u7 Z297 7),Z3372,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1073 6),(R Z3962 u45 45),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1731,(R u57 Z2503 57)⟩,⟨⟨Z500,Z3564,Z500,Z500⟩,⟨(R u57 Z1225 57),Z4041,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R (R Z1878 u5 5) u45 45),Z2697⟩,⟨⟨(R u71 Z729 71),Z3742,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u29 Z1436 29),(R Z4134 u45 45),(R u29 Z1436 29),(R u29 Z1436 29)⟩,(R u112 Z2045 112),Z2813⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z951,Z3905,Z951,Z951⟩,Z1626,Z2361⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3422,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1110,Z3982,Z1110,Z1110⟩,Z1768,Z2583⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3614,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R Z1294 u58 58),Z4060,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1921 6),(R Z2749 u113 113)⟩,⟨⟨(R u1 Z802 1),Z3775,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R u29 Z1490 29),Z4160,(R u29 Z1490 29),(R u29 Z1490 29)⟩,Z2135,Z2844⟩⟩,⟨⟨⟨Z163,Z3301,Z163,Z163⟩,⟨Z985,Z3925,Z985,Z985⟩,(R u1 Z1649 1),(R u112 Z2412 112)⟩,⟨⟨(R u65 Z399 65),Z3471,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1150 71),Z4002,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1799,Z2627⟩,⟨⟨(R u6 Z647 6),Z3642,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1339,(R Z4093 u45 45),Z1339,Z1339⟩,Z1958,Z2771⟩,⟨⟨Z858,Z3810,Z858,Z858⟩,(R Z1528 u93 93),Z2170,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3322,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1027 u5 5),(R Z3944 u76 76),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1701,(R u112 Z2475 112)⟩,⟨⟨Z454,Z3510,Z454,Z454⟩,⟨Z1187,(R Z4021 u76 76),Z1187,Z1187⟩,Z1833,Z2681⟩,⟨⟨(R u7 Z688 7),Z3690,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1406,Z4113,Z1406,Z1406⟩,(R u71 Z1999 71),Z2792⟩,⟨⟨Z889,Z3835,Z889,Z889⟩,(R u63 (R u29 Z1549 29) 63),(R (R Z2219 u105 105) u123 123),Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3099 u122 122) u123 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,Z3879,Z929,Z929⟩,Z1614,(R Z2324 u105 105)⟩,⟨⟨(R u71 Z303 71),Z3378,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1079,Z3968,Z1079,Z1079⟩,Z1742,Z2541⟩,⟨⟨Z519,Z3570,Z519,Z519⟩,⟨(R u57 Z1232 57),Z4045,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1886,Z2701⟩,⟨⟨Z739,Z3749,Z739,Z739⟩,⟨(R (R u29 Z1451 29) u61 61),(R Z4138 u45 45),(R (R u29 Z1451 29) u61 61),(R (R u29 Z1451 29) u61 61)⟩,(R u112 Z2054 112),Z2818⟩⟩,⟨⟨⟨Z88,(R (R Z3183 u58 58) u61 61),Z88,Z88⟩,⟨Z963,Z3909,Z963,Z963⟩,Z1630,(R u112 Z2368 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3432,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1120 7),Z3986,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1775,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3619,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1309,Z4066,Z1309,Z1309⟩,Z1926,Z2756⟩,⟨⟨(R u1 Z809 1),Z3782,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1494,(R Z2142 u58 58),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3305,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z992,Z3929,Z992,Z992⟩,(R u1 Z1656 1),Z2421⟩,⟨⟨Z424,Z3481,Z424,Z424⟩,⟨(R u71 Z1156 71),Z4006,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u6 Z653 6),Z3652,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1347 u28 28) u59 59),Z4098,(R (R Z1347 u28 28) u59 59),(R (R Z1347 u28 28) u59 59)⟩,(R u7 Z1968 7),Z2778⟩,⟨⟨Z868,Z3817,Z868,Z868⟩,(R Z1532 u93 93),Z2188,Z2890⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3326,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1043,Z3948,Z1043,Z1043⟩,Z1710,(R u112 Z2482 112)⟩,⟨⟨(R Z469 u76 76),Z3517,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1198,(R Z4026 u76 76),Z1198,Z1198⟩,Z1840,Z2685⟩,⟨⟨(R u7 Z697 7),Z3707,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1414,Z4118,Z1414,Z1414⟩,(R u71 Z2004 71),Z2797⟩,⟨⟨Z898,Z3841,Z898,Z898⟩,Z1565,(R u112 Z2250 112),Z2910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z905,Z3861,Z905,Z905⟩,(R Z1585 u127 127),Z2257⟩,⟨⟨(R u7 Z286 7),Z3335,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1057,Z3955,Z1057,Z1057⟩,Z1720,(R u112 Z2487 112)⟩,⟨⟨Z480,Z3531,Z480,Z480⟩,⟨Z1210,Z4032,Z1210,Z1210⟩,Z1848,Z2690⟩,⟨⟨(R u7 Z706 7),Z3715,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1426 u76 76),Z4125,(R Z1426 u76 76),(R Z1426 u76 76)⟩,(R Z2033 u48 48),Z2805⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3104 u122 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z939,Z3898,Z939,Z939⟩,Z1619,(R (R Z2352 u45 45) u48 48)⟩,⟨⟨(R u71 Z312 71),Z3386,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1095 70),Z3973,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1748,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z528,Z3578,Z528,Z528⟩,⟨Z1275,Z4052,Z1275,Z1275⟩,Z1905,Z2713⟩,⟨⟨(R u112 Z769 112),Z3756,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨(R u29 Z1482 29),Z4151,(R u29 Z1482 29),(R u29 Z1482 29)⟩,(R u57 Z2078 57),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3210 u122 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z976 u28 28) u52 52),Z3916,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1636,Z2380⟩,⟨⟨(R u1 Z377 1),Z3439,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1129 7),Z3993,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1784,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z3629,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4072,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1944 70),Z2762⟩,⟨⟨(R u65 Z830 65),Z3789,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1518,Z2161,Z2863⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u112 Z3310 112),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1001,Z3934,Z1001,Z1001⟩,(R (R Z1687 u105 105) u113 113),(R u112 Z2468 112)⟩,⟨⟨Z434,Z3498,Z434,Z434⟩,⟨Z1172,Z4011,Z1172,Z1172⟩,(R (R Z1825 u44 44) u52 52),Z2674⟩,⟨⟨(R u70 Z673 70),Z3660,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4104 u45 45),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1977 7),Z2784⟩,⟨⟨Z875,Z3827,Z875,Z875⟩,Z1540,(R Z2196 u59 59),Z2897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z916,Z3866,Z916,Z916⟩,Z1590,(R u112 Z2266 112)⟩,⟨⟨(R u7 Z294 7),Z3351,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1067 6),Z3959,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1725,(R u57 Z2497 57)⟩,⟨⟨Z493,Z3547,Z493,Z493⟩,⟨Z1215,Z4037,Z1215,Z1215⟩,Z1852,Z2694⟩,⟨⟨(R u71 Z721 71),Z3721,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u29 Z1431 29),Z4129,(R u29 Z1431 29),(R u29 Z1431 29)⟩,(R u112 Z2039 112),Z2809⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R u125 (R Z3155 u93 93) 125) u127 127),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z948,Z3902,Z948,Z948⟩,Z1623,(R u112 Z2358 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3412,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1102 70),(R Z3979 u76 76),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1754,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z549 u44 44),Z3593,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R (R Z1291 u28 28) u58 58),Z4057,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u6 Z1915 6),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z795 1),Z3769,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u29 Z1486 29),Z4156,(R u29 Z1486 29),(R u29 Z1486 29)⟩,Z2122,Z2836⟩⟩,⟨⟨⟨Z141,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z141,Z141⟩,⟨Z981,Z3920,Z981,Z981⟩,Z1640,(R (R Z2404 u45 45) u48 48)⟩,⟨⟨(R u1 Z386 1),Z3446,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1144 71),(R Z3997 u45 45),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1795,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u6 Z641 6),Z3637,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1333,Z4090,Z1333,Z1333⟩,(R u70 Z1950 70),Z2767⟩,⟨⟨Z849,Z3803,Z849,Z849⟩,Z1523,(R (R Z2167 u105 105) u122 122),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3319,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u29 Z1013 29),Z3941,(R u29 Z1013 29),(R u29 Z1013 29)⟩,Z1696,(R u112 Z2472 112)⟩,⟨⟨Z443,Z3506,Z443,Z443⟩,⟨Z1181,(R Z4017 u76 76),Z1181,Z1181⟩,Z1830,Z2678⟩,⟨⟨(R u70 Z679 70),Z3670,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1402,Z4109,Z1402,Z1402⟩,(R u71 Z1993 71),Z2788⟩,⟨⟨Z882,Z3831,Z882,Z882⟩,(R u29 Z1545 29),Z2214,Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3096,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z925,Z3875,Z925,Z925⟩,(R (R Z1610 u28 28) u64 64),(R u125 Z2316 125)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3373,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1074 6),Z3965,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1733,(R u57 Z2505 57)⟩,⟨⟨Z512,Z3566,Z512,Z512⟩,⟨(R u57 Z1226 57),Z4042,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1880,Z2698⟩,⟨⟨(R u71 Z730 71),Z3743,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u29 Z1439 29),(R Z4135 u45 45),(R u29 Z1439 29),(R u29 Z1439 29)⟩,(R u112 Z2048 112),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z952,Z3906,Z952,Z952⟩,Z1627,Z2362⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3424,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1113 7),Z3983,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1769,Z2586⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3615,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R (R Z1295 u28 28) u58 58),Z4061,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u6 Z1923 6),Z2753⟩,⟨⟨(R u1 Z804 1),Z3776,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R u29 Z1491 29),Z4162,(R u29 Z1491 29),(R u29 Z1491 29)⟩,(R (R Z2138 u44 44) u58 58),Z2845⟩⟩,⟨⟨⟨Z164,(R u112 Z3302 112),Z164,Z164⟩,⟨Z986,Z3926,Z986,Z986⟩,(R u1 Z1650 1),(R u112 Z2413 112)⟩,⟨⟨(R u65 Z405 65),Z3472,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1152 71),Z4003,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1800,Z2630⟩,⟨⟨(R u6 Z648 6),Z3644,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1344 u28 28) u59 59),Z4095,(R (R Z1344 u28 28) u59 59),(R (R Z1344 u28 28) u59 59)⟩,(R u7 Z1962 7),Z2775⟩,⟨⟨Z860,Z3811,Z860,Z860⟩,(R Z1529 u93 93),Z2181,Z2887⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3323,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1031,Z3945,Z1031,Z1031⟩,Z1704,(R u112 Z2476 112)⟩,⟨⟨Z457,Z3512,Z457,Z457⟩,⟨Z1189,(R Z4022 u76 76),Z1189,Z1189⟩,Z1836,Z2682⟩,⟨⟨(R u7 Z691 7),Z3694,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1408,(R Z4114 u45 45),Z1408,Z1408⟩,(R u71 Z2000 71),Z2793⟩,⟨⟨Z892,Z3837,Z892,Z892⟩,(R u63 (R u29 Z1550 29) 63),(R (R Z2220 u105 105) u123 123),Z2907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3100 u122 122) u123 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z931,Z3881,Z931,Z931⟩,Z1615,Z2329⟩,⟨⟨(R u71 Z308 71),Z3380,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1086 70),Z3969,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1743,Z2547⟩,⟨⟨(R Z521 u76 76),Z3572,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R u57 (R u29 Z1234 29) 57),Z4046,(R u57 (R u29 Z1234 29) 57),(R u57 (R u29 Z1234 29) 57)⟩,Z1889,Z2703⟩,⟨⟨Z745,Z3750,Z745,Z745⟩,⟨(R (R u29 Z1452 29) u61 61),Z4147,(R (R u29 Z1452 29) u61 61),(R (R u29 Z1452 29) u61 61)⟩,Z2060,Z2819⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3184 u58 58) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z972 u28 28),Z3910,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1632,(R u112 Z2369 112)⟩,⟨⟨Z368,Z3433,Z368,Z368⟩,⟨(R u7 Z1122 7),Z3989,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1777,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z607,Z3620,Z607,Z607⟩,⟨Z1312,Z4067,Z1312,Z1312⟩,(R u70 Z1935 70),Z2758⟩,⟨⟨(R u1 Z811 1),Z3783,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1496,(R (R Z2143 u44 44) u58 58),(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u112 Z3306 112),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z994,Z3930,Z994,Z994⟩,Z1661,(R Z2434 u127 127)⟩,⟨⟨Z425,Z3488,Z425,Z425⟩,⟨Z1158,Z4007,Z1158,Z1158⟩,(R Z1821 u44 44),(R Z2643 u113 113)⟩,⟨⟨(R u70 Z661 70),Z3653,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1354,Z4099,Z1354,Z1354⟩,(R u7 Z1971 7),Z2780⟩,⟨⟨Z870,Z3823,Z870,Z870⟩,Z1534,(R (R Z2191 u44 44) u59 59),Z2891⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3327,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z1051 u69 69) u93 93),Z3949,(R (R Z1051 u69 69) u93 93),(R (R Z1051 u69 69) u93 93)⟩,Z1715,(R u112 Z2483 112)⟩,⟨⟨(R Z473 u76 76),Z3519,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨Z1200,(R Z4027 u76 76),Z1200,Z1200⟩,Z1841,Z2686⟩,⟨⟨(R u7 Z700 7),Z3708,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1416,Z4119,Z1416,Z1416⟩,Z2005,Z2800⟩,⟨⟨Z899,Z3854,Z899,Z899⟩,Z1566,Z2251,Z2911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3052,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z907,Z3862,Z907,Z907⟩,(R (R Z1586 u93 93) u127 127),(R u112 Z2260 112)⟩,⟨⟨(R u7 Z287 7),Z3337,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1060 6),Z3956,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1721,(R u57 Z2490 57)⟩,⟨⟨Z481,Z3534,Z481,Z481⟩,⟨Z1212,Z4033,Z1212,Z1212⟩,Z1849,Z2691⟩,⟨⟨(R u71 Z714 71),Z3716,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1427 u76 76),Z4126,(R Z1427 u76 76),(R Z1427 u76 76)⟩,(R Z2035 u48 48),Z2806⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u125 (R u121 Z3136 121) 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z942,Z3899,Z942,Z942⟩,Z1620,(R (R Z2353 u45 45) u48 48)⟩,⟨⟨(R u71 Z313 71),Z3388,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1097 70),Z3974,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1749,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z529,Z3579,Z529,Z529⟩,⟨Z1277,Z4053,Z1277,Z1277⟩,(R u6 Z1909 6),(R Z2721 u61 61)⟩,⟨⟨(R u112 Z775 112),Z3757,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨(R u29 Z1483 29),Z4153,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u57 Z2080 57),Z2829⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u63 Z3231 63),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z977 u28 28) u52 52),Z3917,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1637,Z2382⟩,⟨⟨(R u1 Z379 1),Z3441,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1130 7),Z3994,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1786,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z633,Z3632,Z633,Z633⟩,⟨(R (R Z1320 u89 89) u122 122),Z4073,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1946 70),Z2764⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3791,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1519,(R (R Z2164 u105 105) u122 122),Z2869⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3312 u127 127),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1002,Z3935,Z1002,Z1002⟩,Z1693,(R u112 Z2469 112)⟩,⟨⟨Z437,Z3500,Z437,Z437⟩,⟨Z1174,Z4012,Z1174,Z1174⟩,Z1826,Z2675⟩,⟨⟨(R u70 Z674 70),Z3661,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4106,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1978 7),Z2785⟩,⟨⟨Z876,Z3828,Z876,Z876⟩,(R u63 Z1541 63),Z2201,Z2898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z919,Z3868,Z919,Z919⟩,Z1595,(R Z2273 u76 76)⟩,⟨⟨(R u7 Z295 7),Z3352,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1069 6),Z3960,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1727,(R u57 Z2499 57)⟩,⟨⟨Z495,Z3550,Z495,Z495⟩,⟨(R u57 Z1220 57),Z4038,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R (R Z1874 u5 5) u45 45),Z2695⟩,⟨⟨(R u71 Z723 71),Z3722,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u29 Z1433 29),Z4130,(R u29 Z1433 29),(R u29 Z1433 29)⟩,(R u112 Z2042 112),(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3158,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z949,(R Z3903 u76 76),Z949,Z949⟩,Z1624,(R u112 Z2359 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3415,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1103 70),(R Z3980 u76 76),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1760,Z2579⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3596,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R (R Z1292 u28 28) u58 58),Z4058,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u6 Z1918 6),(R u125 Z2728 125)⟩,⟨⟨(R u1 Z798 1),Z3773,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R u29 Z1487 29),Z4158,(R u29 Z1487 29),(R u29 Z1487 29)⟩,Z2124,Z2838⟩⟩,⟨⟨⟨Z161,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z161,Z161⟩,⟨Z982,(R Z3921 u45 45),Z982,Z982⟩,(R u1 Z1644 1),(R u112 Z2409 112)⟩,⟨⟨Z391,Z3469,Z391,Z391⟩,⟨(R u71 Z1146 71),(R Z3998 u45 45),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1796,(R Z2620 u59 59)⟩,⟨⟨(R u6 Z642 6),Z3639,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1334,Z4091,Z1334,Z1334⟩,(R u70 Z1951 70),Z2768⟩,⟨⟨Z854,Z3805,Z854,Z854⟩,Z1525,(R (R Z2168 u105 105) u122 122),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3320,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u29 Z1019 29),Z3942,(R u29 Z1019 29),(R u29 Z1019 29)⟩,Z1698,(R u112 Z2473 112)⟩,⟨⟨Z446,Z3508,Z446,Z446⟩,⟨Z1184,(R Z4019 u76 76),Z1184,Z1184⟩,Z1831,Z2679⟩,⟨⟨Z682,Z3675,Z682,Z682⟩,⟨Z1403,Z4110,Z1403,Z1403⟩,(R u71 Z1994 71),Z2790⟩,⟨⟨Z884,Z3832,Z884,Z884⟩,(R u29 Z1546 29),(R (R Z2217 u105 105) u123 123),Z2903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3097,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z3876,Z926,Z926⟩,(R (R Z1612 u28 28) u64 64),(R u125 Z2318 125)⟩,⟨⟨(R u71 Z301 71),Z3375,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1076 6),Z3966,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1736,(R u57 Z2506 57)⟩,⟨⟨Z513,Z3568,Z513,Z513⟩,⟨(R u57 (R u29 Z1229 29) 57),Z4043,(R u57 (R u29 Z1229 29) 57),(R u57 (R u29 Z1229 29) 57)⟩,Z1881,Z2699⟩,⟨⟨(R u71 Z732 71),Z3746,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u29 Z1445 29),(R Z4136 u45 45),(R u29 Z1445 29),(R u29 Z1445 29)⟩,Z2049,(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z954,Z3907,Z954,Z954⟩,Z1628,(R u112 Z2366 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3425,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1116 7),Z3984,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1772,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z580,Z3616,Z580,Z580⟩,⟨Z1306,Z4064,Z1306,Z1306⟩,(R u6 Z1924 6),Z2754⟩,⟨⟨(R u1 Z806 1),Z3778,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1492,Z4163,Z1492,Z1492⟩,(R (R Z2140 u44 44) u58 58),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3303,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z988,Z3927,Z988,Z988⟩,(R u1 Z1653 1),(R u112 Z2415 112)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3475,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1153 71),Z4004,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1803,Z2639⟩,⟨⟨(R u6 Z650 6),Z3645,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1345 u28 28) u59 59),Z4096,(R (R Z1345 u28 28) u59 59),(R (R Z1345 u28 28) u59 59)⟩,(R u7 Z1965 7),Z2776⟩,⟨⟨Z863,Z3813,Z863,Z863⟩,(R Z1530 u93 93),Z2183,Z2888⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3324,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1034,Z3946,Z1034,Z1034⟩,Z1705,(R u112 Z2478 112)⟩,⟨⟨Z466,Z3514,Z466,Z466⟩,⟨Z1194,(R (R Z4023 u45 45) u76 76),Z1194,Z1194⟩,Z1837,Z2683⟩,⟨⟨(R u7 Z694 7),Z3696,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1410,Z4116,Z1410,Z1410⟩,(R u71 Z2002 71),Z2794⟩,⟨⟨Z894,Z3839,Z894,Z894⟩,(R u63 Z1552 63),(R Z2221 u123 123),Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3101 u122 122) u123 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,Z3895,Z933,Z933⟩,Z1616,Z2346⟩,⟨⟨(R u71 Z309 71),Z3382,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1089 70),Z3970,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1744,Z2548⟩,⟨⟨(R Z522 u76 76),Z3574,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨(R u57 (R u29 Z1235 29) 57),Z4048,(R u57 (R u29 Z1235 29) 57),(R u57 (R u29 Z1235 29) 57)⟩,(R Z1900 u69 69),Z2704⟩,⟨⟨Z751,Z3752,Z751,Z751⟩,⟨(R (R u29 Z1453 29) u61 61),Z4148,(R (R u29 Z1453 29) u61 61),(R (R u29 Z1453 29) u61 61)⟩,(R u57 Z2067 57),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u125 Z3186 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z973 u28 28) u52 52),Z3913,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1633,(R u112 Z2371 112)⟩,⟨⟨(R u1 Z370 1),Z3434,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1124 7),Z3990,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1778,(R Z2593 u122 122)⟩,⟨⟨Z610,Z3621,Z610,Z610⟩,⟨(R Z1316 u89 89),(R Z4068 u45 45),(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u70 Z1938 70),Z2759⟩,⟨⟨Z814,Z3784,Z814,Z814⟩,Z1497,Z2154,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u112 Z3307 112),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z998,Z3931,Z998,Z998⟩,(R u65 Z1670 65),(R u112 Z2464 112)⟩,⟨⟨Z428,Z3489,Z428,Z428⟩,⟨Z1163,Z4008,Z1163,Z1163⟩,(R Z1822 u52 52),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z664 70),Z3654,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1356,Z4100,Z1356,Z1356⟩,(R u7 Z1973 7),Z2781⟩,⟨⟨Z871,Z3824,Z871,Z871⟩,(R u29 Z1535 29),(R (R Z2193 u44 44) u59 59),Z2894⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3328,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z1054 u69 69) u93 93),Z3950,(R (R Z1054 u69 69) u93 93),(R (R Z1054 u69 69) u93 93)⟩,Z1716,(R u112 Z2484 112)⟩,⟨⟨Z474,Z3521,Z474,Z474⟩,⟨Z1202,(R Z4028 u76 76),Z1202,Z1202⟩,Z1842,Z2687⟩,⟨⟨(R u7 Z701 7),Z3710,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1419,Z4120,Z1419,Z1419⟩,Z2011,Z2801⟩,⟨⟨Z900,Z3858,Z900,Z900⟩,(R (R Z1582 u93 93) u127 127),Z2252,(R u57 Z2926 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z911,Z3863,Z911,Z911⟩,Z1587,(R u112 Z2261 112)⟩,⟨⟨(R u7 Z292 7),Z3339,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1063 6),Z3957,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1722,(R u57 Z2493 57)⟩,⟨⟨Z484,Z3545,Z484,Z484⟩,⟨Z1213,Z4035,Z1213,Z1213⟩,Z1850,Z2692⟩,⟨⟨(R u71 Z717 71),Z3718,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u29 Z1429 29),Z4127,(R u29 Z1429 29),(R u29 Z1429 29)⟩,(R Z2036 u48 48),Z2807⟩⟩,⟨⟨⟨Z35,(R u125 (R u121 Z3137 121) 125),Z35,Z35⟩,⟨Z945,Z3900,Z945,Z945⟩,Z1621,(R u112 Z2356 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3390,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1099 70),Z3975,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1751,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z532,Z3589,Z532,Z532⟩,⟨Z1286,(R Z4054 u45 45),Z1286,Z1286⟩,(R u6 Z1912 6),(R Z2722 u61 61)⟩,⟨⟨(R u112 Z781 112),Z3763,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨(R u29 Z1484 29),Z4154,(R u29 Z1484 29),(R u29 Z1484 29)⟩,(R Z2086 u45 45),Z2833⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z978,Z3918,Z978,Z978⟩,Z1638,(R u63 Z2399 63)⟩,⟨⟨(R u1 Z382 1),Z3443,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1139 71),Z3995,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1789,(R Z2617 u52 52)⟩,⟨⟨(R u6 Z635 6),Z3633,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1321 u122 122),Z4074,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1947 70),Z2765⟩,⟨⟨Z845,Z3792,Z845,Z845⟩,Z1520,(R Z2165 u105 105),Z2875⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3317,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1003,Z3936,Z1003,Z1003⟩,Z1694,(R u112 Z2470 112)⟩,⟨⟨Z440,Z3501,Z440,Z440⟩,⟨Z1176,(R Z4015 u76 76),Z1176,Z1176⟩,Z1827,Z2676⟩,⟨⟨(R u70 Z676 70),Z3663,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1373 u123 123),Z4107,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1988 71),Z2786⟩,⟨⟨Z878,Z3829,Z878,Z878⟩,(R u63 Z1543 63),Z2203,Z2899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z921,Z3873,Z921,Z921⟩,Z1601,(R u125 Z2305 125)⟩,⟨⟨(R u7 Z296 7),Z3353,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1071 6),(R Z3961 u45 45),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1730,(R u57 Z2502 57)⟩,⟨⟨Z496,Z3563,Z496,Z496⟩,⟨(R u57 (R u29 Z1223 29) 57),(R Z4039 u45 45),(R u57 (R u29 Z1223 29) 57),(R u57 (R u29 Z1223 29) 57)⟩,(R (R Z1876 u5 5) u45 45),Z2696⟩,⟨⟨(R u71 Z726 71),Z3724,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u29 Z1434 29),(R Z4133 u45 45),(R u29 Z1434 29),(R u29 Z1434 29)⟩,Z2043,Z2812⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3178,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z950,(R Z3904 u76 76),Z950,Z950⟩,Z1625,Z2360⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3417,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1105,Z3981,Z1105,Z1105⟩,Z1763,Z2580⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3613,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R (R Z1293 u28 28) u58 58),Z4059,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u6 Z1920 6),Z2730⟩,⟨⟨(R u1 Z800 1),Z3774,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R u29 Z1488 29),Z4159,(R u29 Z1488 29),(R u29 Z1488 29)⟩,Z2126,Z2839⟩⟩,⟨⟨⟨Z162,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),Z162,Z162⟩,⟨Z984,(R Z3922 u45 45),Z984,Z984⟩,(R u1 Z1647 1),(R u112 Z2410 112)⟩,⟨⟨(R u65 Z396 65),Z3470,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1148 71),Z4001,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1798,Z2626⟩,⟨⟨(R u6 Z644 6),Z3641,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1336,Z4092,Z1336,Z1336⟩,Z1952,Z2770⟩,⟨⟨Z856,Z3806,Z856,Z856⟩,Z1526,(R Z2169 u122 122),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3321,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u29 Z1022 29),(R Z3943 u76 76),(R u29 Z1022 29),(R u29 Z1022 29)⟩,Z1699,(R u112 Z2474 112)⟩,⟨⟨Z453,Z3509,Z453,Z453⟩,⟨Z1186,(R Z4020 u76 76),Z1186,Z1186⟩,Z1832,Z2680⟩,⟨⟨Z686,Z3689,Z686,Z686⟩,⟨Z1405,Z4111,Z1405,Z1405⟩,(R u71 Z1997 71),Z2791⟩,⟨⟨Z886,Z3833,Z886,Z886⟩,(R u63 (R u29 Z1547 29) 63),(R Z2218 u105 105),Z2904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3098,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,Z3877,Z928,Z928⟩,(R (R Z1613 u28 28) u64 64),(R u125 Z2322 125)⟩,⟨⟨(R u71 Z302 71),Z3376,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1077 6),Z3967,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1741,Z2511⟩,⟨⟨Z516,Z3569,Z516,Z516⟩,⟨(R u57 Z1231 57),Z4044,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1883,Z2700⟩,⟨⟨Z735,Z3747,Z735,Z735⟩,⟨(R (R u29 Z1450 29) u61 61),(R Z4137 u45 45),(R (R u29 Z1450 29) u61 61),(R (R u29 Z1450 29) u61 61)⟩,(R u112 Z2051 112),(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3182 u61 61) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z957,Z3908,Z957,Z957⟩,Z1629,(R u112 Z2367 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3427,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1118 7),Z3985,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1774,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u29 Z586 29),Z3617,(R u29 Z586 29),(R u29 Z586 29)⟩,⟨Z1307,Z4065,Z1307,Z1307⟩,(R u6 Z1925 6),Z2755⟩,⟨⟨(R u1 Z808 1),Z3780,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1493,Z4165,Z1493,Z1493⟩,(R (R Z2141 u44 44) u58 58),(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R u112 Z3304 112),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z990,Z3928,Z990,Z990⟩,(R u1 Z1655 1),Z2419⟩,⟨⟨Z421,Z3479,Z421,Z421⟩,⟨(R u71 Z1155 71),Z4005,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1806,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u6 Z651 6),Z3651,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1346 u28 28) u59 59),Z4097,(R (R Z1346 u28 28) u59 59),(R (R Z1346 u28 28) u59 59)⟩,(R u7 Z1967 7),Z2777⟩,⟨⟨Z866,Z3816,Z866,Z866⟩,(R Z1531 u93 93),Z2185,Z2889⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3325,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1037,Z3947,Z1037,Z1037⟩,Z1707,(R u112 Z2479 112)⟩,⟨⟨(R Z468 u76 76),Z3515,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1196,(R Z4025 u76 76),Z1196,Z1196⟩,Z1839,Z2684⟩,⟨⟨(R u7 Z695 7),Z3706,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1412,Z4117,Z1412,Z1412⟩,(R u71 Z2003 71),Z2796⟩,⟨⟨Z896,Z3840,Z896,Z896⟩,(R u63 Z1553 63),(R (R Z2222 u105 105) u123 123),Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3102 u122 122) u123 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z3896,Z935,Z935⟩,Z1617,Z2348⟩,⟨⟨(R u71 Z310 71),Z3384,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1091 70),Z3971,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1745,Z2551⟩,⟨⟨(R Z524 u76 76),Z3575,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨Z1269,Z4050,Z1269,Z1269⟩,(R Z1901 u69 69),Z2707⟩,⟨⟨(R Z761 u48 48),Z3753,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨(R (R u29 Z1454 29) u61 61),Z4149,(R (R u29 Z1454 29) u61 61),(R (R u29 Z1454 29) u61 61)⟩,(R u57 Z2072 57),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u125 Z3192 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z974 u52 52),Z3914,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1634,Z2372⟩,⟨⟨(R u1 Z373 1),Z3436,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1126 7),Z3991,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1780,Z2594⟩,⟨⟨Z613,Z3625,Z613,Z613⟩,⟨(R (R Z1317 u89 89) u122 122),Z4070,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1940 70),Z2760⟩,⟨⟨(R u65 Z821 65),Z3786,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1499,Z2156,Z2859⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3308,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z999,Z3932,Z999,Z999⟩,(R u65 Z1673 65),(R u112 Z2466 112)⟩,⟨⟨Z431,Z3491,Z431,Z431⟩,⟨Z1168,Z4009,Z1168,Z1168⟩,(R (R Z1823 u44 44) u52 52),(R Z2645 u123 123)⟩,⟨⟨(R u70 Z667 70),Z3656,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1365,Z4102,Z1365,Z1365⟩,(R u7 Z1974 7),Z2782⟩,⟨⟨Z872,Z3825,Z872,Z872⟩,(R u63 (R u29 Z1538 29) 63),(R (R Z2194 u44 44) u59 59),Z2895⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3331,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z1055 u69 69) u93 93),Z3953,(R (R Z1055 u69 69) u93 93),(R (R Z1055 u69 69) u93 93)⟩,Z1717,(R u112 Z2485 112)⟩,⟨⟨Z477,Z3522,Z477,Z477⟩,⟨Z1204,(R Z4029 u76 76),Z1204,Z1204⟩,Z1846,Z2688⟩,⟨⟨(R u7 Z703 7),Z3712,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1422 u76 76),Z4121,(R Z1422 u76 76),(R Z1422 u76 76)⟩,Z2017,Z2803⟩,⟨⟨Z902,Z3859,Z902,Z902⟩,(R (R Z1583 u93 93) u127 127),(R u112 Z2254 112),(R u57 Z2927 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472534 ok2472534)
