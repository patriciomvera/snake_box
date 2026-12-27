import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2446607 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 119858042454056) (lf 286739) (lf 286739)) (lf 3288719403) (lf 6107586579) (lf 140203773452495)) (node (node (lf 10671546515) (lf 126458870415456) (lf 10671546515) (lf 10671546515)) (lf 105015777091751) (lf 121510733455517) (lf 14020102025499227553884)) (node (lf 12819095703) (lf 68723570810925) (lf 15772475619) (lf 3260687)) (node (lf 127005875314855) (lf 127007486173379) (lf 1925227) (lf 3490145))) (node (node (node (lf 385055) (lf 136351522422836) (lf 385055) (lf 385055)) (lf 12819226791) (lf 135254830006422) (lf 15638077617)) (node (node (lf 1269787) (lf 139653681234026) (lf 1269787) (lf 1269787)) (lf 66524279136281) (lf 69825498701855) (lf 14093889002893577273406)) (node (lf 11476967587) (lf 34638576148527) (lf 125909316706469) (lf 3178789)) (node (lf 128104447402149) (lf 120410416439491) (lf 1062978719843958954) (lf 3309933))) (node (node (node (lf 10403111059) (lf 123157785346106) (lf 10403111059) (lf 10403111059)) (lf 12282405043) (lf 104576584825608357357961242) (lf 16712130791)) (node (lf 1946378261) (lf 1116994424628740264) (lf 140202699612367) (lf 70926889590881)) (node (lf 55528894308389) (lf 1144019321196298414) (lf 128108608643239) (lf 3375413)) (node (lf 102815948431523) (lf 14027432133) (lf 130307900350669) (lf 3187075))) (node (node (node (lf 117110136283283) (lf 119860995244116) (lf 117110136283283) (lf 117110136283283)) (lf 11363464594523139899412) (lf 68725987057755) (lf 140754200477880)) (node (lf 1302559) (lf 103916399583387) (lf 1153045214430625952) (lf 3293443)) (node (lf 1026915284316102818) (lf 1613893) (lf 7047274537) (lf 3350935)) (node (lf 4094042157) (lf 14966989007) (lf 69826438291535) (lf 100065759117336)))) (node (node (node (node (lf 1335443) (lf 128654135607336) (lf 1335443) (lf 1335443)) (lf 4228243499) (lf 12544200348022960848916) (lf 17248936173)) (node (node (lf 1253401) (lf 139653010145376) (lf 1253401) (lf 1253401)) (lf 7010591510958326464662) (lf 139103322218709) (lf 141304224522429)) (node (lf 1297054836638056472) (lf 103916399665309) (lf 15772442787) (lf 3195157)) (node (lf 127005875364007) (lf 581701) (lf 59930565173291) (lf 3391845))) (node (node (node (lf 1695919) (lf 1490998) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 991317) (lf 1153052362329948336)) (node (lf 10404368998033204142098) (lf 66524279021593) (lf 15101321435) (lf 141304358756543)) (node (lf 12013854883) (lf 69823216705567) (lf 130307497435301) (lf 3309863)) (node (lf 6789194545579406164104) (lf 981897982156300482) (lf 59930565189709) (lf 3482023))) (node (node (node (lf 1220629) (lf 136351925076026) (lf 1220629) (lf 1220629)) (lf 12550856883) (lf 122610379350219) (lf 2089207)) (node (lf 6241624093) (lf 1531963) (lf 9371954918371161129118) (lf 141304358969569)) (node (lf 10773348927599370608674) (lf 9371806279240076607646) (lf 9076870068535266394310) (lf 3522869)) (node (lf 129204361715875) (lf 15906480325) (lf 15906676941) (lf 3416479))) (node (node (node (lf 117110136348821) (lf 128657088397396) (lf 117110136348821) (lf 117110136348821)) (lf 101716973625493) (lf 68725987057749) (lf 8389615723)) (node (lf 6375596059) (lf 102816351084699) (lf 6778806339) (lf 3482023)) (node (lf 1368103) (lf 125907840311491) (lf 8121032745) (lf 3293515)) (node (lf 11879686315) (lf 16040714443) (lf 17114718443) (lf 123155503644696)))) (node (node (node (node (lf 2751668233) (lf 100067638165556) (lf 2751668233) (lf 2751668233)) (lf 7449600047) (lf 14295793812) (lf 17248936145)) (node (node (lf 101715094462613) (lf 138553766936676) (lf 101715094462613) (lf 101715094462613)) (lf 9076653869361651826838) (lf 139103053717709) (lf 140754468700348)) (node (lf 123156108132508) (lf 139100905971885) (lf 13134568226422340206660) (lf 3490073)) (node (lf 1035927981531660455) (lf 58829979639883) (lf 109412288176132714901618730) (lf 3539301))) (node (node (node (lf 1812111379) (lf 126456051843126) (lf 1812111379) (lf 1812111379)) (lf 11879702697) (lf 794649) (lf 811059)) (node (lf 120409073885339) (lf 101717107875993) (lf 15101321423) (lf 1153061708850118846)) (node (lf 8338730055520019054755) (lf 105015911309487) (lf 1062975421309026468) (lf 3522857)) (node (lf 1400875) (lf 6241755211) (lf 68726792429645) (lf 3473779))) (node (node (node (lf 46732801155093) (lf 1785946) (lf 46732801155093) (lf 46732801155093)) (lf 12550824083) (lf 122060556427466) (lf 2023607)) (node (lf 14832345243) (lf 94905178124558541550665770) (lf 123710025212113) (lf 17249018081)) (node (lf 99517413499043) (lf 6644392003) (lf 9076870068535266164902) (lf 3473719)) (node (lf 1053937981860438178) (lf 5302214727) (lf 139104127590573) (lf 3383707))) (node (node (node (lf 1237015) (lf 123159932829786) (lf 1237015) (lf 1237015)) (lf 828761849185206420) (lf 68725718556701) (lf 8523833435)) (node (lf 86441664369572614550798358) (lf 846779546229620890) (lf 6913024035) (lf 3195149)) (node (lf 56628540153895) (lf 125358017388738) (lf 16712016103) (lf 3391835)) (node (lf 11879686309) (lf 8781650092566125297862) (lf 16040911055) (lf 136349643374616)))) (node (node (node (node (lf 1417373) (lf 123157382692916) (lf 1417373) (lf 1417373)) (lf 16040468655) (lf 16510599366) (lf 15906709713)) (node (node (lf 828750302635278484) (lf 138553901154406) (lf 828750302635278484) (lf 828750302635278484)) (lf 31339772813337) (lf 9298167940976408625308) (lf 70927023726655)) (node (lf 2886000675) (lf 1135011022429913244) (lf 130307766132963) (lf 3277083)) (node (lf 89464347826474012186542088) (lf 120410416455883) (lf 129207851638955) (lf 3457383))) (node (node (node (lf 5570256915) (lf 139650191573046) (lf 5570256915) (lf 5570256915)) (lf 3959857203) (lf 52233044189211) (lf 2023603)) (node (lf 120409073868947) (lf 136901614280873) (lf 140202833862815) (lf 2105473)) (node (lf 55528088969251) (lf 140200551866527) (lf 13208364209916567371814) (lf 3522861)) (node (lf 10994736874783114616866) (lf 14027432139) (lf 16980484331) (lf 3424633))) (node (node (node (lf 99516071190675) (lf 1917034) (lf 99516071190675) (lf 99516071190675)) (lf 29140480991253) (lf 120960977551514) (lf 136905775456441)) (node (lf 12684861589) (lf 105016045559987) (lf 1013431976714698912) (lf 3195139)) (node (lf 125905692598437) (lf 13624729795) (lf 7047274597) (lf 3440955)) (node (lf 3020251173) (lf 7449731143) (lf 61030076833871) (lf 3506559))) (node (node (node (lf 10268893331) (lf 136354072559706) (lf 10268893331) (lf 10268893331)) (lf 11437260579666835947558) (lf 139103322218715) (lf 8255135803)) (node (lf 14966595743) (lf 33539064504349) (lf 15504023779) (lf 3326221)) (node (lf 100616656707747) (lf 1630279) (lf 15638241449) (lf 3342685)) (node (lf 15906218149) (lf 123159329751244) (lf 140203773485287) (lf 100066832859176))))) (node (node (node (node (node (lf 548883) (lf 123156577386536) (lf 548883) (lf 548883)) (lf 4228259887) (lf 1744981) (lf 140203773452463)) (node (node (lf 12282159251) (lf 128657893703776) (lf 12282159251) (lf 12282159251)) (lf 135802505339063) (lf 139103053766861) (lf 14020102025499227553852)) (node (lf 14966579351) (lf 68723570810909) (lf 15504007363) (lf 3293455)) (node (lf 100617059360931) (lf 15503777987) (lf 61030211084387) (lf 3514795))) (node (node (node (lf 148439304618014) (lf 138550545711156) (lf 148439304618014) (lf 148439304618014)) (lf 16040452263) (lf 794709) (lf 1153052362330144976)) (node (node (lf 50031738724379) (lf 138555109113976) (lf 50031738724379) (lf 50031738724379)) (lf 31339638497305) (lf 69825364451407) (lf 14093884496544365527102)) (node (lf 12013838499) (lf 34638576148511) (lf 130307766132933) (lf 3227941)) (node (lf 101716705222823) (lf 129206509461699) (lf 1071985919098699946) (lf 3342701))) (node (node (node (lf 12013723795) (lf 125356808634426) (lf 12013723795) (lf 12013723795)) (lf 12550840499) (lf 104576584825608357357895706) (lf 2040055)) (node (lf 6241361947) (lf 1116994424628740248) (lf 140202699612319) (lf 141304359002361)) (node (lf 55528894341157) (lf 1144019321196298398) (lf 131407277777095) (lf 3391797)) (node (lf 129204227498147) (lf 14832771277) (lf 139104127639757) (lf 3219847))) (node (node (node (lf 99516339658901) (lf 123159530176596) (lf 99516339658901) (lf 99516339658901)) (lf 11363464596172608667668) (lf 68725718605909) (lf 136905708339384)) (node (lf 4228128799) (lf 105015911276715) (lf 1859683) (lf 3326211)) (node (lf 1026919682362613922) (lf 6778626117) (lf 8121032805) (lf 3547567)) (node (lf 4094009381) (lf 16040730831) (lf 69826438291503) (lf 102264782405656)))) (node (node (node (node (lf 1597587) (lf 136350717116456) (lf 1597587) (lf 1597587)) (lf 7449468971) (lf 121510330671253) (lf 17248936169)) (node (node (lf 3825410069) (lf 126459138850916) (lf 3825410069) (lf 3825410069)) (lf 9076653869361651925158) (lf 123709890928797) (lf 139104127525053)) (node (lf 123705863954589) (lf 139100906021045) (lf 8634112179769926238370) (lf 3227925)) (node (lf 819750800968704162) (lf 4765294601) (lf 61030076801067) (lf 3424613))) (node (node (node (lf 13825851550) (lf 116560447045686) (lf 13825851550) (lf 13825851550)) (lf 26941189365801) (lf 696345) (lf 1153052362061512880)) (node (lf 120407194837147) (lf 101717107974313) (lf 123710025195727) (lf 140204310388927)) (node (lf 15235080355) (lf 69823216672815) (lf 1062977070778040516) (lf 3375401)) (node (lf 8560081976655523119240) (lf 1053955576194228418) (lf 59930565189677) (lf 3359091))) (node (node (node (lf 29138736029715) (lf 138550948364346) (lf 29138736029715) (lf 29138736029715)) (lf 12282388643) (lf 122610379350171) (lf 17114783927)) (node (lf 10805813403) (lf 34638710399019) (lf 1843297) (lf 17249067233)) (node (lf 95119098552483) (lf 1597507) (lf 9076870068535266394278) (lf 3359031)) (node (lf 129205167055019) (lf 15906611405) (lf 15906676909) (lf 3441021))) (node (node (node (lf 810733705035423890) (lf 136353669906516) (lf 810733705035423890) (lf 810733705035423890)) (lf 103915996881045) (lf 68725987057741) (lf 8389615707)) (node (lf 4228112407) (lf 855787295844221098) (lf 6778806307) (lf 3547567)) (node (lf 30239321546787) (lf 125908377182403) (lf 15638257893) (lf 3342667)) (node (lf 11611234469) (lf 14966972615) (lf 16040943823) (lf 125354526933016)))) (node (node (node (node (lf 1245321) (lf 102266661453876) (lf 1245321) (lf 1245321)) (lf 11879702699) (lf 120960574849172) (lf 17248936113)) (node (node (lf 101715631349911) (lf 139653278580836) (lf 101715631349911) (lf 101715631349911)) (lf 9076653868811560468630) (lf 139103053717661) (lf 139104060407996)) (node (lf 123156108132504) (lf 139100905971869) (lf 13134568226422340206628) (lf 3162395)) (node (lf 1035927981531652258) (lf 58829979607107) (lf 131407546245291) (lf 3359079))) (node (node (node (lf 5570207763) (lf 128655075131446) (lf 5570207763) (lf 5570207763)) (lf 11879686313) (lf 8120967193) (lf 679987)) (node (lf 102815008776339) (lf 136901614297257) (lf 17114603743) (lf 1153061708849987774)) (node (lf 1351717) (lf 105015911309471) (lf 1062977070777794724) (lf 3162411)) (node (lf 58827831877675) (lf 7315497035) (lf 68726792429613) (lf 3252619))) (node (node (node (lf 46732801187861) (lf 1835104) (lf 46732801187861) (lf 46732801187861)) (lf 6863008549520194945170) (lf 999920078253801626) (lf 2039929)) (node (lf 10805813397) (lf 94905178124558541550665754) (lf 141302345490653) (lf 1157564759124410592)) (node (lf 125905692565667) (lf 13356277955) (lf 9076870067985174806694) (lf 3522871)) (node (lf 1053944578930204834) (lf 6375989323) (lf 9298226494919463764140) (lf 3408255))) (node (node (node (lf 30238650343447) (lf 125358956118106) (lf 30238650343447) (lf 30238650343447)) (lf 846776247694688404) (lf 105180088500219139439820828) (lf 8523833403)) (node (lf 10805829787) (lf 855786745484361882) (lf 7181459523) (lf 3244301)) (node (lf 10846928735012546469922) (lf 125358554259650) (lf 15638257833) (lf 3440987)) (node (lf 12685025453) (lf 14027448525) (lf 16040911023) (lf 138548666662936)))) (node (node (node (node (lf 1679517) (lf 125356405981236) (lf 1679517) (lf 1679517)) (lf 11745452199) (lf 14899789974) (lf 17248919761)) (node (node (lf 828746454143238280) (lf 139653412798566) (lf 828746454143238280) (lf 828746454143238280)) (lf 66524279136309) (lf 1826911) (lf 69826438225983)) (node (lf 6644129827) (lf 1135011022429847708) (lf 128108474425541) (lf 3440927)) (node (lf 89464347826477860678582280) (lf 120410282221763) (lf 1071986469458690250) (lf 3539303))) (node (node (node (lf 10134659219) (lf 1523770) (lf 10134659219) (lf 10134659219)) (lf 3557187619) (lf 51133398278171) (lf 1859763)) (node (lf 837756402579759250) (lf 136901614280857) (lf 14967070927) (lf 70927023841401)) (node (lf 55528894275619) (lf 140200551833775) (lf 13208337187768711561254) (lf 3178801)) (node (lf 10994736881380318609451) (lf 13758980293) (lf 15906726093) (lf 3449251))) (node (node (node (lf 117108257235091) (lf 2031736) (lf 117108257235091) (lf 117108257235091)) (lf 11363464596172608782372) (lf 122060489179290) (lf 141303956185273)) (node (lf 14832345237) (lf 105016045559979) (lf 1153045214564941984) (lf 3219847)) (node (lf 125906229469349) (lf 15235342531) (lf 57731273498665) (lf 3178813)) (node (lf 4094009387) (lf 7449862223) (lf 61030076833839) (lf 3539327))) (node (node (node (lf 100615985504407) (lf 138553095848026) (lf 100615985504407) (lf 100615985504407)) (lf 11437260579666835947542) (lf 123709890977949) (lf 2072701)) (node (lf 10671579287) (lf 68723570860085) (lf 15772459235) (lf 3162383)) (node (lf 127004935774371) (lf 6912794691) (lf 136904835899561) (lf 3277151)) (node (lf 15906349229) (lf 6107603027) (lf 131407411994799) (lf 102265856147496))))) (node (node (node (node (node (lf 548899) (lf 125355600674856) (lf 548899) (lf 548899)) (lf 7449485359) (lf 51132995624981) (lf 9372022478413690945710)) (node (node (lf 12282224791) (lf 136354475212896) (lf 12282224791) (lf 12282224791)) (lf 105015642841239) (lf 139103053766813) (lf 14020102025499227422780)) (node (lf 14966841503) (lf 11658900734477227884572) (lf 15504007331) (lf 3326223)) (node (lf 127005338427555) (lf 15503843527) (lf 61030211084331) (lf 3260771))) (node (node (node (lf 1433759) (lf 139650057355316) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 8120967253) (lf 1153052362330144944)) (node (node (lf 50031738740763) (lf 139654620758136) (lf 50031738740763) (lf 50031738740763)) (lf 66524279119913) (lf 69825364451359) (lf 141304358953183)) (node (lf 15235063971) (lf 69823216705591) (lf 130307766132901) (lf 3309861)) (node (lf 128105521160359) (lf 129207314800843) (lf 1941613) (lf 3285391))) (node (node (node (lf 12013756563) (lf 126456320278586) (lf 12013756563) (lf 12013756563)) (lf 12148170915) (lf 104576584816600607743361050) (lf 16712130743)) (node (lf 4093878293) (lf 1116994424628641944) (lf 17114587343) (lf 17249067261)) (node (lf 10773132750418941878306) (lf 1144019321196232862) (lf 135805324288167) (lf 3424565)) (node (lf 129205167038635) (lf 15906513101) (lf 139104127639725) (lf 3375485))) (node (node (node (lf 117108525703317) (lf 125358553464916) (lf 117108525703317) (lf 117108525703317)) (lf 99517816152213) (lf 68725718605901) (lf 140754200363192)) (node (lf 2080595991) (lf 105015911276699) (lf 6913040483) (lf 3350935)) (node (lf 1026919682631049378) (lf 6778691653) (lf 66527500738601) (lf 3162443)) (node (lf 7315234853) (lf 13893198023) (lf 13503516619794991923246) (lf 1245208)))) (node (node (node (node (lf 1597603) (lf 138549740404776) (lf 1597603) (lf 1597603)) (lf 4228243495) (lf 14765695172) (lf 16040927441)) (node (node (lf 84626873552489231146975240) (lf 128658162139236) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 9076653869361651925142) (lf 139103322218701) (lf 140754468831452)) (node (lf 123705863954585) (lf 139100906021037) (lf 1876069) (lf 3277077)) (node (lf 1035923583082487970) (lf 1663051) (lf 109412288176133265261609034) (lf 3457381))) (node (node (node (lf 1204243) (lf 123157516910646) (lf 1204243) (lf 1204243)) (lf 167129056133164) (lf 8120868889) (lf 1153051262549885104)) (node (lf 102814874558611) (lf 101717107974297) (lf 140202833862875) (lf 140203773386943)) (node (lf 12013887651) (lf 69823216672799) (lf 1062977070778040484) (lf 3408169)) (node (lf 8560118005452542083208) (lf 5436448843) (lf 68726792478797) (lf 3391859))) (node (node (node (lf 46732801122323) (lf 139650460008506) (lf 46732801122323) (lf 46732801122323)) (lf 12282388627) (lf 121510733373595) (lf 2023655)) (node (lf 10537361557) (lf 34638710399003) (lf 6510338141) (lf 17249050873)) (node (lf 99517145063587) (lf 5033730115) (lf 8781695141208057757862) (lf 3408183)) (node (lf 129205167022243) (lf 8707854109071898132676) (lf 16980484301) (lf 3473789))) (node (node (node (lf 954848893111279762) (lf 138552693194836) (lf 954848893111279762) (lf 954848893111279762)) (lf 846777897163571364) (lf 68725987057693) (lf 8389615675)) (node (lf 6375596055) (lf 855787295844221082) (lf 7181492323) (lf 3383707)) (node (lf 56627600613411) (lf 125908377247941) (lf 136904835916005) (lf 3424597)) (node (lf 12684992683) (lf 16040714439) (lf 16040943791) (lf 126454038577176)))) (node (node (node (node (lf 1376393) (lf 1474612) (lf 1376393) (lf 1376393)) (lf 11879702695) (lf 14966907031) (lf 16040730801)) (node (node (lf 6789122479188201341064) (lf 128658296356966) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1515577) (lf 8265136760400524181660) (lf 1153060608667254972)) (node (lf 2885984291) (lf 851282596235411612) (lf 13134550210374361710628) (lf 3195163)) (node (lf 1384489) (lf 12175256455500821782594) (lf 131407411962027) (lf 3408231))) (node (node (node (lf 1812127763) (lf 136351656640566) (lf 1812127763) (lf 1812127763)) (lf 97318457409704) (lf 991257) (lf 1666398938913718322)) (node (lf 120407194820755) (lf 136901614297241) (lf 15101321375) (lf 1153061708313116862)) (node (lf 24741763391523) (lf 140200551866551) (lf 1892455) (lf 3195179)) (node (lf 58827831861283) (lf 6241755205) (lf 13429720636300764741676) (lf 3375481))) (node (node (node (lf 10182981046451145187346) (lf 1867876) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1482805) (lf 122060556427418) (lf 1693423836756508728)) (node (lf 12684894365) (lf 94905178115550791936065562) (lf 141302345474209) (lf 3162371)) (node (lf 125906229436579) (lf 13624713411) (lf 1908841) (lf 3359035)) (node (lf 1417261) (lf 7449731147) (lf 1957999) (lf 3441023))) (node (node (node (lf 1252017190694215698) (lf 126458467762266) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 846777897163456660) (lf 123709890978005) (lf 8255266907)) (node (lf 10805829783) (lf 1548349) (lf 7181459491) (lf 3260685)) (node (lf 10847144912193109418018) (lf 1026937276964839618) (lf 136904835915945) (lf 3178845)) (node (lf 15906250925) (lf 15101206735) (lf 17114718415) (lf 139648178307096)))) (node (node (node (node (lf 1679533) (lf 126455917625396) (lf 1679533) (lf 1679533)) (lf 12819226795) (lf 16510599318) (lf 17248886993)) (node (node (lf 828750302635278472) (lf 136355146301546) (lf 828750302635278472) (lf 828750302635278472)) (lf 31339772715033) (lf 69825498701915) (lf 14093889002893577404510)) (node (lf 87650737709102135901454371) (lf 1135011022027194524) (lf 128108474425509) (lf 3211553)) (node (lf 89464347826477860678565896) (lf 129206375243971) (lf 1071986469458690218) (lf 3359083))) (node (node (node (lf 10403094675) (lf 116560715481146) (lf 10403094675) (lf 10403094675)) (lf 3557187603) (lf 52232909905947) (lf 16510632114)) (node (lf 981871590655615122) (lf 136901614182553) (lf 17114587355) (lf 70927023841377)) (node (lf 29140078370853) (lf 140200551833759) (lf 13208364209916567142438) (lf 3211569)) (node (lf 102816082665643) (lf 14832738507) (lf 15906726061) (lf 3473785))) (node (node (node (lf 99516339626131) (lf 2064508) (lf 99516339626131) (lf 99516339626131)) (lf 11363464596172608782356) (lf 1810525) (lf 140754200477928)) (node (lf 14832607389) (lf 105016045559963) (lf 9445746397716005126304) (lf 3227907)) (node (lf 125906229502117) (lf 15235375299) (lf 8121032807) (lf 3162431)) (node (lf 7315234859) (lf 14027448523) (lf 69826438324303) (lf 92369177608216))) (node (node (node (lf 10671562903) (lf 139652607492186) (lf 10671562903) (lf 10671562903)) (lf 11437233557518980268054) (lf 121510733455565) (lf 70926889492541)) (node (lf 12819095707) (lf 68723570860077) (lf 15369789635) (lf 3211535)) (node (lf 100617059377319) (lf 6912860231) (lf 16712016041) (lf 3318163)) (node (lf 8707709976289488486564) (lf 5704933443) (lf 140203773485263) (lf 1376296))))) (node (node (node (node (node (lf 141841429446674) (lf 126455112319016) (lf 141841429446674) (lf 141841429446674)) (lf 3154468903) (lf 6241820693) (lf 16040960233)) (node (node (lf 819742003801809042) (lf 138553498501216) (lf 819742003801809042) (lf 819742003801809042)) (lf 135802505322663) (lf 123709890928845) (lf 14020088513050138345532)) (node (lf 53328528793625) (lf 103916399665325) (lf 15772442819) (lf 3178773)) (node (lf 127005875298467) (lf 126457663250626) (lf 59930565173323) (lf 3375461))) (node (node (node (lf 1695903) (lf 102266795671606) (lf 1695903) (lf 1695903)) (lf 8781505959783715651750) (lf 6510256153) (lf 1071986469257216176)) (node (node (lf 50031738707987) (lf 139654889193596) (lf 50031738707987) (lf 50031738707987)) (lf 66524279119897) (lf 12913153249393756454942) (lf 141304358953151)) (node (lf 11476983971) (lf 69823216705583) (lf 128108474179749) (lf 3227943)) (node (lf 101716705222821) (lf 129207314768067) (lf 68726792478821) (lf 3309935))) (node (node (node (lf 801725406134829203) (lf 128655343566906) (lf 801725406134829203) (lf 801725406134829203)) (lf 12148170899) (lf 104576584825607806998102042) (lf 17114783975)) (node (lf 6241361941) (lf 1116994424494424216) (lf 17114587295) (lf 17249067257)) (node (lf 10773348923201055662114) (lf 1144019320927797406) (lf 131407143526567) (lf 3473717)) (node (lf 102816082649251) (lf 14832738501) (lf 16980484325) (lf 3391869))) (node (node (node (lf 117110136316053) (lf 126458065109076) (lf 117110136316053) (lf 117110136316053)) (lf 103916265447573) (lf 68725718605853) (lf 8523849851)) (node (lf 4228112411) (lf 105015911211163) (lf 7181475939) (lf 3449251)) (node (lf 1026919682631073957) (lf 117111747289283) (lf 7047258153) (lf 3195211)) (node (lf 90673421238059478307651620) (lf 14966972619) (lf 16040943847) (lf 116558433779736)))) (node (node (node (node (lf 13020446866) (lf 139649252048936) (lf 13020446866) (lf 13020446866)) (lf 7449468967) (lf 14765695124) (lf 16040927409)) (node (node (lf 88520954929301) (lf 136354743648356) (lf 88520954929301) (lf 88520954929301)) (lf 9076626847213796245654) (lf 139103322218653) (lf 140754468831420)) (node (lf 88521290514584) (lf 139100906021021) (lf 59930162520101) (lf 3227927)) (node (lf 1035927981128999074) (lf 58829979623499) (lf 109412288176133265261609002) (lf 3506533))) (node (node (node (lf 1543675923) (lf 125356540198966) (lf 1543675923) (lf 1543675923)) (lf 11879702701) (lf 991329) (lf 811091)) (node (lf 120407060603027) (lf 136901614297269) (lf 123710025195679) (lf 1153061708850118878)) (node (lf 15235113123) (lf 11732412989545260630046) (lf 1044961022799544484) (lf 3457321)) (node (lf 8560118009301034123400) (lf 5167996997) (lf 68726792478765) (lf 3424627))) (node (node (node (lf 29139004497941) (lf 1736788) (lf 29139004497941) (lf 29139004497941)) (lf 12550824099) (lf 122610245001371) (lf 16577781943)) (node (lf 12684861595) (lf 33539064487963) (lf 106390194929471084095471648) (lf 17249050849)) (node (lf 125905424130211) (lf 5570601027) (lf 9076843046387410583718) (lf 3424567)) (node (lf 837765199746654370) (lf 5436465227) (lf 16980484269) (lf 3359103))) (node (node (node (lf 954862087519248530) (lf 139652204838996) (lf 954862087519248530) (lf 954862087519248530)) (lf 846777897163571348) (lf 68725718556749) (lf 8523833451)) (node (lf 6375858207) (lf 855787295844155546) (lf 6913024067) (lf 3178765)) (node (lf 56628003282983) (lf 116561924366530) (lf 128108608659625) (lf 3359067)) (node (lf 15906218155) (lf 16040845519) (lf 17114718439) (lf 128653061865496)))) (node (node (node (node (lf 147339658756124) (lf 116560312827956) (lf 147339658756124) (lf 147339658756124)) (lf 12819243183) (lf 16577716375) (lf 17248919785)) (node (node (lf 720660063086346376) (lf 136354877866086) (lf 720660063086346376) (lf 720660063086346376)) (lf 31339772813353) (lf 9298167940976811278492) (lf 2089087)) (node (lf 6644080675) (lf 1135011022429913260) (lf 13134568226422339960868) (lf 3244315)) (node (lf 89464347826477860678582308) (lf 12175328513094859710530) (lf 131407411765419) (lf 3424615))) (node (node (node (lf 5570224147) (lf 138550679928886) (lf 5570224147) (lf 5570224147)) (lf 3691421747) (lf 1794139) (lf 2023651)) (node (lf 120409073901723) (lf 101716973658265) (lf 140202833862863) (lf 1148553160883421374)) (node (lf 29139809902627) (lf 140200551866543) (lf 13208364209916567371846) (lf 3309867)) (node (lf 10994520702001000833058) (lf 7315628109) (lf 15906726117) (lf 3408249))) (node (node (node (lf 86321931657363) (lf 1884262) (lf 86321931657363) (lf 86321931657363)) (lf 33538661834789) (lf 999920078253801626) (lf 141303956300009)) (node (lf 14832378013) (lf 94905178124557991190806554) (lf 1153045214564942032) (lf 3187075)) (node (lf 99517413531813) (lf 15235326147) (lf 66527500755045) (lf 3391803)) (node (lf 3288703019) (lf 6375989319) (lf 69826438324327) (lf 3473791))) (node (node (node (lf 100615582834835) (lf 128657491050586) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 123709890977997) (lf 8255266875)) (node (lf 12819112095) (lf 33539064504365) (lf 106993846205060452603936802) (lf 3293453)) (node (lf 96218610196643) (lf 125358554316997) (lf 16712016101) (lf 3277149)) (node (lf 12684992677) (lf 15101206733) (lf 17114718383) (lf 98967321215016)))) (node (node (node (node (lf 13691617436) (lf 128654940913716) (lf 13691617436) (lf 13691617436)) (lf 16040452267) (lf 16510402710) (lf 17248886961)) (node (node (lf 828750302635262088) (lf 138554169589866) (lf 828750302635262088) (lf 828750302635262088)) (lf 66524279136297) (lf 69825498701903) (lf 14093889002893577404478)) (node (lf 11208532131) (lf 1564735) (lf 130307497681093) (lf 3359011)) (node (lf 97318121824421) (lf 129207314784459) (lf 1071986469458493610) (lf 3391851))) (node (node (node (lf 12013707411) (lf 119859250413626) (lf 12013707411) (lf 12013707411)) (lf 3959873587) (lf 104576584825608357357961290) (lf 17114800375)) (node (lf 1286173) (lf 833265998702641304) (lf 14967070879) (lf 70927023808609)) (node (lf 55528357437477) (lf 860289795624386718) (lf 128108608643271) (lf 3309873)) (node (lf 129204361732267) (lf 15906480331) (lf 139104127639781) (lf 3539321))) (node (node (node (lf 117108525670547) (lf 2080894) (lf 117108525670547) (lf 117108525670547)) (lf 11363446580124630417428) (lf 53332555817045) (lf 1153058410315186360)) (node (lf 8117414157133615939732) (lf 103916399648923) (lf 1153045214564843680) (lf 3260675)) (node (lf 810742502202319010) (lf 1017924579749298371) (lf 66527500754985) (lf 3277119)) (node (lf 3288703013) (lf 14027448519) (lf 69826438324271) (lf 98966247473176))) (node (node (node (lf 12282175639) (lf 125359358771296) (lf 12282175639) (lf 12282175639)) (lf 101717107957911) (lf 139103053766869) (lf 68726792364093)) (node (lf 14966579355) (lf 68723570860061) (lf 15369789603) (lf 3244303)) (node (lf 127005338443943) (lf 13893165251) (lf 1117020816129425576) (lf 3342687)) (node (lf 1433647) (lf 6107586627) (lf 140203773485231) (lf 116559507521576))))))
set_option maxRecDepth 524288 in
private def p2446607 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x213c517c42310a528b61ac83aa8d171b1c34585f50bee190c01584c70d662726080841c900315dc299468b8d8e190c345865c8b9b189431585cd07f11a2e36386430d6227bc26284c7096612f42aa85710aee15f4515868b067600aa345c2f5067e085c31485a50d1616e450f840f1002246611c8237104d200642a8a250f62200414b88289003288c4e488668f63289440088090ffe0d9448c85110f1a1ec2515c61907f20f0c3464a27805623fc5134a29867a289e26386b29447050451189d4944b139427388948df71f0437d4a239272096a510c3550755287e06c89669437233c3488a1b12ce287606c840e94371c1440b4a198472096a50bc8f304f1254631f8950942b19a42d386809427199c340476d8f761db2505c2490c791e2e3dd878a8faf282c3eb4a11857e198a507c5770cc5283627685d7139d1d4e3b18752941723c429b4a098cde1a7a503c59905e5281602280ba9407090431e47c78f921f1a500c9370d3927fe4e5869c93fb05ec2a548e38c9a238a4fdc9550ca927e618f828a93ef090c4ca47c78f8e1a024fac9370ca927ce324841893e3091c31e49ef8c921aba4f6c4e70a251bfe37f80228f0715ac29547818f061e024dfc00b017226fa4f5c6490c79150e295854306bd27a6324841c93cf19b417d868493cb090c17649e380ce027a4f0c99d0d09277e4ce869c93bb01fc15a809c93af13b429b49c386f2270a3c9c04913ad1d2e3a5879304f214e418f85d50d61276e030827293b30b0403382c493af0d84208450b8a1618f24eac14112351d7e3af874a8b2b165417949d38c8619724e8c5a50a21273e0b88538939b1f543a7c7bb0e9d272e3ea87978f761e5a4e4c14104b624e448e49c78a02166a285c0090016142a4e2c2bb013d1d6e322875a9387175429b48f791ee144a4e0c1870aa526fe1d5845a9263192449849bd8a1618f24ddc5d70a6d22ce459878a9373175c29c436386c614424dbc6690b4e1a0a36cc7c30db11bc637880228b2316442c783b3072926d632884208ddf1bbc00b47a78ac61b5e1b285108dab1b5c36a45e580a209721c9c0230bca1c0c3be87a6836706cc0da8441087e028c0538393071e23123b2c7c10ec90c661aa83bb06e90c5e18c8019062d1f3e348868f0926259a376c6670d0a1f1437687cf117126ce0218086835f06040d749b1878a0f0429549af8be606142a549a7870a269a4d6c3c706dd26ae00683830a92153c2f9818a93530f1c1ba48df89f214ba2acc5590ace201a3a4c48511bd1bae3a486eb0ca9269e2f88548934b07dc00f49a3857619824d0c2950cc1267e14a8664933b24d43e2499b8bd2241a3afc7d10f0d1c06011832f0e021e943af499982b615e429649978b9e0c44347470586260c44382499589f618f24c9c15b0af213ec2db852c8e0b173400f46eb8dd61efa372c0230dca1c124c8c2fb05a5263e31d859c931b02e422d498b8c8619824c4c353070d261e2f0869c930b08dc12f4983855e198a185c30b0d25260605c82f292ff172400f47318dd61cc24b5c64312d525f649a878692cf17344b3497b91661d124bcc4e50a6d25de272853a92eb06042a54973898a25c630086ae92831ac44a086b292df0884015496d8aee19724b5c5710cb91d6e1578660860b1d6c18247438f921d0a4b4c4a908391e263e4878892cf173c00f472b917e1caa388c7830e211ee6321841c8dcf1b9c3dc47138f821c4a4b2c6a107b61a7a37ec02301521bf438ac7c30e29258e478853a92c317d41fa862892bf0db400f472f8c8a0904157828c8dd31ba4397495d89760e9422d495b86ce10324a5c649129525662f786b092af1a144aac7b712a71f243e349518d8e19724a7c8bf0e8124ee2be893a929b126c20e494b896610724a4c4bf0841251e1d3845a928b11d422a49438dd61d224a0c4c7127f17dc015493d8f6e1f243a1825e92770ae433149398f1a1d1a49bc7b5126b1f443e74933923e1ed2498c4bd084124be2308684925b0df429b47278f661c9a495c2d10eab1bb43aa492989da18d247ac8f50e85249e2b889258da21972491c23905f6096a490c6bb0ca9247e3e88792923b0d9428a491b89ca144a48cc67507f618d2482c3bd1209245e10081b6922b14bc29683c90b96007a489c52f0a5a0f241b7490987da2422488c1cd0b45243e2f385a2921b190431e490b8d761a7a2c6c4e70b4e16323cec7d10f392426112802a920f18fc36386ae920b0efc346490385be1152480c1bd05dd23fe19c8337005523f627f863c91f71b1447cc5f50d5d23de3c488f58f921eda479c75111e31ea43cc48b7916e001a477c1330a6123b63248339098e1ada475c0dd05d923a600788e7817211523c6c6e90f1923960b8827891c7140431e48e18a6214ac2bd815e91bf120c00f48dd861e170a46dc30f11b30c3400f48d7849e2356128800e91a716742d181fb077e007a468c6c50d1d233e362868c919b0e7c00f48cb8bfe17f401546f18dfa1b6e00b86db0de11b5636a80069193141c1d385a0918f141c284800e918b001c00b86d50f821bba461c27911831ed445fc7d10e95170e2e285c3003d22f61d288bb8982114245cc3250d3d22de01186d90f861bf245ac6fd004522ce37387ca91630d5c1aa859a915f01fc20f48ad8302153a455c067082122a6414829b1029) (q (ReplayFast.packedGroup 6 0xa54580c98b10b52bfe0a084e704722be257ec88f0ee3190c330877112d6222a3b8c9cd08621dc257dc14115f31e243a185150f26097a57bc07f08392bd6328841895e70ffc38f4af1914a2bbe217888892db25b44294a0194021952576c6e715d525b64b68ae095d715a432a48af8ca222ba574c41f15cf01fc3e84ae58a5e14ac0fc815e95c726c41fc4ae1885e216a56fc07f05192b7617b813d04b525b6321896c95b71b5c34648b788020ffc05288b68ecb1d943774ad789f616fc2cd868d0d1e241456b4ad989f616fc346868f0a560f1c56bc0dd0929273653f8325052e05c44e68aac95ab15dc2964ad381520154385871695a30c9413d4acf89da175c38f87d30d392b361b5835e959713e429545a98a2622d42d486da95930ca419386f0958f15c432f4ac58c8a198415a87e49587191415a8660918b029c4624ac18e161bca55fc75304f12af611c871e957718fc3594ab98ce619e443e4ab78e1e1bfa55aca7f0e3e1f4a559c7fd054a2052558cab1053e0a944084ab18fee0a6c3fc4aaf951619cc338883e955b08fc13c4aab837e167a554c41106a6107a553c4c5098e00aa51bc1cd146d1f8655387f905521f82553c2a1053e1f72552c8330b4e20ba551c42f10052a86154801103392a7e4bf801f06da14c254ec21f044604c254dc1850aa52a660e68a690b392a5e534859a952b00a41f38a938b4607bc0e74a918cda19a44234a8f8cd619a443b49b989da26e2545ca8b10752a361928828951729fc4144a87950e22842d38892951303fc05d4a8791422a044494a85944a2a0e2d385109503139c2884a7f864a1a82511c509048a18f24d5c60b0c2e166a4bac66d0cce213248dc5070c791f463e887e9885e10d43f447d1910a10c43f847c98a0615223e1c2450c7a049413647c1817611623ddc87f08661faa3d9c41101b610323d7c08305191eae335866d107d1e9600d80ba8f0b1674298876782421d9a3bec14112451dc641782b50fd51dbe138826f03ee05823b4c3a7073e11241b8840c83df166c0f785a28ecf07ac0af413f827e246a3b1c55b14451d8628189aa8ebb193c4ba40178ec2005a003c761000d008e3be80228dc31df437047578efa1da227bc7a509ed1b8e3d286e28dbf1e9436f46dd8f661b72391c7b30e451c3e3d9870e8e171ecc385474b8f861d9a39ac7c30e691c263e187088e731f043ae47338f821cca31ac7bb0c691c7e3e4874a8e371f243b847038f921d5a37ac7d10de904763e8811c8df31f443b741e78ec6079a31ac7af0c691bd63d5863489ef1e1427b41e78e72079a08ec71f023903c638d80f080471c0c01140178df2005a379c6f3002d1b8e37a8016800f1b8c00346e18dc2001a36fc6df000d1b7636e80069223142448841b38cee06ca2a1c5030a85142e022850a8b8313ec2e049598c8e25624bac24b12e928b63278a2c93ab156c4ea49af8a0a26ba487c501121d22e633988b89217199c485458d8cd216321a0c6430681245e0eb891694430eec5104a7d8af6198a53dc0dd093229e600e831c94ef0e942284a75874a1682539c4bb08a124a62be86648f5b1f243d6892887c718941f1862c94e310bc43149a78c9a269a3a2c7bb0e8929be326863c8f3f1f243cf4a6d837a089a2e0c5c10b360eec2954a6b81fe0bb2534c5bb0b7a007a533c1c505d51bee37d802294cb07bc0e84a638c9212cc3594a6188da297e181868494bb0844107827894b712843504a59809e0c0c12e4a57818e097237bc0170efa1bda52ac46110c1294e333868294a312a420c46d98db2001a4c7c98f05d5293e0e582ea949b012412e4a4b8252049c1754a498cd611843404a4783d60baa522c5d70d39290e32186629483126c20c4a3f897a1ada51cc3a306bd28de17982eb019e234a4bfc5cb12fd28b60c0828a945708fc19282d2943722e44144975830e0a4a4a0c47f0d220d0e22a845103f6033c482801e86830404082841c85230d0c012834085130a4431c82888f63193c4ba47a9843e07423ccc8f504b51b5e2498491003d1236246848f003d1a2e00d801d0629181e08283448b9b09c413680d900d90f161e283f88713190c34586c71282190c34586c7147217dc10b89ef096617342be8a39042e17dc36389ef0966190c34585cd145618a43038a3707122074440896706261f3c211886687131b1c321868b0c0e28e42fb8217067627bc25985cd145618a41c48811105a259c18987cf084620aa1c4c6c70c861a2c30388ff147217dc10b89ef09661734515862907122104409896706261f3c211883c87131b1c321868b146e28b451c85f7042e27bc25985cd147a28ac314823f07121b5a3a5c7ad0c691b5e2dc85a50f62259c3e780dd14390e263638643134205c451b8a39042e17dc36389ef0966190c34585cd145618a42dc8a250b4a155419d8025063e181c13c874b0ea21f443d487870f3214ec36b8a1b0b4a259c06e83790aaa190c34887cf01b6205c1c48517026609d413982bb1366107a51ec57710a928e6321868b147200aa51dc14f0a5928e632184c713911ec62ac87b0945b190c34586c7097a1acc357899b0bee00ac07e810108aa116c2108483145928de363896a8c0f190c34586c70c0e28d65138a338bee0cdc358468b898a23ea303c6c70d162344321865d0c0e27bc25987cf1463) (ReplayFast.packedGroup 6 0x13de272855b0a290f3e1e78852899b11cc371877680070edc11c82fb08e61dd43bc87770e26005c0f381dd0b5e1d044a182d50f7e02a44908001000600e42af84f70de90f3e5178437000e0b244ba83cf1282133414a8ab31316202a266c23905f6030426686a10faa1f4c3a289530e06286412e89e705a60b440ec8115006211ac37986f70dc61c8c39b8719028e02a44db802103711336060823905f6128424f84cd0f961f143a28755126a097416982d10d3e00c427a4941859225d44a08295054a2c024a0c84f086e08e417d80c112821c7611c82fb13ce1174266871d0d41030611c82fb018125063e587c50e8a1d5449a825d05a61a8401884a101521c5c385820b00a9133626689e6818329843e587c50e8a1d54060492b94c225ec52c420b893e128411c82fb04161f2c3e287450eaa24d412e82d305a21a7c02584f48417127c250823905f6279c341846b12561b6c37b88b50f42082c34f87d50fa61d14381894105a5082e11c82fb0bbe082c16885b50eb21d143be492b847224aa560cac100a91bf637e8260959f194403f828d083e092c126840d06a6003a1e7cae108620f3a55bc58903712736207886a929b0dac20649418472079c12e86e300621c64054492b83ce077449587408e2b15a4490458b8b1606e2029c05304c113ce3228af6879f2b1454640e5854a08e417d87b70f6a254c3a1870313ce1a0c1158a19128209741db8137009a101437786f30dba1bd4389873309e602a40dc82d4800f0b2400380e510461c541e788168e2b108c40c45d18d221a3c2e8874881cb039442945878dca1dfc25340e581ca2172213c74d0fa609ec3508071129903962c3800701ca19cc42f40e581ca217a107c38500550816102820f032d039607284268d3709ec52e8ab700e912163288af6884f109442d40e58ffa039418ac29705462b62072c7fd0e2a0394213849b0d362be416485d504721a3c34682f50d16121450c83150e8207cc3aa82d3014218a41fc83dd08b5109e3fe80e5084e259c24289cd1573171c42a49cd8d220bd43fe85a504721d8c57f442785921a3c17a8a190e8224d455c8a8a81cb03940a0842709362be40a085d505921a3c3468485062a07cc42a85770c49109e1648a8b0c8a28f432f82b507fb109c3f240e587fa0ca407243fd939a126c24f83fc939b050442a85c702822154099823915ae20a457e89cd0a5a13e442b47158e2a2b4c3ea8745159d1c5638a8ad394362ae62138ac48e2b1ff4569849f0942126c1fec7d50e8a25043e98703027a04dc11c843715ba0c9c37f88b506862ae434782f504ba013438a83fd0db92b7656e8af995720d0a56ec7d50e8a25043e987030e9e08e421b868f05ea0974169804d00a202a438b870f00ea09ec56ccac510512b3e50c82f5159d03960a088550b8e1f4c38187d50e9e08e43478ad705ea20a416980e504f52b5e3ea87450d1e0bd412e805115892b4e3fe869d0faa1d1411c8acf05ea286412e814100a2190c5814acf8d221a3c55cc48512cd0ff61fe84f30c692abe28481c30b39250611c82f900a60972060c25d01820b4a3edc01103351c5638a873503720b5401880a8830f17542eb87db1132017c27c856b0c9e152c2978187120b0dac00747db8bae22644bf87d989f215ac29645a989ce177c2d44781854a216a375c1410aca1bac50c47718282145a38ec7d50e8a097437ec049081d161e003885d0722213a27ac20b0df90d0e34883430d19133e0188ad287230b2423f869107221a3224ac3e714410f3e23f86910d1a07ec4a083ad01b2007c4828459007a2a221d6c47f081d0e460fd840f01b20c52003c771000e2064211881686a3221421488628367179c2a4400790a6217c3b887fd0366001a115c2a503cf08e456e41b3884a213a003c85d1572001c583885b0592213c2138109958a2aba003c7d90f021f4c38d87d504720b24567886b10f20fec22f849d0c6a109c220843f09c6028c05380a5071a001c4478109113a2b5c2df868f0d1a168406e81ed043e12540e783c7024214c2084c3510fa61c6c3ed81b309ea0e3c1c885870db21b5437788b505ee04f411581e6800f0d4427384eb0db2001c38e876b0212133c1d683cf072d2b3e58388510c862be45678ad9084e2c0e32e8ac515fb2bf44e6882895b32194434857715b12b3e32182390cba213c1fd8acf15fb21542b6885695f3190c4d081410c861f543a28a1905ea2bf457c85550cb92bf6272842312d6219a57cc7d50f162c0c289477190a61dc440a496d88021b723b8c85f12da2ae457e87fd0ee221545838141054a08e42b286550f6e1d0c12d87b5126a1a841668b0510f61d0c12f80490e36103c57c845d0c5e1102582c141054a1d0c12d82f50aca2c12584c85909271a3c34884930b852c163a1825f00921e2420883610a2e2c0e2d2868e8ee32ae45818873111e12743b84b03960e2c145814b07893a2142581cab91606217442d84e5028208e43218661052a2be439687d30d42261c1948327151a2b1442c80110b721bec0ce868d0e761b5c0ea822c95fb1ff442f896d047210bc57e849b093a21cc43c84e70282190c4e984190cc215541bc829515f21e544dd896b10e92bf62178afd160b15544e9885a95fb10bc57e87d315721a742eb8b0390b62bfe4b5885695fb2ae42178afd15fe))) (q (ReplayFast.packedGroup 6 0x18e417682f301ba07b400f496d8796037400f496787fe25b2247cb65091e12344b38b67861a1a3a5b2c6910d1a0c3c4b346318f161d14318851496c715cc39cc17f0a950d8e2d88362865f0bec180832f0e721bba5b0c245048e003a5afc85d0f471aec42f45b5802e1e8c2da4ae195c211525aec0dd01a20bba5adc3c906e12d6606780ba96af07ac0e74799853608dc3cc8654857309bc13982b902c12d56326855296a705bc102853896a304ec11d825e969f02141464929856624a2267c4cf12452d3628085fb16392d2e2fc86b0969315cc3d84b47894a1a82131c0850525013e181804f04c52d162eb8a08835b15d40d64b4388a20fbc2cd4b418d6e182c359496980fe25a259fc10f09bd2cf6110818c967719b43414b398cd21eb259bc4630cd61a124b5c6d112d52cd62b9854a9667072c1794b3187ae14da55fc171157d2cbe1128346965b07441784b2b8aea198a594c57d057d2c9e31b865c964b062c2a947718bba1bea223c3d5088d03b6196827b01da1a821cac5b10ee20ed434040e981d213321a6c34d07292c8e3a9827c9643130c2284a5b8ce60ca452d4b1f895a1aca52ec32b14ba1a7a58ec1cb0b3923de2b2814111ee195258cc10501fe0bba586c4e909d61b52584c027070d2bb604f809b01ea0442575c0fd08b52b861f3845881f303e408849ed8c7219820a1c14313d90c4e033826e86230c44189801e934b1a3c346852d01ba269255cc30d061e1b5c00f83c90d192ade1e4801e952702c422c49f985da07b41794207840e04640db495f93ca0bc410e8a649273056c29648738f161d1428986318c62096a3b4cb1308ea2b4c22a876908b1218607c810e8f7f0cd417547a182d227e20d9c50103651e0618085b30d051d66275823b0e3d1c2636d85828dd703ec04345a98a061414007458387ae03bc45a41ad83020acc0d64401881e104406e895e85ef18ec54941e78aca1952072c4a3130d000e200800280a3179c2a5400380a20bec19486730bca132c3c0885b0dd6215438a85690f6e1ed44a987430e0624d44f386831246079c52b8003163216942c1813301ca2c3417b4583876e19cc37b87590f421a742c185b4859b193c31e42a3883e0fac4c440518bca061c42e8051059a16a417a86d1047225ac54688570c8a2b1432e82a30aee21543b185a50d191a561b0840c859b0b34028c6d1047225ac54688570c8a2b1432e82a300a215dc42a814106ca097c49c84f6859b0b3442745a98912213a0c3c187080310a442d42f98d9e1a3217bc7d910ad061e42d85e5030e213c15282f70dd60be41928837093612141d8c4350fe50bde17a82f687231edc32a41878bca061c42782a50dd6179442e82f98d9e122455c868c85ef0b3442e4187854a2bb40c342cd8d9e2ada0c3c2a515d60bd421a884f0ce61f5434e8773059a0bdc17c82a504721edc3a1818707221efc5648709076210041ff805514b21b621c8c5dd0d29061e3db87430f120c9417a884f0ce61f5434e82f705f20a941948239163a21842d48b1f0722061c41b486185ea218434acb0910b90e4636786950722171c439486190da218436784a915c12c263678b08963f2c74589887b0d9e1a4258ec48908ea21ea47ac8f504b92c6e08a81d90371045e08b81468eb313342518ac88b0b19cc3ac87d505a2161434f40e58f6e254c4f3867305f61a0c1db8743054a295c38186eb06520c9c56484a301ca000a58cc46508ce2b2258bc6e712412c561a98370962711d42074b11890e0dc2587c4b5096200aa585c42910d12bde244840e95c311e41a14ab789121a42029c23905f2014a2f2c5e51029295632085710cc511b623682ff0d09077e0cd819903be08b251ec171155925ee278816d0a7124ae206879386aa1c761dd83708bcb001c42f44f581420b52003c00710a5046e08d8ab6800f1ff40038a54899f25ec4f3420b85461792060c97b04b9001e00382fb15c219cc11c84030f26126c24e84a1147a082c27a80c10e3a1f2c3e287450eaa097426782d289eb0a5c27a420b8ce608e4151892b093a082a51eca8d10a2191424284190f721f9457b80830546117424089e700d61f2c208874506a61df4491800f10aa04cc27f857712291e4e17d8673047210c43c986a10faa1f4c3a2895313ce117438e840f052a0a5c024882904c219140a08a3d0cc51e4e17d867304720ca41938a8d0fca191415a86630aaa15dc2b8885510ae05042728b0d0df62c2c3e5878b0e8a14543c98260961b17841be87d7130d2c2e17d89e714c21a0c23585b30ddd2c1e5448458800f001c57086cd10b92b5e56b8450960b21ac2118884960716dc2954b0192aa279a57fc379115d2b86570885295fb092c57cc5090c792bde22a8ad3081d2b7612588fc876311041d884468b5317742d441878092097c0998141030e224256bc0ff08b12b4e066803d00d523062af81710caa23045564ad18b861a4a52bc23914ad16a60a085650b5113d641484850fc90d4652a835081d308e412e82d305a2013407484f48b7f16fc3494a5785f2295a52cc13704bd2956211884e92830bf434181dd05a11efe19483271169001e00388148ef308fc56843cf87720fe2003c00710bd04262348a54800f214c1e7800715c22144230849d0862279c3e28935059204223bac07f0ca20a321e7c3cf10bd) (q (ReplayFast.packedGroup 6 0x31bc4374c95913a321444b4c938f6a24d4350866f10b132466418c5f0d3d323e35e8884991b08d4645c6d30c5132264488899101a20dc41181e1846e0782643c5051219321633789fe944b289444684ed1115320e333866911413206234887e8a8b151431e4c7f8d4e18f263ec237118531ee427842d0fc925c6323897098f30f041b74c778c9a107a63ac10101f60bca639c89908c621d2638c557174a24cc32a4c6f884a2222636c42509522222635c321064622d2634c4f9083e10741f58b8a98cf05bc2ed853898cb2b84510845898c718a4311821303d215e411a4c6185ea1a1462fc7a310b524e62bc893898bb17e435b4c5b96c218f262cc63b04e1315e27c856f029e244a62ac8ab00ce103c1e386d70622314e0ab8274989f27cc20e838500fa00aa623c8ab1055231627c856f0a95028e05188c495370934627430581fe0924179830503da0742131c4c7098a31440c482630c76092c623426383120a4c131841515353146126802b03122fda627c24b001d313603f841b14c627bc19e8908989705f4149406b88221ecc0354c4982fa0a2259ac5ef166930de1c1800e84c7098c5fb8c370b52311e622800e84c70cf413148ad89f222b2622c3830aa5310e10b86289883020c21041f58c56188c0fa8234987f1c8c3794c3d803e0db42064c3b92a6292261ccc03081d30de3008603005530d619a86b697f312bc5fc47718bbe1dc2619c6bf000d30c651986b10bea00aa617c1810c9e0a3a616c61f0c2e07f255bc40f081a036455b48cd88aa114405888cc94cf190c20c4861861a299a150c7e5054220a2270c4e110c2135a41fc6770cea20fa382c7cf0e0a1a3c3468491062127fe2eb89ff13711a4634887050d1907260e4802a9857136430e84da98530fd426c49d984da2764139448f8d9e123a613c1c105d530962f5892f8bda00aa463c8c70b36168410f85eb00551eae21b87ab125d308e02d840e8acb1594402855f111515962ab8565100d230e2af817111861952610c4e50aae144260fc48108fa007a60ec06701af035c2074b8589ce2e1260dc1f702c930661588ade982f1b2c5314c1583f209ca609c3c90796104a49cc15b127214bc5b7c3c916dd304641681711101303e0fb80dd063530360fd81f904e9302e31d863711fa13f40074c098b8616725e7c64f051e153c5e7854a980f0fa4602c45b126211445a9c0d117b929ae20e83d98076021a182c10514d5078614b81710ab613940a085150f0e1e4448f88bf0e62250c5d2853b04f209f45a9819704b6097c1ec80eb03c2031437d83049807121c245801e980311f422c487d9802229c335887c9803199c338887a97a719245e941cf8b42166c10f81ce97ff166c2cf8509043a073a5afcb5f11452cae3208b2a97fb05c42b0853a97f70f941ac83a897f30e7c00f847b015611525fbc08305252fd630186b697bb03ec5ee461b89b6186c26c477781a6043a239c10517e90d8e27389b70b4e28542ef851306c603240f186e30db61ddc45a84a1094a11ca5fac0fd08a92fce2eb881e8e671ccc3774bf1845e18a25f7c081001d2fb6080804697d70f741e74be98bca204a4efc1e9046910fe0c4854a87ab19a44ef8a14872724d437c86a10d3a10fc10883d507252a0e2738a8297cf204c11f881097cb0ef41d54be3908605043fd4be188b6114406880ba97bf006424c4bdd808202ea5edc6b3179e1aba084c10910c6118c4384bd980fa10725ebc0d906392f5615982f3024e06325e8c33b17a12f4e26285fd0d5d2f462ff86b0979f04044844bcd844600aa5ddc0850839061e12a818680070954001400784aa001a542c5811509050e2d581428f5f09343d74551819a007a2a6c5510a99061e34b8186865f0c0c1974003832a000a4a0c66d1281001e34b800691ef0a9447b4a1b8ce6286a236c66d08d904fe2ad813e952b0fbc54a4aa18ad22a824ddc4ed13751d863268760973719b45dd49738c9225ca5b1c5f316c5039633880e49537141454d4a7f8ce629fa3d7c6510f5d28ae3398a2a96eb14245ba49698ca225a23dfc2490f7d046e0ee811a959b13f45664b7f87ca2e6a28fc51f16fd2d5e0908b568dd701043754bcb849e18f25e4c2410ca201fc156828e971b002403545cd848217345c6800916f12f1e2bb8950978b12f42284bc3893e261a5e0c067177f0adc1384bbd88ba10325ddc2fb0d052ee615e8a42976f15ac2a541298252062a591cb230f352ed60908160976707342ce4bb1801201ba5d7c23704f92eb62f1890b041a2e925d5c7890a211cae13e872b03312ea6005806a93c3278434f4ba78afa198a5d2c4e50a712e8e328863c97430abc52a4b9f8b4e139c4db851305ea04cc1364b9d8c8618f25cdc359070d2e662dc868c972f1944505447188e21a125cac2b50cc52e4e0aa82729723178c4854b8f874e1142456c56f115924de49b8a08971b09c401d85cc97170d6c1c34b89852606941464b8781720bc25c2c5a70a250dd61ab8374970702e422c4b8186ae0dc25bfc35716b5296611d8a588aa318dc2a84b7d80ce103a5a5c64716951c76458871c96f7209c4268a0d108d2de61478b3d05192dde06d89ad001601b25bac1cd0b412dbe138826d01b22dba5b9c24304da2dc61838309003d2dbe0fd801e96db0cdc0e585ff16d71adc31b859c96d3) (ReplayFast.packedGroup 6 0x221a574c65115d1346625e8d1094ef29dc1484d11850e344468c4d2d84e609b4156806c9a57036c06e82729a2f009c68b4d1f8556338268ccd2b050e34a4674856b0aee11d423f84811a320e1c01383df1a3d34ae1438ce90a3634a454a84810ad627cc5bf89eb140a116a694c9ad050d349e12082729a4b0ab46704a75838600ac2848a749a470bec40a4d1b808e003a689cab310b5230642588371132228c460880c947b1d3c37386551092202c44b8a3d106933a614383c7162a33a467cc649097a1062674cce9050e344c0828449097633e40154d1399d20a1c1e38b1508322bd420d86370202330c1a44ce99a3612ec0828287078e2c543d28d230c86107c0158217044a344c23f8b8119d20a1614282909a47344c14387a508fe346c23a8d21820a12ec65d8d1f868a1b4c621c2251885347642e86bd10a5346e14387a5078e2c542408d131a33345457a841b1442040468bc0290691345620d8bdd08b5344e25e82871a1e3446005835506e9343e1438d03878e0dc254ac02701fa288422d4a778ca22e8c142841e8f4b0a1c1e3837686eb116c06880fd01750a1e14387a506ea2a5428d8527198629dc1b584731a1e340c0074d0f919a11540e282dd0b3a343630781fc94ef342c08283750f4a2a5428d8cc319ee29da685ccf708a1341e5b88272952b0dd454a8d070f4a11cc3c98a7794ee34261f7802a9a0f0dd43d282250f2629da54ac3750f4a0a1c474cb8f11d129de2cf82e708b10dd61ba828708e61e9428d8cc3152a330c53b4cb9820a2a5654a802a94ef29dc015471d99ee341c1b74375850e1e941ba847317fe1c7423987c297ff29cc22a471d8f4a089438e8cf886eb0c6465c8cf90056114454a83ef06ea00745ff4d07803a073a67cc22515562ffa679cc65178b02e400747a5850e1e942938bc519f233cc3e18d0591ce33942284cf98052087410b8a211706116400782dd01620da467c4d0380560f9c5c14c2398461fa266fc8a519be19524edc24713b534065a2884504720bec2c28b9a99ff227c41b8899141a20325bdc84516f61fea67bc3bb06aa0dba5e2ccf30f4a146c5e28291068a00a45108cf70d26116406780bb049a2e8a67ecab30ca933ee424882104720b4a67cc1fd003d33de3d28577178a33dc6798345042e089401484a91976322a67bccf3178a0d140148cf5944211425e2c4bd178933ce0138a21197133c62f2884c99df2164676cb4510ad33ae43787f5085a22925e2cbc508aa114407e8a2119cf00a419f4bc58f4a146c143864b0c7a1154228804519c91e963d2828718ca02e4672845105ba1a4c172847319ce2f141a38b2f0052085c007835719d312a465d8b9d1915339e19887c299cb0d540074ce3993e0eb2670c24104e12f8e5f1881297e72fcc40e4cdf90720a6c4124cdd885e21fa66dc651083a1064015808306fe003a66cccd1081d335e42c8cd58bae215a669cc9f1625334664f8c64999f227c2eb8898997f0adc1374cbb87820fe23d2c7a518ca03f4539cc9f081d282e3228a0a8f4b1e9453947c3897600aa3d2c7a506320a1c1128337042e116422880b905ba0b9400786930f8532de454885a8f870d5c3e186290cae32f2650cc8319762a1c35087d50dce195465046578cae18f23d2c7a514e70c6465c8a73005532d65ac86928cef19dc339866f108d19de426867711411e9618c87a508b1327e01e8cb695232a444258677113d1e9601287a4884b21b42128886950f2a1c45347a586e60ddc00587a48f870f041bb47c1878218a232dc01b003a0c6a143c28708e600ac3e087c3196a196a3e1c4ff0a4e333a32dc7c1050e11cc015833718ca0b743498a2108a2126c12782c90662085c112800d063e0d8465f8c870cb6327c35c87c2993f15542be8c9e994f1e2c2884c9f9906322442f86a1193e1f543c58ca68cb7003432d87c2999305440fe47c38c520f041b8465b8cb6195c3e14cbf8f82319416e8693050e2884228847300560cdc10b8225001a0dc41e08cbe8f830a1c239802b0f8232d62848cc28f8300943e08009196a31923e0c287001a1f0466484ff0a4e333c01580b7020a115c510839f06dd333e1278221199b071c0984ccb867200aa664c00d06e5331e1508654993f2014445888d105e2d144e58a0c9907320c64f4cc592ea19cc4254cc3844a08742ce4cc1901e229441282a5101e226c45288c31071327e64f88a698db31b44374c9b9936229265fc629197b12a43694cbb8f0e1e3449a87bd0d42195445247c1801a0dbc00d83bb0f8232e608280fd08ad1f0600487c0996f033405d4ca98bca212a647cc8f114a32a44534cab926a2d12143ccab050e009c0048ae1196b02ec066840e932308e44c84cb38c7a04c4325819099570a1c014802719560f941f389f315ea0d22658c09b013a034c0374caf89da14e2656c86909da219a608cc11100532ae14384bb004e114e006800908a602ec00d836e99531b044444c819902219264ec4c108ad0a1e014824f15c20b9c64e84ff0a4e15e42b581310c7a0a1c0c84ca7944a329628a8a85103e05044044c9d89763272651cab10ca9328644e888f1506228a64fc6670cde227a647cc9f191e228a64fc6bb0d7e221a64ec00d08a20e641b84b5f98be2d7a64dc89d111e225c4518b4512fa2a1264cc88d0bae222a64bc8a518df)))) (q (q (ReplayFast.packedGroup 6 0x126c25484bb191e0e1c2e685e519e2212442387fb108a204c15285d71ab5173600d86510482196c20f80831a59115e120865115be1732229c36f003633dc328845308ae2f74502842105260e1c014818c9aef175c4dd89b90d3a08341eb80ef0b0d0a2e1458091052535d61f583869ae735c4668ccd1162535c65be87d080830104007493392662dea6b1c84b108211a441e471d8b2e1c72611c10301f6115a38ec02714422b5a2cbc597008a146c611871c8b2f35c4022851b0e3a0db42b585790a4e165c4e38d628b2f00940c88ad716860e1c2cb8d63016a03ec00781310c72107a611cb43125e103c611802a9ae3011428d8a9b174513762578455138e03cc305860d09b91c76022851b19ee1c742cd85a10bd62b5c0e44d6f85f622e44084d6d80ca103a6b5c06518712d0e1d28b429a7308fc14f8d389ad30904155826c9acf033c5024d63897e11526a7c4a915e933d61d284ab08a10b0e00982c30351082616a82d3041206e266cc66d1a9d334e66984c308aa0a0c66c80fb0f4a009c1c3893099b3130c0138cf49643130c0138b2108aa0eec51085e9138d334e6b18cd9095a334c22a4c5d805602bc62e801e99b3358c66c88bd19760114293851b0bd216746b48d6708aa1a946314d678bd232846b28d67153d35a666c85e9050628fa66cccd91ac5025616080949acf31740154d65815e003a6b1c4bd1a15051661f814491eb23d432a4d6189521142611cd5f073e32842ce81bf1845357e2cd821f0b4135764228a7f1061356e6628a009ab3052c0984c5d8bfe06fc2ce47a58c8e3172285c50b18ca1e942074d5783da09ca6aaca1b151a354e51e87d49aa3323c2f24d4f85f60b526a3c41f1a8b00ec0074d39864a230a650c50903921672022cd03008a34ec1dd837314eb2f9c20749c7815602d453a801e808b271c0224c4b97ba106a611c01f00bf017c0074be788a21e9422c49c78f2615fc2f389c694eb2abc007491992322f9a4d4c28b001e060c015497d98da22921d6cc65075a1e9607f8c9e808b01143d28be30f260dc41b9845900362a2401e83ac808b2a542548044905f2124447889d114620d42d38a7f12fa2a02173cca10caa2a0c3db8789105d011654a82e70506323c1b085550f260dc41b98af100360f1c6008a8917ba03fc01e804514ea15cc25d802b1896308c4d44c4b8ca2312a53ac009003a058453a865b04e5306660c87d09a6b17944248c9b885e2102541c84b064a20da417c82f064a2a0a543c8931142229c54388b314292ffe4258899113e20dc552c5d711712a0e5418842905f2a944174a839506211a552c833154a2a025f1c4510a160c6228ac843108e2f8c2738514952b1e4c1b883c708a126a64248835064a326a3d2c47f1351142e2288bff004e2882173c28305ce1e4c1b883730afe006c1e083c7180222ec5908451017600ac2fb82310c521a9428542e78c8e17bc3c9837106e61ac435b801b003a300430f84c3098202ec50280090056074c11385410c790a1e42a8285942a2162141c2e70aee0a1c3d28c1f05060b9c69a83571a9e2a541a984751a0e15f410b8d390cae2cb41424d3d89560fc269ac2e7050e0f1c3074d078f86299a596c2431a69183e2bb837085cf341c1418d4f152a351c29382870c1e1d241868b2d00560d4c1aa84bb05cd2cb610e821703f929de434842d0fdd183e6a385270506341c6a78a9506a60d5414383c7165a11ec00f8a7705cf116c17382dd03fa18843074b2d9a8e0a1c1e382831a0e0d541a98d4f152a0dac69e800d0932006405880dd1a8a0cc41248b2c9a7b0cdc69e802b07c20fd422d80d10931353e1ab83550b42330c45882e708b634260828d089a9b193420c4d479a0e0d5c1aa8283050e1e9460f8d411a8d352e217882c9a9320bc14d881a9a8f0a1c3d28d0705060d4c23a847f152a33e41ab8b971a8b1b4c69c83469a8709241664d41838a1682307cc2d03fa310c3078d3f87e200aa69ec337067200ac26085f507e134ee2bc8370952b041454a4d298c9a345e46b863c9a1f093c0074c7d912a202463e8832998320e441282371981341e1438d2908fe0a0c687856b0a3611d468386d31a722c265cb8d1716120d1a69cc0291976310a69bc6eb083534d612781629a6718ec2848d1a9a2f345c1a38101020a106a68bc3330f862bd2683cd070af2345a698c4bd19f224244f74cb99972217268bc283066a0a1c69483391a0e005423a84810222102c1e385270d5a0b0404f87d09a0f0a1c1e38ce9962a33e265cc85b0d82214a356c2431a0d15be080802a85b31d2418685d0850b0b8c16c81fc85070a1c674851b050a330c2b78577050515be0068cb906e90d26082802a85070a1c1428ce90a36330c6948475050604143e142838d5a0a14674851b1986149c14389ad081611fc1418d170692040407b8d310ade0e1c20d4d31802a025c3e84283850615e453acc8f0bca20ea141ca0305063382356c28519d2146c1438a7508921ab42cd4d219092279c4104d19853e230a53ac28519d2146c66182870c9218f41ba89ad183e1074080804314ea003a1bac00b074e0dd253bc4ab09a61344621802a850b3464674828506a6146c53b4d1188f6007a142cd1119d2146c68c8d210ada190c25d863d070e0a1420f4d219a320a1c694847508fe34846884d2f885e) (q (ReplayFast.packedGroup 6 0x90c14183610aaa15fc25d802b04621f0417582f516e228841b38b0b08522194459886c834312a40b3835508b22b5c1ab81c700de320c24d800d05060d842aa857f15e2068417a8c1b144212ec0158cbb046218a42ea8bcd0d3a28043e9829512a606a400986a506ce1094585868511663202352c2f506c20ddc5678a46834315540378af10afe320c058849b06ae0a0c0d0801f078212ec5cb802b04621a9431441a1893608cc54e802b037a0bac0fe824903412a761f083ef0c51291e6118a21190632dc66b8a008f8306f410f87c1003d06862aa81a1044e1a962ea885b196e2802037cc830162126c00585550a4e0dac2bc8369002a007c25d802b037a08bc0fe8b7105be01bc50e84a9197603e43148417012e17546758d3910b5071e56b8b431abe00aa0b3c1670d4a059c67081c6943b146c31e444f8c7e1b1c51941c7889e011418c8167038e125422c80b114f2183a0e3c44f008a0a0c0e38d051aa6093c61341c7892a2b5c0c2824f038d281e4418889182227fa227c167089e1a9622883bb0c1d113e1418045089e1a92481c2e90b411a960b38577008a1e4c0c2417796be12b465c4167850601140bb86a502ce113e5ba844f0cb1231e31d844f140d059e0b38d3b077606120b3c1670afe149c28d86a502ee01141418903118e093c0e68a4b0261231e463844f11aa0bb2463cb8315ae231a481c51b0d4a05dc022828312060eec2278cf70cb22354481844f05e6071450e801e9207116417085a08f8732840074659849e1962352c451077634ec3528177008a23340e28455016e11441d282830f860bac4c78b2d1a191f0e473890303ee003c2848a37153a00aa397c5e916d51a960228177119a071428d859d0a4e34340bb804508a20e9422a80b7119a071428d859d179a149c47389030e5e003a1b9c2350c5105de52386a5008a0a0c5ce849508b22b5c5908a9f06e61a4c55c82e10c16187c3e18177044d2c860228b9d092a2b5c523824f0506071c54f8d3b003a0c640228b9d092a2c8422c4c239126228445988a6973b1a9454a49ad90aa322445989ac838f0bac0e387c2953f1a940b3857e94ef1ae43464a21913a228c459888e8d4b059c02283190aaa146c2938a470012093c2bc80150d4a2884346848f0d261ae4186830f153e354c07c8cf700de116456b82e1026205a425d849b049e2e74160809f19d6325465187bd11e2215c4dc8a769443059c28d8527148e15e435280451442125456b824f1ac212ec65d86d318452c86058831c9443093c2288d5314421cbc0148cf28d4b0114127863d164232cc26084ad0d4a356e65d8c229967093c2288d53144207040148cb29aa7114422a83bb0162007a69ccab3140133ce5cb8190948f33cc02241859706003a0b3c56b008a2a543c98ad7063215cc5c1800f06e200740b38184935b2274446881f101220cc0a087988e3b0fac1f78552830b12ec12785050e3a0614015472f838204c232cc1cd05e50c66022828304860c6432c83c70816307c5b88a470d5919664d685710632103c0308b7d008a26b432c824305061e4c1b88a951802190c25d83870e5e1bac20f46598486146c293836d0c7a19645b94ce590aa33362d38858991b0db435649ad86322df43e88319008a0a0c20789ad0f2635824d6c06100d2090c1b68b71003e0bac0e0800e863326b418c837291672a1445989b6984700ac38e8a9d042a18a25cec02b03061c724d4cbad0de10c6602282430a362e7418c472f8e5e0abc61189a88633011418c851b1a511c76666802a8633149c28d804505060c645c1830b048615e41b7801d07821c7469c8d5308a212ec6468605153a003a646c6d318c632343148ce5001d354e5c18b75001d34e602282830632358269ac8f11419339610a81308633090c1dd831916e2149c17589e50d5a02e42a881c119c93386366868c808b01146708b1f0c1e0f1c3c98a749a171e4c5f34ce39a8a2de2670cb1f06e5334e1c3841e824b09041578ce10c7a04943b74b1f8aee01121d6c63f0d922c7a022c3ad008a11fc4d64045808a15ac1d6871d19a6323c23a89ac99a71c741d680450a4e15542bc89ad0816216c23a848108ba334c2f2809910961edc4a989b499a711745b0827304e20bd414a86550f6e254c42e8cd192ea1a1204cc6550fa20a5465b807f090a03e404c49b592ea173238ec2830b2d173622986848b2f192467c8a3f07da0e1a229cd2310750eb6022856b10b6334c2cb804508a61a3434986b90aaa0eb42e6836d18ca0c440678bdd0af22acc67886771266179432a8847108a1ef42eb88f1140226ec24d83791369173633b86b90a36155467b857918de11642288ad70936359c5d18ade875b165c22985cd18ca0eb42288a21004e338a2e6ccf71ac1114e66980450aaa165c38e856b0af2114c2e68cd1191e2bc46858d2c97ff33fc4e58bfe9a1733446478d71126717944998ca28b9b114c02285790ad6165c669855519ee358464785cd1a1634b6424889d1016225c41a85d7141a272c45c4d0b8b9a33dc6b08c8f15222b7c24d845095bf2b7c4228831100e3574192829f1aa52b7e32d89ff085e304232dc847101234e441945cd914a31b4685445399a601142b585790e3a165c293828308a633446478d3519a6165c022856b0af20a0c293871d1ae6114e2aa836f08a6) (ReplayFast.packedGroup 6 0x33f2092c31f0c6e2e5c6608515001e0d7c1bc8d13024a2fcc1428cd518f90a1644b89bb1139049628a8cc119221f5442c86e71376195444b406f805602dc22d406d80da01bc1e38b15008a04946a6406d8ad6011603783c7008a01b41bb4283951a217a04ac015012908be214886c82cf175c49b406d80da2c7c1aa812500de0d4c22d80d1189501b6022812500de0f1c14185770af201b467b836f168200341a9864b16d2059c0c780d1016e00ac00f85f7045e29b2036c527008a049403783c719ee0dbc005835308b6034405b801f00da0f0418685d10c3a182c1428c2c80db149c3568b7300da024420d43c196be011403783c719ee04941b7845b01a2126428d801f1a820d4c0068579050615545cb818f0782175442b84570a2b23c43de8cfd10b5115e22b88a510162274506883488af216465784290ffe05c441543c188b602dc1e0845714da00aa22bc3f51a790f06310822f1a7d0116022812500de0f1c2bb8b1514cd0266356824303d60f02022c06f078e011404c8ce887e317a445841678bea1ad430e83f081330114141836b0b2d0116037847508fe307c2058481024a0f1c22e83610aaa059c58a84190c6e01141aa8d151a8215fc04c81570d5902666478a8710b602643db895310ba284c18c85a719b90c662178882850b06f469f4045824a01bc1e38167162a106431c863715ea11fc23a8c8f183e0a0c1b08555008a0c6469d82c916d202e4226800f1a82070417582f51359059e037847508fe307c09283c70506146c293857906d601145cb825308b602e405b81670c72003c0e0813103221b4c0148d5a84a711345bf8b690831059e0b382511439049603783c704a604942bb8376824b0494037847f08ea12f4285416383da1682092c25300de112c224849b078e117414183610aaa15dc2be85710c1e2c545c08377002a002c240840b183e11fc23a82850c8612fc6838aa90c7a357c0b18457024a021c07c89c488af320c28a8a8682c7320c1648a0b037a090c64482ef05ea215434288b302c61f2c4048833052e050431842858d8e0a12129c06f11b211e44be86bf00de094c1e3837700de236423c8253160a25f42b588d90af2149c54e828300de112c3a48a75120219dc23c82530936155422b897d04a631b2480c30d120125f603788d908f21d2426084c30d8a32ec01585f717e1236603783c704a60ddc25484bb19762a7425e8c8f14ea01bc1e382530932037406d844b09360a0c2aa85270af215ac46c8a7712f9236625e82ef0426087c64542e78852219a129c8d900de11d423f8a8906d62a741ab8353001a002c24d845d06c233e412982e7105f194450142e7991e1554578882f05ce2a7c2b98aa3053e352a54fca910a8a1f4c4a98a47850e34ba129c49b06c215545748c8f15e2094c417863d05ce19346a48c9b1a5e291c5f983d5103d291e17d829b116620ca46cc28300de112c60f89f90492090c1e38b6908ea11fc544836b153a0d4c24d83610aaa33e453a8c8f037a0bbc17a8a470da6236254eca8906ae01bc2248d5f14e92a260378283008a0f1c1b7844b183e2a2446a89f89513093c0e082f282cf343c50e406f82ce0d54037845094eb12ec503c4bf0055195e121863c850b18fc503406f82ce0d54142806f0016195a28ac5450bca1f543c58514940f1304261893f0d61195e2bb8a7506ee006c583428580de33840b3806f06aa2b5c54484a9050a142e68e885e850b01bc2bb850b02ce0d5456b8a8908b20d5c0e384a90ae215f424d835306c2190c20f8b9705921bac42782850486195c4d142858aaa21546418a251912215c6528a070f1a11a43e682848a17059c1aa845901620d9c00f835700de2b5c2be857706a6142a544c4c1089e00aa285c6431a0e18f411781bd02ef0b7c59681fc80df059c1aa845102ce0d54005806f02ee116456b8cb482ef05dc28548d986ae0d4c25d84bf197623640154a71885229c222bc5450faa1b9c67e8adf0caa0a5422b450b897a059c037835506ae071c22c800b15122a7400d850b06ed2a761b5852700160d5422c8ad716b22f9c24d85550ad615e46b08c9714ef2a4442d85450faa1b9c67e8d2715bd151666b869c80df01bc53b85448d7f216c42f86bf10a5151625e816706aa116403783570a8a1a4c16f8a6e91b317cc31482150aa515160b3835508b202c403788d906160d5c0e382830aaa15141b3857f153a0b7c2478b05153e194460c4a9f893631bc65b8a2116152a76349806e944319bc66a8a008a8b059c1aa84590162151403748d986d2151646c869280df05dc25e806e87832dc4175406f997a01ba0d0c17d044d058e40d88231166207a037c16706aa0d5c0e3845901622b5c1a98283034215cc037824302c62dc418383c10a8a17cc314821516a91f0641486a5853e1ff22a2c02b046a2a720b1c35705d6058c10987c082c7003435281d080df06842b9816706aa116456b8357038e01bc058828302c629e40d0816706aa2b5c22c80b106ae071c03785730506058c25d802b0be60b8416f801f03e615141134163801a058c1ab83531442007c1e08d43153e17cc3148213042a0bac31c8552953f003401581d103160bac31c871c94430d5c352822f0f8207f2352c02b153a07a41758639049204a438e41a182ce0d5422c8ad706ae071c03780b10342))) (q (q (ReplayFast.packedGroup 6 0x212443582fb0472082c3ca828506f2353a105c743041625a43f8432f88ba0cbc452884d114e203c41289e7054a27ea197c32f1132228c425889f101a208c0c382a513ea2d12197c45d065e225c44e8d211016208442487c5000632aa197c45704ee117454884370c3e1edc19787c68c3f248430f82a5154610a423a87fe8c3f204c6a8842908ea205a197c7b70f7a1ed4373895311e224d4668832f100e225440e88450a37000c680432f95220cbc409881f1aa2132c28a432f85f61fec42382a50bae145427685ad18ce2d1450084a1065d115e22e8457191e11d428d860f914a1496214886e8a37246428c8ab10a361aec3cd8899101a20dc5418abe8a33246444b889d1016208441a8849052e28340b88325142d115e22b884d114e20945808cde88af2ffc22b8ca3112e227441088351092175c17d86ec88af1edc3de87b512a623c449a8cd116f635bc17d8bf2889b12a45384253824a149428c85b70af21724129897e87e71edc3de895311e21a0467f42538aaa094c1f986ad16e6018c5cb82c487e7126c5af885b0c3e217a129c0b104a6090c695845484a71554129831f172e0fca20bcc1f08a90fce5af845684a702c422a80b104a6116a185c4ff09fa0c2c47f84c1001e02e422d8b7f19f10c2e31b84bd1681059e1d58b8282bf057c307812482bf01b429881670af204943b3830b02be093c1f98417089a02c463f82f2882f057c3b38417066e0b7447f8235193a17d41ee8628882f093c17980b108990fce127841707e50c2e2bc8767024a07dc0a98a890d4e23fc18546a7916622ea185c767097a0c2a1b9c4c111f1059e092806d0a620dcc0b3860f848627aa0b3c6cb0af21d9c0b3815f183e093c53d841798fe0baa0b3c5790ece07dc0a9816715121a9c35483370672003c31e802b05ca0e8422d437380da14c42bc8125082e05740aa837316e20f0c30786ab066e0ce411a802b0bea18a2355c12504860bcc22585978c922d021b9c2430b2e02c4225801f0c7a0f0c49b83370d560dca49bc2eb0d6a17dc0e844178af204943b38417126e057c60f8a7b07e7093c17882eb01620cdc47f801f046a17d41f98628926f15e43b3812503e207dc0a987a91512059c19b8339001e00ac2fa83a10c520f7c56641678ece059c225830a882f15e43b384ad0bd607c40fb830b066e0ce44b0802a86170bac31c8b40824b01b4092830b09f614c454382d9061f13ec2bc860b0ece167216cc2d90d190c2e092848f15e2216c092848f061e2a74185430f861e049424786bf0af2155420b849b0c3d23f619989368c3f2acc5108858882f13fc27e800f153a239a187c30f024a123c578430f90b615e403681250a622a1c3b3848f0d7e00542aa8a9f0012093c0a9811f0e921a34349861d0c16187c187801f079a0e6455c831f05ba115424d88fd1746105c160840d1962324c6634ab9849e0bcc1138aa9816e00aa54fc579024a01b42988a87091e057c0fb8693153b11fc5384a8984a22e1a543c30b02ba1d2253bcc1f08250e3622e838d08a127fe05c88e713f20bb422d8c1f0bd603741de849882cf1d9c0b3815e824b27fc09284bf09f627941a8802a93ff049427d89e506a215e4036802b016e29dc121853102ba055422a845b132a2fe460f839f074e2da424c800f020227fa53bc4fb06a227940158531016e13ec3b388c90b4229dc1cf88cd0ece29dc0af801f049e03741784a7783ee054c46a82f094db2334527cc1f0bd629c24ffc0db008d27962f68b1c93af330c52745eb88ee34421a8c3a50bd6166a092c351024a22942548aee910b1a742eb8b0a86a3049424d8c830af201b42aa84a9097612fc64788850c6204942548350910b221444b880b113a27fc0b48171106a09243288b9718162fdc49bc331005522164e283190bae34e2092c937024a2bc21e0c15d0d59049649b812500da0f04318c8ab0fa10f061e08937191e320c2bc85550c62225c405889d1042221441a84ed052e08dc0b88a0d13fe1e543cd849f09421c7c3a98baf04f200dc19586ff0e1e10c403a4631926e323c2bc85550c62271621788808c630f0465187bd11e210bc31843c1972e13f427f83c1135b19446208c0a931b27e460f497d8df61cec1164937824a01b4480c4750819236609b823b02da0472092c125160a049453848b38742003a419c3a100551ea600e8bde8c63200c4418a0d1059183e3d48c628b2f2794178821d03a104965af81248a371aec67f45159aee2d12092c12511ce01b46b0845501621454121851b181618f228dc6370a6205740aa801f0736003a28ac12508aa02c46b08b7f0af201b42aa84190c6e18e432885310ece1134175831f08af216c6608cb70caa1ed449a8cee889b07dc18e412596be04941bbc86d0852228a092c55500da15e423b847b003e04941bb8b710486057431e827309fa13fc6a2842107832dfc4c6800e86ef1554036857908ee11ec00f812508ba10641bc8b7f06ee1f5442c83c1063e33b442f43c1837a320c1bc83770f961a1417a885908b602e4175863b049e0924298800f031e14540f8837f00de089c2ea83c113ae226a1e0c9bb10ad06f622d80b9038206f4007837f00dd0dde3cb86e719fa0a14452416783ee0bba092c6370c7214c40a9815d0ece07dc17882eb0172113418f81251132227c45188a702ce) (ReplayFast.packedGroup 6 0x1476017857e8a37307c466451983863322253c069081d11c648d800e840b00f41394203840a242c101820d032d11be0b785e3174910b61db8510879b16ec1cf847707990fce4a987890b6230841da8a1287ab11e43678b9887a30e7c1e6438d860611c21bec55506c22744022434d83d62ed2188c3d306990326337869d0fa61e7c4a987d50f160f545c28a85136e16341da81e301920f443b2834c861f1e244a98b9e821f03cc065810e85f3185c036840c853f17ac26b427986f22902129c141170908ae3cf8953142a0e342c6420b885220f2092c429109d00be09288a5005e06d45774125805e04940da86be839f12bc22a4125805e115c2e38125041608ac27d853102ba05543a481cf0b7e0e7c188422b90b600bc2e38125041606d42bc84570aaa0fcc41d89c50cb6175c6aa87e10d4a0cba105c02f036a171c092857908ae1554115820b0cee1794424884510261fec4238841156633f42eb84ed0f6e1ef43da8a010e8623c424d84a1093e26ec4bd8c67116a0de41bd86511882302c36c8531047a04cc37a803304bd08ae2e384fb0a620c3c34685d103ee1d22105c9330a3106d62e3847905f1061e27e84ff0293020c007407780ee003a09ac4a9015d0476068845a815f194457a8485083a2dfc3e8845108b611ec5ee405d8caa10bc214805d081a11d403ac819053620b202ec817053620aa017c25308ae15542bc807509f616dc017884d101e0474298813302ba05540e7839f074e007c5b0800f015e0174023882f00e2229444d8839047e05c414f80790e5600443fa411d914e21342bc85b709f6115c412823905f614c4452880f104a0a942aa813304b61d0c3db8b5f0ca900be03a85b709f615e412984570aaa00bc298813302ba05540e7839f074e007c08e880b1092003c12380af00ba011c4178071112e20d411f817100f21fc4008829d0e55047622b802f00ea16dc27d853102ba094c0aa8579105e15540e7839f003e061c08e84290ffd047608e829f105104760e7839f003e0e9c0a48133023a2a3409a418780d229da0a4cc8f0bd612a40078137815e115209ac1cf073e007c1d38cc5147a1f54350849b1aca293c22a411d909621143fd800f104e09e412380af00ba05c449080470f7a1ba403c819900221f8a017c25300ea16dc27d857908ae1554017811d0ca213ec298863d0ece048c12688c9001d04764248d510996208411c88a305f6202c44b8cc506a210dc41a8171064a0a5c556874d0ea21d3c3a1870311e21f54491825d19f60b4409b8031036216742ea892f0a7a1a8c070837d06f6129c36f877a805f094c03a85b709f60d442bc84570aaa2d7c01740e985f608e4168402f805e212c40688231952061c152820b118100be0178651198a13ec0748d51095225a409a811d0baa166c1d38b7f1882108404287c2826b1fdc3ee82fb04720a9c47a842d00922c4c3ff411d826a24843da8935023a1a7a09ac2a505521f7a08ec003086a1f7a074cc9b12d210d43f1402f998a328c3da893501d200bc42240e989f603a434f88b90ff2000c408402f92322ac465187b70e861ed445f87bd11e213ec3fd8813104e05c4461827d065600bc074c5d50f0900be500853912f614f42c184ef0db200bc477825e80eb2d7c07482530af215540a488a5109a01d42bc846f055a08aa03ac89b114213b440788a7114a20e411f829f02e2230c32a832306421edc3de87b516721ba447888bf195e2ff413e85d906f600dc63580230dfe1b6439f870f036a047409a8075045a1f6a0a4c0e904a615e42aa814911462ffc23782ad0761052607482530af2115c286855507e60522237c2410ca2280c27e84ff0a3a338c62c43f38ca2280c27e84ff001e020c63441499a5a052449087e1065e0a7c55184290ffe0dde23a8b7c865f10a462342798ff60a7c413414984aa2a4421b87b70f7a1ed437389530e0623c449a88bf16f60ddc28d8895106208fc14f832501da22e413c89410ee205ac3908149065e1614529432f912a1ed449a8831117208fc1bb829f117e03b43b8873b0bbe1edc3818953064a25043de86e905fe08b419786ef15420fcc23787ed08ba2df4433451b8cb6175c27689bb168a1a74633837d06521456372877f085e129a22bc52300890dde4038809154a1fe2197c895106216b411f80ed11721dc437740e984a615e42aa8b5f01d108ae21a87f4841710d44b487f281d310dc074889b114a213467888a71142203c412823905f6132c15288f50caa1edc4a987431672279c5cd822b080a295c1db84cc81d32a4421b80e91132228c44f880d104632a415284cb06ee1952074c20b152203a444b889d1016208442480031aa20bec5a284a90fa6115438180a119f503a65488437065e03a4409881f103a1fdc6a884cb06ee248415489690fbd0dde3de87b511e224d428a40e9865e03a449082a5054e2a8c4b487dc81d30cbc54884370f6e1ef43da86e712a61d0c38188f1126a115c6a889e71736132c1db837701d2145440440e985f6000c11582a512161a844b28a5701d1115e3de88f1108a1fec42382a50bae26ec500837909362bd2197cca30f6e1ef43da86e712a623c449a8b7b065e207c40e8811141a1fda197c32f06ef201c28d8894865f196c2eb8d011172000c3fc420b88ae0cbc64784750c1e0ddc35d880b1042)) (q (ReplayFast.packedGroup 6 0x1ed44a988bf10b209ec1e7ca1510a909ee0178649106e208c11b827b00e210721e6c8fb0c960cfe01380290bea0cfc35a42f985f20df60178cf9097a19241bbcbdb08390d8e19e802a865f19245a08d31097a04044f442f9805e12f40178363005e0be430b806d0d9618c217cc02f0d8a185c03686cb038601d43db8953065e103421282871ac6320466682f8865f254c22e8a4680eb155403a43178c962f4217ccd231675070e01785e905f2070a142c37708a9070e01785e9058600bc25e832f0c3a0a14036802f0bd2070c5c7845507a20df20e1c02f0d8a21742aa802f062e1b2c197845d00ea1edc4a9842f03850df64e38377993e104a197c02f050a12f42f4851b16da07142cf872f074a332a0f6c1ed065d071e28383a7038d0d8e3658a70865f1d2446741ed803217a431b8c0903da234218bc285062e29a424084a6862f0a14036810a85f3185c161c4bd13dd0a161428a70853f01e40074291801e01e420e4285805e091e36585e9095a27ba117c673157907be0f7851a8457303460f4131839a04c2109c5090261035606980d504dd082e50f868c840f00cc02a41c18c520f3c2cf404586f225da017c045005e0704437820715e1070621488a482a307040a88c2c83b305a46384135842618a202ec21d05d9011602286bf0952011435f813500ba011435c81d90d1a186414f41d98d72173c34641d594d217b4555405d808a017409acb5f0089017623c86be808b216c017805d008a04d40ea84a919b9075624d8a2503aa19dc226847f03b215120eac44d08fe0be45b24135808a04d4105805d03aa00bc022813517c61032105ca710d9e0d0a0eac045005e04d40ea892b08a1075653886cf16c906963378a4480bb017442d413588f22a72064c30d038a350431d82f080bb01142dc806d07aa16145384045805e155421b805d008a0324447828511450326022805d005e04d41038cdd005e081c4e28555005e320c1038d2f086e06943ea87970632175c06489ba834b1a742eb8318826b177c641822f05ce22143e98a71161612a42eb822a808b216c0d2802f008a081c66e4045834a011409a87d50fa61e2c4a9842f0416221c44084e506fa07545de81c2841700bc103413583fa0114662805d0269081e23a8d610f26240209ac1351515011602281fd885e214a022c1a5005e11d420680450f262a4c53441d98faa1e2c1be840c83ab1e2c1be810a834b049442d413788d616c4509405d80ba216a05acba5041a1a7a040c5bd0b7d017624d802f0aaa10dc040812500ba222c44680b50caa10bc21a887f026e1faa05ac7bd0f6a23c449a89b913762d1410683d701de145202ec1250102320c0178a25093614740ca8555086e017444c889f199e02d432a842f086a221c3f9813786ee121465b40b58f6e1ef43da87890f3e23c449a89b913762d1410683d70b060dec07786ff0e6a1d2c3938591023205cc19282070b560764289405d824a020401780b500ba307c20680450792174a02ec02f144a126c00e801900ba01145ad8b1506fa1e4c2d2800d0f1a1f34509845d1a0a345202ec5550936042c206847500ba1f42085c9010c6102d62aa80b4819b16cc17e8a52816b1edc42c89530f12100c24d822b0bba0d8a02ec48500b902060408a690b7a186430b849b005e02d460f841708a203343c98412816b126c14f8a7081030204036849b016a307c20b8451073e154420940f38f021bba05ac08114e201b424d83cd0bd6007c09b849b0bd62e3c03683cd003e003c0d2850906a232840858c2a815f0d9442740818586126c017808119ba02d42ef40818586126c04080b51a5e0204036840d09360b0c04080b503aa33142aa845d01e601d43db87bd0f6a254c478893519a2284c2d881c3093e128405789e705fe26a440e41c39082279c40c40af90261a9c42240758caa02bc217807481e702d40368630816b007423a8945171e1374539408194e20204161851d01e6006424d81c308aa114467a8bdd016a00ac5bf8c25037e167431b84208387126c5c78233062e003c0a581c303f903ce24d8b8f01e6003c55781a58c16183426b40f382ae08cc22a8cf5007a02d40158c25037e167462c8d1f034a0a44113408180da0b0c2aa845d010208bc07987cb0dce04d402e40f388ba26d2040c06d058614740ab80810f8a24d41058c7b026a0cbc45c85d5155e03cc102c507074e07ba079c00f16c201645df40818a3a0b0c662822f02ae08cc00c849b18c202040fe8507074e06fc1a889ab08b62a5c015860d01e6137a040c1570466331424d8c6103fa070c0df800f040a116c1d28b7f0056020420d4205848e0812161c49b058616f453642c3893600bc16186a519ba146c00e860f08ea13744738cf50ba11a9601782c30bbf10a443242c38a3a049435289c50936146c2df81c50bbe126c28d85bf0466071400e860f001e02e412889ff1512116c0fb83a50da60fe43148c43184a187c199805b03260b0a353ca6113511a9624d860f08ea251467a88e7016e17462e8800e8cb70c7c179461f84a227fc5f6802a8c1f141c1d3835113ca01ba2efc5090296093c55781310baa05a40bc8cb718e1174628489e500550f361fb83cc8b7f0c1c11981c502ae07f22c2c47f08190a1644b889d0bae199c064869d13960a1229cc509049e28da291c25113fd) (ReplayFast.packedGroup 6 0x26bc015439980de024c32085710a460e644d78a068733024c03784bf0c8215c429184df0932003c01583990ba5126632085710a46002c24c452387d60fbc2a44499986e06f210cc7fb05e5085610c82150a950e6610d821f0a9501be0498641124e01ba0bbc1c50b7a1672037c093093e01bc28285010b5202e4473810b08b61ea401483990931042e05c810b11cd01be0498571134e024c320857102ee093c24f806f0a46137a2a7ca7b08a90e0600d8a7882ef024c2b886410a9e17c40bb854908b60e045e2454f893e01bc04986410ae2137c08080b70a46116c128800f06b2252224cc49903a2037454443bf87d20f941df410b821626fa291c0930bd6187a26fc1bd12de24242a5406f812615c424f85230b52269c2d5849f0a46024c2b8864109be003c30c854f06b201bc22d85f30162152c24c821507960f0c313461988a2115405b81bd06b2003a26fc52309be29a400780b1128d153e24f87a9012615c4320854f0a9217cc5e681d1016e17ac53d82ee8bd7090c48645ab849e321a26fc897169a00aa0dec54f179a15220bbc3e907ca1522087c54b07da153a049ca31095216ac32184a9083a299c368865d0cc20f445bf85770afa17ac22d81bd021e204c04984df07ea18643108b8b02ee18f2087c4a914ce2dfc22d86d1172e203c5c5810f07ea137a466c4ed0b1d230e02e8a891a1d174e12889808ab315642e9888a9183199c350899d14a522ee33389e0916708d40f481f305d522b65b48454914b14bc0fc852a912f1fc405b85230cb2003a3f8c025004e1fc2442c2bd14f9145628a88669023190c03f82b510221dd2435c643127521a62be8bb890cb13fc5e5405d80ba0bc2424c62d0c46086411a405980b2003a1fec3fd10a520f61278af89073190c41ac2b3174d1f9e4298423884610c43f34813883210745bf8812906325fc295482b8ef220ea413c1d105dd208e22d8be508a9208642b87fd10b205c464248138dd6116a408c96f051d203e32184f300fe2e5c25d8b8b083d03060608684901b13ec12181550261202e00c815d12291ffe1218b7116e609bc0ae8063003d1fee4fc81d08ff3130c3fac3390d651fc61d3806e8fc70e9c2d1449f8d9a127c5b247dd8c8a09241468bd505251f6e350869d063e175429c461f804a02dc22a845b077a29ec3d4849905e2036c30f87db075600340e847db874e073400747d18cda19cc45347cd8ce608fc55a47c789f62c0a390c63f06761c823e1c2b11891182e2be860a878b18ac1e286248e431b1c2fb86b08107002404143f38d760fca131c33b04c517162658c32860b041418240c98b8a032236cc5071a651a4615b8c54898f185c39043bf8c9e1b62161c5f9058614045a589730c921abc263802b043a168c66183bf12de2fec2a9448d8d9e265c2468690872719c41c9461f8172187a001c6970005020e126808284c7180c131478d8c9a313a182c02506091e162ab8bac8eff090c4af411d89820472237c55b08dd026600e80988ef7193c6284771801a315a3b2c4bd18091d2e2408d6c83ab00640ea474989e22362397c23919b10dd61ba8b8e8e5719b44c8472183f62ada387c64716691bb631b8c688db314144e046c989663132362c64717e91aae1528a588d4f062410743af8a122a62188c3af06211a9612a8cb68cdf194462046318c9e22b2205c40b16ed187634b8cc48c2f07ec4b641b58b6e06d2307c03104110f8e31683e307f11836479853c8247107427d85b70c7a14b40218123001d182e15e866487430554489411387421ada06fc0df01ee044a2f6c41d08321b245ed429985321f922efc55b1709177621587e48ba71584402442d801610b422d408381062de20c9c22103251746091863c8b7f07c40f982728b730e7c23b84508b57190c2c1c5830839165e3e58a528b0b002c043458388322dfc253451d9932224a28ac8690bae21ba1a1c47f06850df601786b906f90d461a886b4894f11445a9845a89070574298442d87d20eaa1e6c15b1a3d0e860138ce68177009c00583a10176116a1dac3b508590d4623a84dc85b30fb460341c399423174007415f8c961acc112836280eb03dc080809c805f216c0e1802f00ea0b6425e815e85b3171c16c415f805e070c03a8351005e0cbc30b815e86a317a42db8b6d036a0c2e476802a85b31b1416c415f8616057a0f6c5cb12fe02c420b41b589f60d4203ac02f097a070c22b802f00ea171c0da86c503da233c46883cd0e92120c0f981f707f214c4314863709fa17dc5a0802b07562baa03ac02f00ea165a085c3bd08b501d6017832f005e1b2c03a8a7081d319b407440758c1600bc36586170386115c2538a911a5e070c22b84dd08ba042c01786cb00ea25542e644dd88aa104c07e8c9e894f13ec661859d16ae14c224fc7490b9e2d9a08ec3a5093e047445e41ef874a07ba0a8c30702a107b636285e90b7207b4357449f94d20d4223cc649147d070e0e1885a88d70a943be41c3805e070c197444d866a192c618432f897a0cba0e1c02f097a070a225c5ab027d1096225898c838700bc30b806d0d96070c2068a7087ab19241e8c45105f32dfc20c427b8c9630d20e1c02f0d9629c430b806d0c1600bc36282f9038611f460f845d0afe00bc4768649147e30d418f827b1156055c53586ac84f7155465b86550f6e))))) (q (q (q (ReplayFast.packedGroup 6 0x26cc61b845e81ef0aec04f806715d9035615d824113ba1dd407b80d48b83255c32a41638c2e037428383c706aa058c00f45b986d6104c30b85308b2f103c208836d092d160e25f841880db190c04f806d11562df41e384968aa70dc42a7c3c7081d1526439859689bf006424b44dd94aa0aec4b5845a897b10c43f24283850620ea256c7b3003d11e642e8463109d11a61418aac885b00a411a43f18966135a1f2c2a31312009c1ec43bf93f22f5c176430b8616126c3dc807107ca26d422e840f00920efc4a783f087cb0f943e5430b8cce10b4024840f08ba0c2a22fc1030831116e3f2843110a510b630e8a8b0faa1d1442e83f19232205412e82fb10750f963a783be87bf01741a343dd82060f621e7ca1b10750efe4158828810f00ec04382a38c860a8c3dc4087810e009c081898914cd021e1ec8087081e002c2488370876b15f4035c6cd13a500ee321841100d600ec005825f8f7235d420f4109821221ec443845f10d9095e153823d0096097a0a1c789170a04ec0a1895309ce28544db83b504ae0c0c38f86f312ce13321bac0dd081d027e03482bb183a027a185ca8b133a26d216cc4b30bd9091e27c8a6e805f0b64123802e85b300bc2568375079e0c2c16c89ee86170dd41df802f095a298c185802a879f0dd401783cf1a62298a1eac5ad0b5e1bca1e8c64b066a1aca154c7fd05521f921e7c02f095a0ce405b87f9115a11dc22a43bf805e12b41ba8a63044a27ba1d5c6470c061aba1bac6cb005d070e27c8c5a805f12f40e1802f0986024a1a8c0b710450d0e2e58626867b13e42b58548865f05ec387430b820203f4037893085ef02a408a82d4850b049c0c5422b81520b520f5c1eb03a1042e120807b0215070e0e1802f160907be27c8bb6838700bc5384159922a056400f41b5852a312455941a188d217320c1c55d0ac6222a0a9c87f0d82224208ec5650ca901be037845a8227192c19d818304960a4a05dc231034102e630b8c14807f00fc007406f87ca0d64411402f897a02e4197802f0d720d0c2f486b50d5e18dc08e806f197216e41a8837508ea251454a8473017500be25e80b9005e11d44a288bd171e11441cf85e90d960c2c357863700de08ac05dc5b7038501be0bb851a805f12f405c806f065e17a4017811302a602ec27d85b7036a1f1c40585c107e2070c20b4153804e0c2c2408c1f08fa29a455783f90c4e07a40f981f11192276c00740bb8226054c037832f005e02e42f484bd0456120460f8a6903de2abc01483a50176003c2cf82f700c22d5c6ab411382a601bc197802f017217a425e828508f20dd4089838703de040449841138bd222f41d28481183e1d9453483df022507be05c84bd0bd211e40f7802a86172e3c2288455073e02ac53489c6850b13ec2db81b515c614b42ce862716ae08c43b3422b971e2a5414241ef86ea085c54a84dd090211f453485fa82a702e425e85e90a36054c0bb863711fe1ada0a9c5fd074a244411541138b3e07a4313410b855a0a3205cc06f065e12f405c86b90686192465c847507a102e625e806f017211d42288b7f0c92294205cc32f10b612f403786490b06054c12189eb022611f43248c1f097a01bc197802f021602e45c088ab1025054e32484bd00de160c19781130c9211f460f845d097a01bc017810b02a622a405c8319079e1f2c37381ed8caa15744e240b983da219405c800f09fa0dac4524153822611fc697410b866a054a05cc0b9021610b422d83dd0c4e07a40f98a8882a7092413d89f90bee17d4554412389fe054c296411380de12f41ea406f8c8e12f408987a500de0dd40f7856b024507be0898501023a12f43d2806f06ea191c54a81ef090229a466189c9005507be26e87a480df17e428084bd00de07bc1854113897a191c08984f90bde15ac23c89a70a9e137a089c4bd0bde11e408980250a9e15cc19e4113897a187c2f786210c8e044c2a985030755044e25e864700520e14089866f077d154e23c896f090212f432385530706208c50289ea8c43187c2f78479097a11443c984dc8c3f17bc25e864700de23b430f43ab8756107230fc02b070a10622a7c647004e153a19ec647004e03f419e882308b6003428183591649186627c860186d6219446a863c8bf70fe4313417f82fe2312253cc6508190eae25383ab1046006c5ee45bd84861ab418381eb05e1153e35b80fd1046116c1ac87c882271804089451f8c7e1b1c56344c38bde241a260c24b190d0efe5f08833077e003a197c6c7065d127e1248424875b18ec1af422b898217f41d281ef08b6141c5e240d78222034c06b406d96fa019c15d822b057622ac036866287331e4c2cf87930a3e168a197c32f13a50dce28f806c84cf17ec39c416783020acc5e78a2c8177116c22880d10175011e0498641008e059c26183390ff21e941d686c30b5602dc19c84c3004a086412184550a9e1ea44134167808e024c32086c7089e0dcc01540d581aa0442037c3370d89011e049806f0732140c2828501008e02dc082854a808f011c049839900de12ec2d4802b06621dea023c5eb093e024c2b883990a021414281863b00de19042d480b90ba600a42f9805d02ce011c2a6896f0b79011e20a804704ce198a0b3c38114f6059a2f5c96b0125174e1a382188b7b086c2e9454b804a003c12882188933) (q (ReplayFast.packedGroup 6 0x1164570802b08e6231a2c2c64314ce107c25a8584902315b456545b995a60efa200c27502ba1004208826f06d62d8213ac2710b7209d2307c0550002183a2dcc63b0b722d82185c4ff06151fd6282863c898319244f786b1066e2a9a25bc4b709811fb65d48b8d1a8d1f463218a67083e12d43e7c3d90b0a0dc4208473588ce1bca2b7c2250add148e39a873c813f027c159c7d30f2a0aca04fc78912a614443408361177901d64148645056a2b0c33186b90d8e1b442be8015013e01d442f80070a4501d656186b900ea2fa23d7c651096a2eea3d4cc0316f90dde25986490d960ddc4f944e193d60f961e38b8086270ab418943dd881e10341f282a307ba299a26ac6c7089e09fc26a43f780360fdc1e384e08f0b0ad4157803a8e1308dc0a0824d022116be2d781a5168a1c244dd475d88ce297a3a3c9630ea119062ad82370282096c3a3874111e222fc4e7869911c90eae363864107560f841a446af8d9628cc25b86ae8eaf043404e452380ea20ea03cc64d18ee106403e80790a4517ee1c183850c9a17ea04fc0671586027c3688aec81f71d5c07d80088eaf010407d800a8bc3261c2f08b308e8b0a6c11b80ec8e0b178449646f19446003a366c35508191a3e321868d8aee249233bc14905450c2e27e800e8343190c03588691276068418543118cee0c42345cbc9090a05f4587467987e61e143784677805e19da337c40f129a016a329c02f1611020e12580828a97194c00144918ce61ea20dac1b511510fc6059854a817b0924248406184820fc2007c061001d02b6056800e816702cc007405780ae003a02dc05b001d010e021800e807b00f4007402d805a003a005c00b0179002600480bc8cbf11e4428465d848219441f8807f067618b6553841c8353004c0d445c791ae26522d4c85107f6213a2bacaa70831135631f8a2689831fd4015447193e211c2249cc7310cd123e3e8897510950b663228adc81ab18fc16c408380fe0ad400a808301aa32c2246c071175d03de00a80f70b9910560338d2487af01fc151424d846e139414b855b15f504462ad81710e5a1d343ca87d3032e03b423783d712f901d6321807f056a092400a80748137124c18688dd15b501d6146809d013601d4032811080f301e42d440f785762df407b84d513c5092e32082b5090a22bc1c2824d020a092c31d8810849b1ebc20a424b915e0e14242810510222424125824d0e89105661b84150eb90ace0d289bb093606be1bc8a66835b17c42a641a1834220a20b2c5750566130400981ad035e07c40b24489805e217a234c3830f91069e0d3802f00d6320a0d3c06b034d0eae55d89710756332a0d3ca8f034e227a215c2f100ba0742211c221032110262f483fd896627ba14cc65d1652198213fc4c50bea27ba0d3c67510f5068614c8814815f12740d2408790ba25d442788530a160682035c0870d9a1d6c1fe86cd010e2b0c32280af00d615c40d3884f0cc209fc01d43fd8d9a021c56180af091e10242118862810f021c42780af815e12341fe80af0d9a1732057c4030d9a02bc56183c2871721d41fd886684ff0a8c13f87cf0c7a1a2c5c04087810e1b342e680ae810f1b340358571034e1c1404343899102078621887ec815f069c42a806b0ae2215c035857d071219ec1c588150ffa20a40b8829708d220ec0f08409015d0e2e40a806b0aaa15f43a888f10dd21d343c484e50ffa20a40b88bfd02820a5c0cc838b09ed082e3e7848904162bda204c6cd08121f3a1e9c027004a18121e1c7e50856213a188c83f108e19e443b41a78d9a15dc2e3831107a618dc32f868d0d1e03740f9801f078e0f0c40081a710910f4e2e385770d9a19ba188c6cd0aee2c9c2e386cd0aee18b44d889a4836f0f4c0db87370eae008c252831090270dac29842cd8a020b3218bcbd3062e28a401541c38706070a1d0c00d09fe0e821b4c369003d08d60f882348f0713e43c144b99362212225bc4b70971203e27d85b715a912e625c802a825b230c02e812d11a9094627d883d132a2b9412889048c3318645724551804e15423afc297046e27543af88e48edb090c17843498d5e1ac451983488c6b0f1c208449186622cca1bac06506e9102646d86cd09222d9212cc78b0eda18d448e8259081103f617882eb01fa0d1a3fdc2bd16551fe62be89d28f8f120404947ad89f2237c5b7852c8f53178c193869e8c3f13bc579414b8296187c6ac47a58a060e0c3bdcd4d096217e663b85f91a991d9e6018c3c8ecb01a438ec48b081d117e32684f9048e27c422f418b8056062c38e41f983f20582291c5230379117e22f87648e8b30dc5aa874512dd1d963268245186e107a1e4c3c9079610323a2c105083102ae05584588e73193c0c0857300a117c62f985f100551c3e587842080a3140402843f1855a1dd2042c3f1129612cc2458085167d1b1636584b30d691b0e1e380dd092d1ade21a87e4818b04ec0008b5104b6031456046b3805e2142108c69d04221a82337c68d0a560f1c4d246218b3e234c314835d07ea0ea22a8c029068d14f6206840f079215421ebc9870bc20f5c29e44458cea1eb21d9c44507661a0230fc1e903551876321845b057a2e9a2fec2a30821153e2a784108bf701f403c8499001d17e63268415020606f22f6c523037a040c63b45cd8c86268a22fc241048a) (ReplayFast.packedGroup 6 0x30a063c505091d030e36586af146617d425b40a9987201943b340a182fa021e5878cda80ab019c5e081571871013608f8bc88073003c207403386b218241a98542804325fc2e58d6a800706e442f81b9005a254c3368c5f00060654019838d0041000e02a89530cda0bec01681b918be1a143a182550b8a2acc0038003009900ce02a89530cda0bec01681b918be1a1422e87030e8608e40ca80210186295c1698295054e1a9418f87e5159e213a010c953005a06e462f8b9b0cda0bec34283b70066079438182390dc6045c38c871f00720ca4043802100020bda01cc9530cda0bec34280330e0603a439581150876008601989531736079433682fb0d0a0edc37b87370de61c8c37187190e0608e40a389b7041200e4054802101ce08ba026ca570cda08e4019895305f61a145cd83b7022e1c7c0f284cb0e86097420280870999000e01989530d762e6c0f2866d05f61a141db87030e8608e4235854b054a1cac12e8a570b6a000c202804c810f00cc4a98b9b03ca19b417d8685076e042439a4033837200b462f8032809b10ec26640338e8608e417d826114321c0c4a9866d17361a141db80c7009a143401980a10dc616d438c870d00aa0a9c38f858905a20b540738031010e02a2001c953173600b4381866d04721c7c001858901d102863a1823905f609844a9866d0d0a101c3a1823905f60984336870312a62e6c0ee82d5014200cc02685a50092286412a805505360a9c38f8ab309c620a442785790a5a14ac0a7836b1536346c03b87e480ab00b442d40338e8608e417d826112a619b434280c708ba2e6c0248a19005a1c0c202803301e607744a082d501ce10ec05487170e160152079c033080a031c22e83b700921b8c386805580aa0a9c4e6408b8292346a026c74304720bec13089530cda1a140638a19009a101401980f301160152079c9530cda0bec3428b9b076e06e438182390e0e1c3438986e30f0207744a0889305aa0ca421d80a8809b1d0c11c82fb04c2254c3368685018e2e6c1db8a19005a1c7c02682a70096223c58680f2809b19b411c871f12a62e6c67285810e860bec1308685018e0edc50c81b9005a1c0c12a804d111e224c2da8d4903ba2504559873905aa222c01884f109de1b7c37087190e1a1cdc08d8087966e0152026c9530cda0bec34280c717360edc38182390f021d6437186f70e321c3439b860f0412118c4a9866d071a0bec3428b9b0e0608e4202804d0e3e02a4073808682370c9c194811b0455021e074872b010e046a084c9530cda0bec342846717360edc38182390212071a117cb1b01d1071e08b871e837306e42fa8053038e15bc4a541c7982e014a0dcc0530d960ff20d8c5f5098a1ad2084c43b12ce04543974053805e00b44a9866d05f619ec029887910e21b04411868480a700b433d8cb912a60bec16487ab10a500b602988550cda06e44a9802d00a60bec3438ce503621ae431f81090586274c18b882910ae15f412687fc837308e417d8743021200b431f81b10d72117420788ad0cc106c6016805312a62e6c6728703021219b417d868508ba06c208bc1e5187e045a0d8c63f0d8e17a4358831f01d206c41cc840c805b00b442f4109805a217c0dc80530e06254c33682fb0cf6035431f81090d0e279c2d28ce50d72266c2f486b1063e041407481b10b3a167c28383e700560ea41dc8c42837300b424440538e86254c33682fb0cf608e4029857713a6198c35c829517361a14491825d0b4a117409980490a5a13e420780930da20422051c8e502e21832029c02d0c7e217a016c053005a1d0c17d82390da206e442a85770cca0a54491825d0266012405141b9805a1b443a1813b0ffa0c543be413b8da21fe2051c5770d1a18dc38e8914805b214c38189530cda0bec33d82390d7a29845cd86850b4a0edc22e802d0a1a028c09981e51002203c37b8725000e06540a38823022a13d463240a3805a15dc17d874314320a54521402d90aa254c35e82fb05921eac42889530d7a2e6c672866d05f61a1422e80530e8608e437e89530d7a2e6c2d2866d05f61a1422e81c70f0216041db8a6105921eac38182390276143c37b86e30e6e1c6410480a108aa126c05188290c8a2bf401680a900420ca40dc80e881470c943e680e900722c6c043c0210151014e029869712a619ec12a82c90bd6021a029c9530cda0bec33d80a30b52197c428884f0d0e014c1c584f910a9028e42880a3109e0fec11784e307170bec4a98b370d72118c42a895305f619b434385a50e8615dc2968133133e2862051c9530cda0bec33d88bd10ce21d4249838b0d0e014e2d385b10b661c0c3a1866d05f608e4117875909d2143c051820900a61cca45ec66d047213942d4871e915b0a5452648a98d821eaa08bc50f022d229623385c0912f09045e48b3d0ee921f64fd868090f7307c21289f90dd61ee22d7c157048209c42d6c91b001d0366682849508b102ae06e80d901560e9c68d41cf88ea02dc0e7448f80b610421ebc5ad0b5d011e43e8047091d092e033840081f3092c1eb89dd090a1ecc07c487780d6142a151c09105451f3e3218a67083e040c3e74873849a1e5241fc05b081d20ce47e82ea9057003c13743e5881e0f9420848278a061414007482390a2118442e44738c8a092448d864514162bf44748bc5017a))) (q (ReplayFast.packedGroup 6 0x6b2004c0cf0011096e5b8836d0a6209ac209425980b6003c1634251849220cc17d82f284470894684420d846e2972077c0ef041a161a0f9c95b0071075e27285e10cf1071e5878484833b1b2c088419985f60baa0b3c4f10db904c61278130829f2d8423840f988ca03e208bc24105990446324827f146903e633587730f960eca075c13d18b1038e2ff8aa6811b018c09e8914809716e4207804b0821013e01584c9083a0f64375840f08221b0c02e404b878e125c06888ea800f011c427864300961ff400386c7178e198442a82950282013c01b879112861df426a883a809f190c3638661052a2f1c42a88570bd21ac418f831702ce20a2003c04b005a19ec285885710be001c41d8015011a214407187fd0ac2011c42782550c86013c41e8829049203e41a140e3805a214c24e88570ffa1584023884f104220a407c84bc811b012c016867b0a16215c42f800710761ff42b08015008e213c12a8643009e20a4505808d10b20acc07c87890076094c1ab811710a9023612480270c8620f4612847312361f1c1a88c1e809f00b433d850b10ae217c003883b0cce1ff4023884f04aa0234071885504b60c0402740e38c8615dc128408d8ffa215c0b8829710be00b433d850b0c8621644108a0d09361e6c20e87530919013e14b870880971874016c14f01aa217c42b80930cce190c34786d11252215456287fd0ab20504008804b005a216401b85d70f0e24d448f86a304f226ea016c6430da2198414a814109ca2b0c34780d510be199c12a87690222214441d802d04721df439687950e820664382846f0eaa1bd40b688b70e55012e32186d10cc20a5449487fd0d1e21540a080d510be0954027804b0d32175c2a488590222114a027c6d112521ff456280110c86198414a868f10aa050427280d510be095467285b3022220ec016832706521cb43ca819d0e0a25f2025c6d112521ff456280110c86198414a868f10aa0504272827701aa217c333825513aa1e1c3c78791123e1e74388873112861c144bd853708de06743be804f06f20dec380883b14a203ac071811110a2023442c804b0b1a233436a838f03ae1bba0a7c0d510be215c0498667105204ec3fe82970d1e21542ac825b06021c2433e875f0d32071a088c6430492246c08886d11586282c0a784870916300c5c08a69038a104456982f305e20ccc0f98c250c41044623a8901162611cc6854093909e011e11180470c86044435c8258808f0af451780d502221ae433d8403008e0e34049855910a20fec2ee8089102a21543fe885709ca050448e87870dea08dc56c438d92d628ba15ec38d057a17721c6c1110d72262a1b2c41f083a12c45c542998396196a088c111145e190c36882599346177204ec59d13be18a203dc10d00f60272088c5dd022228bc3688ac2822328bc32186d1053228bc3688815044619ec20180d5008e217c4b5860b0126156442b885510a213941fd846302221a143e5836504b10e2e32186d10531088e2bb8643124a28ba0c8c18f0322108c111853886ff08fc396844510b10df6363895885ef1b1c17b83d08423127449a86f90d4208445e1844101ce1c02088c4e5060220a43fe8237052e050438f811086c701ac42e41db82f2076a1a8ca69038a2f142cf80bd074a00aa1a1c03b123619da0e3c4e510e6273a026c067082a01343b74167846e071c472403389f2059c3d8863100662a6a19dc3cd16f10a1610d8284862b047c0c64245848a2e4a189c5ab0c8613e42b6861885f7033c07d42a586fe28e20f3c2a5028224f40f340cb812e032c68d425b89ca050411b829704b61d8c32087430b66044209bc6bd026d0bde19a8721089a040c07f87dc85b30eb446b42d7853a239216ac6d10eb50b4e54d814916f1092e15d824a85a30b441b5878485a31e1416c86768587007426f4275848a1fd2131c241062504a615b8c52821f00a431e8129021d098603382b702b609d2126c84907c610b41fc410586da04120f8c019068607c448a422f80ce0ab4200422b86760d8a109c0690616120c00f41e5934e17c421f802a839f040c4d94161801a058209ec4fd09fe0162082c5c90a65036609e83010f3101be5b8805c804f009405b8027001a084c06c824304320414080806f083503661098027001a02dc0e7847f15ae115406c839b03ca236c2e78692839f084c05b8025039e07ee53a806f14cd073e0178213039e009c00680b7004a1b4c53a841700de160c31c864d07a60df40fd82f114ca07a431241fb842600bc0e780b7004a29d403785830c9a0df41e984170da607cc0fd86248427009c3f883a70a0e2b5c60f81c51a8207ec58c420981221042055c56510f9009e05b8027082e235c4fc80ab0c6e00946948652815702dc01388d7082e27244fc4027804e235c0828103084a02ac56b402791ae009c1a88105084a02dc25340ab816e0bb44fc839f0cb202ac00f41e5801a009460f81d115ae104c58c839b11b62f5a0eec8650b8e0fc20edc1cd0425071e126874c8373158c2b48804829f10341fb8370806f215c42a87fd0bbe216201ac0fb083d008e381823f117229fc192877914ba03b41ed869b004600dc01a87370e3e28ac16b81db0b15051e327848504c603ca08dcb230a75045e4328676822b13fc27e848e821314bc1a9891281e72a9c3c640e98c8e) (q (ReplayFast.packedGroup 6 0x24204cc643076a15ec49285968107013c14f8d450026103c208854f006a235c013801b0096190c22b8a0f10f607ec31e85bd0326085c29081ab057d013e01380418c86097a01ac027006a00f402085fc806b190c4324027804e169401a84f90076190c3008810806b006c0138ce506c5009e013803b09ba013c189402792d600d443b808310a2190c2b886630096013c2b887610096013c26e82bf0076009c321801b0ae200d42d58099005601ac46b8bc5025a123c486838117010266014810f0c76140c5e285d28123190c50840838036069c26e806b10ba020c34087cb0f16013c42c88550ffa20542b38252810701ac42e896b00bf1184429404f92d6187201dc84f008e0d8a01ac6430ae217bc26186c7089e0d241d581f50a3e18ac1f581a30a99006e035885d008e213c01d804f0096190c41e8083006a006c056809880371ecc00c801b0c86141c1b5835506a61f3c6af841f08321d2c0328c390aea01f41f784c8806b020c321883d0076013c01a801f0a9e017c048809991ae165468b40918c8620f40418035003e153c02f803b0baa246c2838367073a090c20682d9054a23846af8c0117521b5c6018379070600ac428885d00fa19ac3dc849b01c6217c43b869d10d21f542ac879710aa25e442b405f807a246c283839d120500d60418643107a013c0e28035081a103c04c863b11ae0d546a040358c86013c0418035061a071400e804b00be27e431d88d71a8223240b18359092e107c20c85850412134c330405f8c86013c0418035061a0c1c0e2801d107a012c16f891b132a024402f4035838a0bac177863b11ae350446483590069020e01d804f0b26131c1778a6900322d7429e403b809e012c3218539010607140e5809b10a200ec31d88d7017a16941e4801f0f660dac1a9841f083215d43e78103161e21dc032840f0dae2c3c1b0864310ba21a40d6818b10ae1f2c42a855909ca329a05ec59b11620e74256403b8c86013c29c804b123618f4280803b107e0f7201dc04f017a0bb404181c501ba007c1e384110106190c0278539038a02f417680dd003e0f1c31e850112361bc402d803a817b020c321804f0a72246c0e280ad007a007c31a8643009e14e448d803d081d026e0e581c5004e146c60f802b07ce2b840c282e91235020e02785390c86020c048863b0fc6235a048c91b178a0bca041c04f0a72190c04180910133246c01e82f28123024431d88d70d9a168a048c083009e2d740488a690a72263c2ce8b7111b618ec283803d077d020e207808301230f2c1de859e8107013c2078b5d003e05dc027801f013214e4025863b0a0e13ec430840f00bf0ae424b404f8c86013c172805f0c7a246c4ca803d07c9017e321883c809f190c41e80bd0106012c321804f1236141c171834102a2168c1aa8359074610343d9841114ce107c3f688ff0992134c04889ec809f235c3218d1700be1664178804f0136236c34483bb0819013e46b86431a2e017c2cc82f1017a020c0278381066e2a9c5fd89f280bf190c68b85c700be032435483e51a8a1ee2064c05f040a130202fc2050c86345c46b804b0aa2013c06486d7057a00ac08086d900be170c56882db0b3d0af610e805d11ba167a027c04b0aa2190c2e388d7017a020c15c82bd0682013a15ec8d70096016c41f8d1b058604040f083de85730e2c41f8b11091d0816025834102a102f632182431236012c41e865713ee1bc468d8101017a054410281c505b60ae2102c76d0b3e304c5b8415191962cba05ec5990eda2dc41de83bb0825020e321883d004e00bc0258347165e020c22c83a71a2e20fc280804b07b9020e3218c1f040a345c09685010c2e2aac22482f88097190c12480830096009c0a8891b15fa2f1405e895d0055054603582490106190c31e82bd02a20ad415782c70b720f92163c151055e012c15e82b50492020c321863d066207ec56983e4857b054412480830c8618f427c82d082a320e4124804b0106190c31e866313160dcc20684110f66307c15e835b0a7e2e2c1f582d309e605445c642bd8106012c0138d0714ce0cc424f41e181ba0c72025c2bd009505963fd81648097012c1b141318a1204c2097c12f0c7901d6124891b107a0522025c2cd0cf60b1c42f8d1d00962144338808304ee190c17b8075106a0bec24e885110be19c433d8d1d19ca30ec3e9869d0a3a078421887ee83c32144230867b10be347450a87c5126a06940f042fb944a339443f88831102200c04fc55b013d0bde02582490c86246c50585090cee020c17b8a0b0a12190c124891b0096123c01d42f7859a282c04186430492246c37883e485bb0b7468d42cd858e214c3218577172a012c4c18007050310c43ef404b858e2e8433d804a835b2924429404b8c86020c2b88b950492012c32185710cc60ccc1988281035a00aa163c96b0c861a3401682c705aa206a163c50d0106282c16a896b0da22b0c01d83f717010af619a837d05ed020e41c806b10ba020c02386d112d61d6c01688168107190c04187e682e7275c2d0859d01fa0fa441941198b6e13ec2ce859b17d6318a011c509176500160b98119000a1642000c965047e008c000869a827b0c2c2908c8c80ef13fc27c8637027a01dc156833a8567019c65f42978a0a0cba13fc4fd102508f611e86dc84f30cac5c841ad870a) (ReplayFast.packedGroup 6 0x2163648084814b02944da40c78a06031a03bc4fd00ed043e326810e838310dc24b41b1886e1322005c437001506be22c8850834f114442841a188aa21420cccbc510a1064e6b28850831f11f4428418d89022142058c0b110a102de05b8850831712fc4284189895e21420c2c4ab10a10606254885082fb11ec428416588ee21420b1c47510a1057e1d2885082b312ec4284153874e21420a8c39f10a1050e33d803b14c104ee334814282730a6c106412f86221512096c6cf041504ae32681c2824f15e40ac41218c9e079208dc2ad112d01de5b080768227093c0ed410f8a063112083c64f087d040e280826682031934234409182a6024204dc319013503fe585809a81f70d4c63c40f7852a03545598815054e1f9403f8651030230bc144863b15360e0c62282230841038e03f8485115e2c3c0be87c301c60874112863b15360d642d140f187da2f3430282250525038e328807f05620a3a06ec6730d41011e14f8046800f001c12c40d5800e32da04ac0070129032600386be817b001c4ec40bb800e32e2052c00718bd028e0038b5e813f001c162409b800e227204cc0070581024e00386d28123001c4474053800e15fa01cc00f0072340c208402f92a600bc428845311522104029881880d7001c035885a8037006c5be406b80d607f2036c0070542216a035c6cb0811012e124828b0b7100a667281ac801301ac19a82490c9600bc004802500520a4c089821b03120bac17989bd019e002a014c007001200bc014833504a2087c13d84b315cd0026124802f066a0024025864b025e01b2039ca25023a1edc3cf858f1012223447b881e8097086403981988013002455380070c96030c65c8249066a0a34158829303020a54035802f10a209ec2fa804b19ca06b43e586e7010619543dd85571389012e448804b1131020e003885a8013092419a864b052600bc0418091024e002417980ff04f618241e840918c96092419a8293031a17bc553827a8107192c1248335052618f4095818d0a82140c2a383f104f600ac1f088b30c4d01ae0358249066a192c149809114961efc10d8a6503a2007400c81e904920cd4325829301062e240ac84fd03ba00ac2fa827b07c2189a048c249066a192c03582930122049c10d82e104310246124833505e6192c035862d00d6033c3258249066a0a4c0178029004a06240058cd28107192c0c685ef067a09ec1f58305005501ae035814909fa2e5a039c21903a2006407d406d98ea0022035c24909fe27aa004c2eb00120bca02bc3611755012e00385d51146192c0af828d05261ae414a81d8808f015c68d40418d72044201dc03b10a219ac42e403b805e2174333885e8067072c19880ba805b1b140d8893e803722ac1e382b317821a445b88c0e800f00ec2b88951003620ec003802d10ee1794035885d008e213c01d8571000e01040b2803312510106016887710be006c03581a110b900ee035885d0076001e43584dd000d00de13285ac806b35340e78c76800f01ac42e8047109e01ac00a802d000e01b41c4803513161b1c0168036806b001c01682af105200d401b4007808200b400d8007103220745f480350d8e20a44c582b50501001e035800710b90106035885d005a1ae443b8857131600d441482af0077001c40a402d803620ec32180d506c6011c01d86b9109e25ac347813b005a215c42a87fd0cc22054272829505760abc4148283047e23943a883dd11e2121c5fe83790fa100ee1b18047109e190c3688661052a010416a803b105101061b1896b005a205201dc6d11316190c492855502761a3c4b5801b10760d8c33680d510be09dc11f8325084e00ec4a9845d090e26d407b87d106f2215c00d883b047e21543f287fd09ca05c43a382d6806f21dc00d883b08b603dc2f24035806a00da01dc40f081a0a8c1ee403792a215f43fe4035806e00d424d87b914ce01c41bc8171032a006c41d823f0c861b1c5e389a1144a156408d4035806a00de06a864313361b1c2f48bd302321ac4553821d042e0e640e087b314d100d61b180d510a600dc2b08034806f065400387e501ee205201ac171005e214400d883b01120a7401a801110b200ec0b88195005e214400d883b008217645e386fb0dfe1cec42a81df0e5a0dfc3c48967027200da020c0d50cf600bc13b83dd058605c40ca801b107608fc657879b0e621d4c0cd827d11ca08a4038831f0f720104553800d031e074c2fb82268077006c41d823f03fe176c1908aa7035e028a01ac23f020e01cc19180a504fa1d3c0784027824207aa00dc03510aa00ec025801b006a01ac42e8ce509aa217c0418027144a069c0488859013e1ff2048c02710ad012e04886b9006a274c2aa804b10a9024626a885f004e006c66b404b80d6217426a885f0d72006c01a8ce50106009c51281a7009620a4164898b052a216442b80070ffa205450681710b9a1e543cd87e50f121e7c39880110a26112c2c7819b027208041168523122d020e041864312762052041c3b510ba009c0034035806a0d8a027c29f0dd900d60498643006a003427e836b009e092c442857715c9013e01a836b08221ecc27e86430cae2ea201ac64310ca00d446b801b009e35142078083003203742154083809e35142a7801f0782013c6a2854f003e020c208829f11ae012c3218099143a)))) (q (q (ReplayFast.packedGroup 6 0x3394524813b1105005e0118029138a008c13e885f102a04b4285885d0066100c00b40338aae19543db89530286214a00bc853007604b42ab86550f6e254c272878900e60fcc00b876b0dee1cdc379870b0f6a22fc49a87bd11e2075c3a286ef000602d42f0871b0e86128450086a1034a216441d88290baa0c7c07381bb0fb609240438085015e1ff413f803305da27e40f080b6810f00ec0968003107620a4124871f010e08ec13f834b077e022a057c03b07fe11841cb8442810b18cc0f38085040d02760c785bb0451021e01d8461042102160a0874909ee095c1a786d4800b04b401d88990bc21bfc39386e50ed6227c66780af000a26e203cc22b07ea0212011c377025a05d4011827d014601e442f803b0aae19543da89350f6e132c201808702c62054001813b107621640c4827f034206bc24d818502a61a8401588d70531021e01d85570caa1ed449a87bd11e213942f087b70f12254c03988bf0996100c0258815107604ec3ae88590cf203842528745184a1f6c4148033010d01e6014885680e700ec2d9868303c6144a025c03b0aae24843da89350f7a23c43db86bb00620bfc45240318076254c35d80cd0aae13942f083f30cf22b245a34023825a028c42f8175102a00c4014811d0f6e15943da88bf126a1ef447886e904fa215c3fe803b025a0fcc05a89530f02000c3c4814113aa13dc2d28361107606640eb86db01c21d1439e8c25105208b40118651032e021c0b4833100961042018c12d02ea00a4265827d080600c40518ce5144a159408e88f70f6e04ec4044031807633940148565104a207440f87f717e61aec4908c71140201cc3db87b502de05b43c489530f3e24d4610813f14a6163450482cb036d00a6096802901760ddc09680a3005300a466e802900622054096889101d2210c00187b70caa155421a87eb096607fa014c09d00f200a42aa80310c8e09f42f782970202116c079805b16c6154c0634029805201e613e803102ea158c2658079102902760dc809d005305d401886550f6e254c359806b005102760dc84cb02ea00c440a827d00f3100c32a87b7000604ec03580e9108d00c601880c515dd00c6096809d006204e4049857308b601e40ff838502b217cc11840c5806204e204ec855025a09f401888150272024c0d980c50b4a339428085e70b3a166c5f58135013906ce018812d027234ba0b5c18d016d04e613e81378302058c10c408f811e30aa062c1b90076100c32a887d0f6e1e244a987810d060314181842f0999031601d8137072a200a018c855018a04b40ba8031102a1edc4a985730272024c0d680290b4a14042f3862317d6166a09cc4cb04fa100c08188590ac604ea081c5730f4a19342f381b3020608141078b0f17de1072062c5630ca900c642a885f102a09f409c8175037214d420187fd007621f423386550f6e11944a987810dee1cfc39486ef0db61ed445f89350f7a1ba438d8743028223dc06282030c5e2c343a28985116a00c42518447140104e640a827d080605d40dc8535007616cc2d886550f6e254c3ae86f70e7e1ca43da88bf126a1ef437487430ffa031409c816a82eb04b442e416b807616cc32a87b712a61d742d886f70e7e08b437987290db6169c3da88bf126a1ef43748743028203140cb87990e8a05ac33f88b512ce128c1c940c58282080c116819702ea2a84062416780760fec0b341d78076075a05ac03b0bc602d20ccc03b017e1d741818a69030217040cc821684ff02c4534819884fb0494041427b8302107213ac6cb01ed00ee096803a84cf038c18a8bc8816f056405b4265904e29ba10bc45d034102de10b81a1016e00aa12fc1a703422dfc69b425996fe069a0b3c61f02ce1c7a129cd350f79011602280e302b101163288bc900fe05a4022842084a31574422412d810604b4092424f8302121211ec1810831064e0c981a0847708ec11e424b935a2e5a118c231078904b6041812d03f908d6283839d0b3508a60a881af0333066405b8c24844f1e4c5c085a0844b193413a4223835e12540d042218672002a10fc91b0de209ca10ec1f3003d086e0fe8082843324ac0d3421782be069a106c64d0bda1062105c63b0a12141c4154199816208241d781988413054c283859a840b14144fe4201961e1e943268290828b144428b84eb03c605120ffc64d00f217ec20e417f8c0605fa0fdc4f9134d07d600f80b1034107ae0af8185034d07a60a881a683cb02c40d741df890a194420787af129a10643bb8c29070d07762588651081e10344a6898915ba351a07dc0fb0f05041e2f88b49020e00ac1fa82350c4d04863d7812083370ab43ff412189f215ac090417d870e262413f841102ba2ea20b2c16502fa007a008c011053a066a0c4c0b7031206820edc3690331001e54d800719c5011e455836b16c222ac5be83c7038234ac0688155008d0766137827302b6027a0e9c22f08b5073e2bc81cb89fe28ea09ec57902b6266409e8532838f0db4356852702ba09320dac06713d604f4208418b84fe003a013c76d00ba009a0acc18b02b200aa030c65100c2038c1a2860717b103de2f783fc81c72f24110806081ab20540fe80f701aa2acc15388570fca2bfc071848500fe071c42c849b096606040da867509da217c18f85d70aba1f5c35141c3855616ba062c23b0189) (q (ReplayFast.packedGroup 6 0x122000c85f10ae000c00282830146000441d8829047e34643fe899300ca33ba002c857000a00c4015803a8093000c0ad83cd011a0f0a01dc83b10b205b42ae80488063000c00280a3000214342c08993005620ec42787fd02da0fec2af816f032e248417e82ff0f6e1ed437385b5126a03e4072803b0922029c16781670dfd00ae0018001045e1ada002c0050a4a00ac00282e68057013c265802b0aba016a015c04f00620a0c051800109f616dc015806581821f52015c18109960f3c09f81430baa178c104859d0b36161c0a8815f01c200ac0e481bf02ca064c00f4031809e0014018405b814624843de87b511e224d4097885909da26e45a2818501dd013e53880058006013c0b18b7d0009013e42f804f0aba215a027c857009e0a0c04980a3000224843da8935168a04ec2ea811910b1013e00181d30001012e27d8036808b15742b48806800b0604002816304bd00de41780028063093c1e1400180020492014c5a519ca3094314400582c600142074001800205d200bc00302ae0534601821c800320ec000885f10ae012c42a4001826e0002002c1810f5e327c0d04001800a005c06480c5005202bc04580bb026a05642ab86550f6e1ed449a88bf0276296c2198000802f20ec00180050192215c42a885f0fd220a42ab8b7d047e117400b82ff02dd005e32a87b712a603343da88bf126a1ef4478801703ae03b44164005819200c406280af011602ec27285570caa1ef43da88f1126a02d4002803701cd001605780290caa1ed449a8a5b0f7a23c43db879f04ee06540278004806300c422d80378006099c20a40318006060c06486550f6e1ed449a87bd11e2254c1558241008a20ec01882f51ad209bc01b8ce5144a016c0114037800605343288036808b000c3f48857008a215202dc00312a61e24064830f112a22844418073002d00c6064865502de1edc3de87b508c2119c478893511022224018887e809f000c15586510482246c31e8afd0de2082c0a481c31a36033c048404384aa000a01fc18102ca07a40fa403b86520372016c18903d600aa001c08301aa000a00bc95308da296c0eb40038106000c1bb845b005a000c0a38a71002e000c32385ef067a15ac2fd810101e600940bf89af01ae016c04a402f88c2218a016c45b02ea29c4017802d0112000c40a806b0d66100c04d89c50066157467e87b712a61d0c0d6803b105208dc1ea8b390e16259c10386ab0ff900be09389c514e2005c2bc80030c9201ac08a836d06d6013c00c806506ea103c22e80d1007e235c017403f8066114c2ae816e805f2194215402d82ea000c0358009006600bc0db40118f5e00b2001c0170006086c008803f00860f0a038c333169d010e25a80250ad6193427c810d00fa080420d87710212005408f809703de2ec406d81b309b500fe00b856b03f6193427c85f1005606f424c810116c6085400b856b09f200fc2e4836f15c900fe00b80218ad603ec31340118ad6193427c87a5002212d420e80f517de17442b584f90fb204b430d4011848e15ac32681fb093217c43d284f9007e010c61c840f083a13440f840038106217c092881510ae086c00187af0146023c010855d02ea026449087b5126a03942ae89210f6a22fc49a87bd0dd2005407088290ffa03640b8827912fa2ebc00880710eae1f92010c21b002e029435b400390be215c09180030436005c0ba86b7024a02a401080f102831ff441488590aba094c38a40f189f630940bb4021815200841248651115e121403f8121132a03c458784d109a62fc2091c21b0d6e005c05281248183157458b40a58af2072c08a848709160dac0274003810605d440a885f0d76000c22e808f0436005c22980a502de1f142aa8251099e04cc09180c1025b122c48a412384721d5449a84e30c6e13ec1b28141025e061c21e82830e55012635d8921032e05bc3de87b505fe23c449a849107ad000e40a80a30092226c057884d000615741c8404982ea012441d80030f6e2484060c55d05cd012622980a3011e086c00b840f0092048448c828304ba03043a089350eaa04fc21c872b107504860ee81de81a710a428a408f8436023c00b84f90ad6034c0c0864d02420f0c13d81630dd60682069c64d0ef617ec13d408f8106023c09240c78852031a047c21b002e058c096840f0302073c0e081a701a602a45bf8123011e106a0e7c163025a060412f41cb8042073c33740d392fe034c30d41c182c60604337825e8377063400f4127885e02ea073c43301cd013e2bc897f024e072c0274115822a1ecc41841b78f6e07b20d9c61109b104b632881630302096411e40dd894a037200bc0170105011e0968046807700ec3ae41a5825a0702004c12d0011066609683b0800300ec00040ab807602aa0cbc03b10f9061601d85e082df00ec2e0416d825a11e2060c03b018105a601d8a0082b304b454140a3825a028a076c03b01d9050e01d8964828300ec37a413f80762a2a09dc03b0d3d04e601d86a0812704b40494135825a20da073c12d0fe5031e096886c818b04b444c40bb825a221a057c12d114d0246096831a811704b4448408780761a0a042c03b0d0d00a6096884a804704b4448887f0122292200bc8550052215c00b8023006704b405d4017825a005c0358557102a1acc011827d080619543db885d12a6) (ReplayFast.packedGroup 6 0xac0068015144a215400c806d0069006600c8651000200c442f885910ae01643ca87d313721e845a24035832e195422e87b700ae103200ac02b032a00340008035002a331c03687b70f12254c0438855032e119c232845d0d2a010a015c02b19ca01ac051402b99ca01ac672802b001a000401a806c8057012442b800119ca01540008ce5006a19543da89350f7a23c43db85a5001a00c442f87e510aa20a407285b309ca01a433c80bf08ce007c0b782f50866214c61c801700760004018802b00f618dc0b981cd001e0d9c1ce823513860d7a034c4a5065a04e201ac031003200d45cb865100ea141c03c828d00d20b72024cce500020034018804900aa027413f804d003e0bb401f818d01bd00560188055013a09fc026801f00ba05aa006c001001a067400a400384ca000a021c0430289009e013800280ff04f4001407d8426000a03dc21f000501e6105800280ef076400140398072000a039c993000501c612d800280df07cc00140698de2000a033c4010005003e007800280cb1d9400140638eda000a030c45f0005016e406800280b30c3c00140558102000a028c6ad0005013e05e8002809b2dc4001404796e6000a01fc069000500ee1368002806f09cc00140318486000a016c26b000500ae134800280530574001402182aa000a00dc15b000500661558002802b000c0008243002a00340da8a70802b0004006819d00060034000824314e2019c20784e10821003600a8001001a006401680c68033049c00ac001001a005400c8429005a21ba00ccaef002b000c0008243001a006400a801b0aaa01140108003001a000412180190036011427c8555006200ac4bf85c900c61ab4294811514e1008601b803b0742000c2b584f9048600644d3864d0ec2080401485f900b217cc10a80cb12fe008201dc00309f215ac40587a8806f000c2b584f904860ab40cd864f0f5a1724026810680370004006801b024a00b60018067115602a41b683c08037006c00680470005006e00180010486003400c801b09f215ac40580370fb21e0c01581550076059467b802d044607940ed4037800616dc4bf83090162018c122877e8037000c0008243001a0064051801b0f8219543da8935006e00ec027813b0baa034c27d8177007d013e3e08001063e215c0a08003048609fc4fc803e806f00340498a7100060004121801900ce22ac5be81c7031a25fa00dc00300ee00da00cc003056e056c075805a801b05d409280030146006c0dc80190f8219543db8953001a0004033804f0006028c121845d18060a1c18380b90b7e071428c80fd02e600e41ae81d48077000c0b18b7c8033003400d801900761494051801500aa0184001864f055a01ec5e4807f01c60142030c00300760ab40008243023619443ba807f01c6099c038831f161e09b420d82f516fe242445d891105ce175c07f4055807605b2028c6a70e1d013e5be8002805b000c121827f00590066127800d94e2003400d800300ce000420788ab078e0694356837100320582006ca710006006c049806700060004121840f082206340c78b8106e21ab400f863d001a07e42df864d00a60f8a026c3330215006e00d80030002090c02a81248093000c121808104fe0594016c1af005a0544037401b94e2000c0008243003500d6001814d022500460c58002800300441e18001002201b4154829500a2116a008c001006a004402787c0806b000c01a8261024900d60928003006a00043e08241052a013201ac01100d60494001817519ca086c42c804900ce30e42078411025211741b082f5010a1f2c3c58a8110a900a6326807d0bf60a7c2f887c8802300d4141885f0002086c3e0806d02ea0494001805504c2019c5be88ab0c722d8461c8353083208cc094849b096a134c2688029002100d6000803500c20aa4001865101c601fc587841c80c300d403080030d160f0a030c03500020a54028c003048201543d78765002e09b40488233035205e40504035806a000c0008061055100d6538800304821fa400dc01b0005004617a86bb118100060ba8011000215ac00184f902560832015c09309720932008c03500221acc02881b900561b2c07b800080a300d4000805104ea29c2028c003000200d414b85730bde040401c40358022028c01a80510f6e012432a405199ca1e2442c8855109e139c3d34035814601240018001044a0044672819708ba103c5be803904ca0e0c12080348093158c42a4011824a000c00085e7009201440dc80110eca29a4032401180d6028c32a87b712a6000402885e70022169403240518006193403585e70a0215cc08189a700a208140808093078a2d8400781a3033e09c2017c463005d0196001864d0a02089408b859d029e0a1408740498002000c32685e70a020124511814f021e04040a98573050a243a024c117000500c600184f91015004601981ac800300040cc8049024e000600180650062000432480730d9612cc03c841900221d9419f897f02fa1d9a03cc065078500463658079002101ce22d806580ca0126000804902490196001803100021acc023c04714e1016e49c8002809f19740014049800600ec3658649096622ac20c833f131100ee0018067082a098c0fb8c3880630004035837700021acc0c1802b8066339402f8196800300040ba40058af2))) (q (q (ReplayFast.packedGroup 4 0x16c1e185b700ce116c01f801100521d9a001c003000f00340cc4003801a0f0c00186b3000e0034000803100d617bc0748ce5001200cc663806d0f6e065c3c4895308c2021c011888305ea01645c2809f02660a5c2b980370202003a001c7a3001a0f0c00a8ce5001a005c154819708ba001c00080310006103a00bc00700270034000803103fa004c2b9864d0f4a019401c801702f6141410289af029606ac5878c030c26185426b40158002001c01888e2800f001c00a86b90222000200ac0070d660054006800100d6339400487e1015600640ce802e8033001c0358ce5002a003400080090fc204743db8953010e0bd43c486b3144a00c40278133004e144c375894b0045001e0928007144a339400a800d0552028c01a8854800f049400080150062001c0328a69003e0644015845d081e103400c8509026207344f2802d01f9007e00080310ca22bf448d8038800f000400f8015000e017c015c015001a027c05182a9000200c4055816f0b4a0bd403c89d701fa0d3402740078126000400f80310ca22bf403a891b000e346c05680b314d230940298623083a0f840d8401f8062027413f804d00ba018c05b81c503750066037801f038a089a00ac1250056000400a806b00820034000800900da1924359819708c2030c42940158146) (ReplayFast.packedGroup 3 0x5a005c00100060014004800d013e0054359803100ee013c01f80210016009c110803c80171acc01882eb05da074401e80250015005e001800105ea01340b7836d1779003e00280010062000c27d89ea800b00340cc87a3002e003c001800d055200140364017801e000c006800100220aa2007c003001a01842148003001a0004007884f0022027c00a81fd00ca1d9a00ac01d0052011a008c01b0af201fc082897f007e0142007c00f0caa1ef4478800300020044433886f0a2a32b40b4853709360de412540118006003400081fd00ca04844bf8767090e00a4028840b00f9003e006800300e60004025809f0322)) (q (ReplayFast.packedGroup 1 0x4c000c125000a000c0008011008900160c18003800e00341e1800f0002001400480030022002c02685c9002a121c061863700e10056006806d0066) (ReplayFast.packedGroup 0 0x418001001a018400281b9000500160028001001a0182002c00d0786))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446607 : (runProg 6 (evenMask 217) (s2446607,get4 s2446607 0) p2446607).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h44 h56 h58 h59 h96 h100 h105 h107 h120 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u36 := (R (R (R Z4090 u32 32) u96 96) u100 100)
  have good : Claims4 f s2446607 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4039,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1113 7),(R u57 Z2083 57),Z2849⟩,⟨⟨(R u107 Z513 107),Z4141,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1353,Z2362,(R Z3179 u58 58)⟩,⟨(R u71 Z729 71),Z1499,(R u121 Z2525 121),Z3386⟩,⟨Z933,Z1784,Z2700,Z3762⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4060,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1153 71),(R u107 (R Z2222 u105 105) 107),(R u120 Z2904 120)⟩,⟨⟨Z580,Z4161,Z580,Z580⟩,Z1385,Z2392,(R Z3234 u59 59)⟩,⟨(R u65 Z824 65),Z1545,Z2577,Z3488⟩,⟨Z981,Z1889,(R Z2751 u125 125),Z3816⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4082,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1246 121),Z2299,(R u121 Z3027 121)⟩,⟨(R u6 Z638 6),(R Z1423 u96 96),Z2422,Z3276⟩,⟨Z860,(R Z1582 u96 96),Z2624,Z3563⟩,⟨Z1035,(R u70 Z1944 70),Z2785,Z3866⟩⟩,⟨⟨⟨Z457,Z4114,Z457,Z457⟩,(R Z1294 u58 58),Z2332,(R (R Z3101 u108 108) u122 122)⟩,⟨Z686,Z1462,(R Z2487 u108 108),Z3325⟩,⟨(R Z894 u66 66),Z1693,(R u36 Z2657 36),Z3613⟩,⟨(R u6 Z1071 6),(R u71 Z1993 71),Z2823,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4043,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1124 7),(R Z2142 u58 58),(R u120 Z2887 120)⟩,⟨⟨Z527,Z4146,Z527,Z527⟩,Z1369,Z2367,Z3200⟩,⟨(R (R Z760 u8 8) u32 32),Z1513,(R u121 Z2532 121),Z3413⟩,⟨Z942,(R u44 (R u36 Z1801 36) 44),Z2707,Z3776⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4064 u32 32) u96 96),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1163,(R u44 (R u36 Z2237 36) 44),(R u120 Z2909 120)⟩,⟨(R Z602 u5 5),Z1395,(R u107 Z2409 107),Z3247⟩,⟨(R u65 Z832 65),Z1550,Z2586,Z3505⟩,⟨Z998,(R Z1900 u69 69),Z2759,Z3830⟩⟩,⟨⟨⟨Z421,Z4087,Z421,Z421⟩,(R u121 Z1255 121),Z2304,(R u121 (R u107 Z3037 107) 121)⟩,⟨(R u6 Z653 6),Z1428,Z2432,Z3296⟩,⟨(R Z870 u2 2),Z1586,Z2641,Z3570⟩,⟨Z1043,(R u70 Z1950 70),(R u120 Z2791 120),Z3875⟩⟩,⟨⟨⟨Z466,Z4118,Z466,Z466⟩,Z1309,Z2341,(R u57 Z3110 57)⟩,⟨(R u7 Z701 7),Z1471,(R u57 Z2496 57),Z3335⟩,⟨Z898,Z1725,(R u36 Z2667 36),Z3668⟩,⟨(R u70 Z1086 70),(R u71 Z2000 71),(R u120 Z2834 120),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z4048,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u7 Z1130 7),(R (R (R Z2167 u105 105) u108 108) u122 122),(R u120 Z2893 120)⟩,⟨⟨Z556,Z4151,Z556,Z556⟩,Z1373,Z2372,(R (R Z3207 u122 122) u125 125)⟩,⟨(R (R Z789 u72 72) u96 96),Z1525,(R Z2562 u58 58),Z3437⟩,⟨(R Z949 u67 67),Z1866,Z2726,Z3783⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4071,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u120 Z1196 120),(R u44 (R u36 Z2241 36) 44),(R u57 Z2927 57)⟩,⟨Z616,Z1409,(R u107 Z2413 107),(R Z3259 u125 125)⟩,⟨Z840,Z1571,(R Z2592 u122 122),Z3515⟩,⟨Z1004,(R u6 Z1914 6),Z2770,Z3839⟩⟩,⟨⟨⟨Z437,(R (R Z4093 u32 32) u96 96),Z437,Z437⟩,(R u121 Z1261 121),(R (R Z2323 u105 105) u125 125),(R u121 (R u107 Z3041 107) 121)⟩,⟨(R u70 Z668 70),Z1450,Z2463,(R u120 Z3307 120)⟩,⟨Z876,(R u1 Z1659 1),Z2645,Z3577⟩,⟨(R Z1053 u69 69),(R u7 Z1971 7),Z2797,Z3881⟩⟩,⟨⟨⟨Z474,Z4132,Z474,Z474⟩,(R Z1319 u122 122),Z2348,(R u57 Z3117 57)⟩,⟨Z709,(R Z1479 u125 125),(R u57 Z2503 57),Z3373⟩,⟨Z907,(R (R Z1742 u66 66) u100 100),(R u120 Z2678 120),Z3735⟩,⟨(R u70 Z1095 70),Z2005,(R u120 Z2838 120),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4055,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1146 71),(R (R u107 (R Z2217 u105 105) 107) u108 108),(R u120 Z2897 120)⟩,⟨⟨(R Z576 u108 108),Z4156,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1378,Z2381,Z3220⟩,⟨(R u1 Z804 1),(R Z1530 u96 96),Z2568,Z3446⟩,⟨Z975,Z1880,Z2745,Z3789⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4076,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1223 57),Z2280,(R u121 Z2938 121)⟩,⟨Z625,Z1416,Z2418,Z3264⟩,⟨Z849,Z1576,(R Z2616 u59 59),Z3534⟩,⟨(R Z1027 u5 5),(R u70 Z1935 70),(R u120 Z2781 120),Z3860⟩⟩,⟨⟨⟨Z450,(R (R Z4097 u32 32) u96 96),Z450,Z450⟩,Z1277,(R (R Z2327 u105 105) u125 125),Z3087⟩,⟨(R u70 Z676 70),Z1455,(R Z2483 u108 108),Z3319⟩,⟨Z884,(R u65 Z1679 65),(R u36 Z2650 36),Z3593⟩,⟨(R u6 Z1063 6),(R u7 Z1977 7),Z2818,Z3885⟩⟩,⟨⟨⟨(R u107 Z504 107),Z4137,(R u107 Z504 107),(R u107 Z504 107)⟩,(R Z1344 u59 59),Z2358,(R u57 Z3124 57)⟩,⟨(R u71 Z721 71),Z1487,(R u121 Z2516 121),Z3380⟩,⟨Z926,Z1746,(R u120 Z2686 120),Z3749⟩,⟨(R u70 Z1102 70),(R (R Z2059 u72 72) u100 100),Z2843,Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4040,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1118 7),Z2117,Z2850⟩,⟨⟨(R u107 Z516 107),Z4142,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1355,Z2363,(R Z3180 u58 58)⟩,⟨(R u71 Z730 71),Z1500,(R u121 Z2528 121),Z3388⟩,⟨Z935,(R u107 Z1786 107),Z2701,Z3763⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4061,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1155 71),(R u44 (R u36 Z2234 36) 44),(R u120 Z2906 120)⟩,⟨⟨Z590,Z4165,Z590,Z590⟩,Z1389,Z2396,(R Z3237 u59 59)⟩,⟨(R u65 Z826 65),Z1546,Z2579,Z3491⟩,⟨Z982,Z1890,(R Z2752 u125 125),Z3817⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4083,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1249 121),Z2300,(R u121 (R u107 Z3028 107) 121)⟩,⟨(R u6 Z642 6),(R Z1424 u96 96),Z2424,Z3291⟩,⟨Z863,(R Z1583 u96 96),Z2626,Z3564⟩,⟨Z1037,(R u70 Z1946 70),Z2787,Z3868⟩⟩,⟨⟨⟨Z459,Z4115,Z459,Z459⟩,(R Z1295 u58 58),Z2335,(R (R Z3102 u108 108) u122 122)⟩,⟨(R u7 Z694 7),Z1465,Z2488,Z3327⟩,⟨(R Z895 u66 66),(R u36 Z1705 36),(R u36 Z2661 36),Z3620⟩,⟨(R u6 Z1074 6),(R u71 Z1994 71),Z2824,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4045,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1126 7),Z2161,(R u120 Z2890 120)⟩,⟨⟨(R u44 Z543 44),Z4147,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1370,Z2368,Z3204⟩,⟨Z769,Z1514,Z2537,Z3415⟩,⟨(R Z945 u67 67),(R u36 Z1803 36),Z2713,Z3778⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4066,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1164,(R u44 (R u36 Z2238 36) 44),(R u120 Z2910 120)⟩,⟨Z610,Z1403,Z2410,Z3255⟩,⟨(R u65 Z834 65),Z1552,(R Z2588 u122 122),Z3508⟩,⟨Z1000,(R Z1901 u69 69),Z2760,Z3833⟩⟩,⟨⟨⟨Z424,Z4088,Z424,Z424⟩,(R u121 Z1257 121),Z2306,(R u121 Z3038 121)⟩,⟨(R u70 Z661 70),Z1430,Z2435,(R u120 Z3298 120)⟩,⟨Z872,Z1640,Z2642,Z3572⟩,⟨Z1045,(R u70 Z1951 70),(R u120 Z2792 120),Z3876⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4120,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1312,Z2343,(R u57 Z3111 57)⟩,⟨(R u7 Z703 7),(R Z1476 u125 125),(R u57 Z2497 57),Z3339⟩,⟨Z900,Z1727,(R u120 Z2674 120),Z3670⟩,⟨(R u70 Z1089 70),(R u71 Z2002 71),(R u120 Z2835 120),Z4025⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z4049,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u71 Z1139 71),(R (R Z2168 u105 105) u122 122),(R u120 Z2894 120)⟩,⟨⟨Z559,Z4152,Z559,Z559⟩,Z1374,Z2374,(R (R Z3209 u122 122) u125 125)⟩,⟨(R (R Z790 u72 72) u96 96),Z1526,(R Z2563 u58 58),Z3441⟩,⟨(R Z950 u67 67),Z1869,Z2730,Z3784⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4072,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u120 Z1202 120),(R u44 Z2242 44),(R u57 Z2928 57)⟩,⟨Z618,Z1410,(R u107 Z2414 107),(R Z3260 u125 125)⟩,⟨Z845,Z1572,(R Z2593 u122 122),Z3517⟩,⟨Z1013,(R u6 Z1915 6),Z2771,Z3854⟩⟩,⟨⟨⟨Z440,(R (R Z4094 u32 32) u96 96),Z440,Z440⟩,Z1263,(R Z2324 u105 105),Z3052⟩,⟨(R u70 Z670 70),Z1451,Z2464,(R Z3313 u96 96)⟩,⟨Z878,(R u65 Z1670 65),Z2646,Z3579⟩,⟨(R Z1055 u69 69),(R u7 Z1973 7),Z2804,Z3882⟩⟩,⟨⟨⟨Z480,Z4133,Z480,Z480⟩,(R Z1320 u122 122),Z2351,(R u57 Z3118 57)⟩,⟨(R u71 Z714 71),(R Z1480 u125 125),(R u57 Z2505 57),Z3375⟩,⟨(R Z919 u3 3),(R (R Z1743 u66 66) u100 100),(R u120 Z2680 120),Z3737⟩,⟨(R u70 Z1097 70),(R u120 Z2040 120),(R u120 Z2839 120),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4056,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1148 71),(R (R u107 (R Z2218 u105 105) 107) u108 108),(R u120 Z2899 120)⟩,⟨⟨(R Z577 u108 108),Z4157,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1379,Z2382,Z3231⟩,⟨(R u1 Z811 1),(R Z1531 u96 96),Z2570,Z3463⟩,⟨Z976,Z1883,(R Z2747 u125 125),Z3792⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z4077 u32 32) u96 96),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1225 57),Z2283,(R u121 Z2943 121)⟩,⟨(R Z627 u69 69),Z1417,(R u107 Z2419 107),Z3265⟩,⟨Z854,Z1578,(R Z2618 u59 59),Z3545⟩,⟨(R Z1028 u5 5),(R u70 Z1938 70),(R u120 Z2782 120),Z3861⟩⟩,⟨⟨⟨Z451,(R (R Z4099 u32 32) u96 96),Z451,Z451⟩,(R Z1291 u58 58),(R (R Z2328 u105 105) u125 125),Z3096⟩,⟨(R u70 Z677 70),Z1456,(R Z2484 u108 108),Z3320⟩,⟨Z886,(R u65 Z1682 65),Z2651,Z3598⟩,⟨(R u6 Z1065 6),(R u7 Z1978 7),Z2819,Z3886⟩⟩,⟨⟨⟨Z506,Z4138,Z506,Z506⟩,(R Z1345 u59 59),Z2359,Z3158⟩,⟨(R u71 Z723 71),Z1488,(R u121 Z2519 121),Z3382⟩,⟨Z928,(R u36 Z1749 36),Z2688,Z3754⟩,⟨(R u70 Z1103 70),(R u57 Z2070 57),Z2845,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4041,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1120 7),Z2124,Z2858⟩,⟨⟨(R u107 Z519 107),Z4144,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1360,Z2365,(R Z3181 u58 58)⟩,⟨(R u71 Z732 71),(R Z1505 u32 32),(R u121 Z2529 121),Z3390⟩,⟨Z937,(R u107 Z1789 107),Z2704,Z3771⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4062,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1156 71),(R u44 Z2235 44),(R u120 Z2907 120)⟩,⟨⟨Z596,Z4166,Z596,Z596⟩,Z1390,Z2398,Z3243⟩,⟨(R u65 Z828 65),Z1547,Z2580,Z3495⟩,⟨Z986,Z1892,Z2753,Z3823⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4084,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1251 121),Z2301,(R u121 Z3029 121)⟩,⟨(R u6 Z650 6),(R Z1426 u96 96),(R u107 Z2425 107),(R u120 Z3292 120)⟩,⟨(R Z866 u2 2),(R Z1584 u96 96),Z2629,Z3566⟩,⟨Z1039,(R u70 Z1947 70),Z2788,Z3873⟩⟩,⟨⟨⟨Z460,Z4116,Z460,Z460⟩,Z1303,Z2337,(R (R Z3104 u108 108) u122 122)⟩,⟨(R u7 Z697 7),Z1466,(R u57 Z2490 57),Z3328⟩,⟨(R Z896 u66 66),(R u36 Z1707 36),Z2662,Z3661⟩,⟨(R u6 Z1076 6),(R u71 Z1997 71),(R Z2829 u56 56),(R (R Z4019 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4046,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1127 7),(R (R (R Z2164 u105 105) u108 108) u122 122),(R u120 Z2891 120)⟩,⟨⟨Z548,Z4148,Z548,Z548⟩,Z1371,Z2369,(R (R Z3205 u122 122) u125 125)⟩,⟨Z772,Z1516,Z2541,Z3417⟩,⟨(R Z947 u67 67),Z1852,Z2721,Z3780⟩⟩,⟨⟨⟨Z368,Z4069,Z368,Z368⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),(R u44 Z2239 44),(R u120 Z2911 120)⟩,⟨Z612,Z1404,Z2411,Z3257⟩,⟨(R u65 Z835 65),Z1553,(R Z2589 u122 122),Z3509⟩,⟨Z1001,(R u6 Z1909 6),Z2761,Z3835⟩⟩,⟨⟨⟨Z431,Z4089,Z431,Z431⟩,(R u121 Z1258 121),Z2311,(R u121 (R u107 Z3039 107) 121)⟩,⟨(R u70 Z664 70),Z1431,(R u44 Z2436 44),(R u120 Z3301 120)⟩,⟨Z873,(R u1 Z1647 1),Z2643,Z3574⟩,⟨Z1048,Z1952,(R u120 Z2793 120),Z3877⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4121,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1317 u122 122),Z2345,(R u57 Z3112 57)⟩,⟨(R u7 Z704 7),(R Z1477 u125 125),(R u57 Z2499 57),Z3341⟩,⟨Z902,Z1736,Z2675,Z3710⟩,⟨(R u70 Z1091 70),(R u71 Z2003 71),(R u120 Z2836 120),Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R Z4050 u32 32) u96 96),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u71 Z1142 71),(R u107 Z2214 107),(R u120 Z2895 120)⟩,⟨⟨Z574,Z4153,Z574,Z574⟩,Z1375,Z2377,(R Z3210 u122 122)⟩,⟨(R u1 Z798 1),(R Z1528 u96 96),(R Z2565 u58 58),Z3443⟩,⟨Z951,(R Z1874 u5 5),Z2739,Z3786⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4074,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1210 u72 72) u96 96),(R u44 (R u36 Z2243 36) 44),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z619,Z1411,(R u107 Z2415 107),(R Z3261 u125 125)⟩,⟨Z846,Z1573,Z2594,Z3519⟩,⟨Z1022,(R u6 Z1923 6),(R Z2776 u56 56),Z3858⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R Z4095 u32 32) u96 96),(R Z443 u2 2),(R Z443 u2 2)⟩,Z1269,(R (R Z2325 u105 105) u125 125),(R (R Z3074 u58 58) u59 59)⟩,⟨(R u70 Z673 70),Z1453,Z2477,Z3317⟩,⟨Z880,(R u65 Z1673 65),Z2647,Z3589⟩,⟨Z1057,(R u7 Z1974 7),Z2806,Z3883⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u43 43),Z4134,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R Z1321 u122 122),Z2356,(R u57 Z3122 57)⟩,⟨(R u71 Z717 71),Z1481,(R u57 Z2506 57),Z3376⟩,⟨(R Z924 u3 3),(R Z1744 u66 66),Z2682,Z3742⟩,⟨(R u70 Z1099 70),(R u120 Z2045 120),(R u120 Z2840 120),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4057,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1150 71),(R (R u107 (R Z2219 u105 105) 107) u108 108),(R u120 Z2902 120)⟩,⟨⟨(R Z578 u108 108),Z4159,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1383,Z2385,(R Z3232 u59 59)⟩,⟨Z814,(R Z1533 u96 96),Z2571,Z3470⟩,⟨Z977,Z1884,(R Z2748 u125 125),Z3801⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4079,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1226 57),Z2289,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨(R Z628 u69 69),Z1421,(R u107 Z2420 107),Z3267⟩,⟨Z856,Z1579,(R Z2619 u59 59),Z3546⟩,⟨Z1032,(R u70 Z1940 70),(R u120 Z2783 120),Z3862⟩⟩,⟨⟨⟨Z453,(R (R Z4100 u32 32) u96 96),Z453,Z453⟩,(R Z1292 u58 58),Z2329,(R (R Z3099 u108 108) u122 122)⟩,⟨(R u70 Z679 70),Z1457,Z2485,Z3321⟩,⟨Z889,(R u65 Z1685 65),(R u36 Z2655 36),Z3606⟩,⟨(R u6 Z1067 6),(R u71 Z1988 71),Z2820,Z4015⟩⟩,⟨⟨⟨(R u107 Z507 107),Z4139,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1346 u59 59),Z2360,Z3173⟩,⟨(R u71 Z726 71),Z1490,(R u121 Z2522 121),Z3384⟩,⟨Z929,(R u36 Z1752 36),(R u120 Z2691 120),Z3756⟩,⟨Z1105,(R u57 Z2072 57),Z2846,(R (R Z4035 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4042,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1122 7),(R u44 Z2130 44),(R u120 Z2886 120)⟩,⟨⟨(R Z521 u67 67),Z4145,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1366,Z2366,(R Z3183 u58 58)⟩,⟨Z746,Z1512,(R u121 Z2531 121),Z3412⟩,⟨Z939,(R (R Z1795 u67 67) u100 100),Z2706,Z3775⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4063,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1158,(R u44 Z2236 44),(R u120 Z2908 120)⟩,⟨⟨Z599,Z4167,Z599,Z599⟩,Z1391,(R Z2404 u43 43),Z3244⟩,⟨(R u65 Z830 65),Z1549,Z2583,Z3501⟩,⟨Z988,Z1895,Z2758,Z3824⟩⟩,⟨⟨⟨(R Z417 u105 105),Z4085,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u121 Z1252 121),Z2302,(R u121 Z3036 121)⟩,⟨(R u6 Z651 6),(R Z1427 u96 96),(R u107 Z2427 107),(R u120 Z3295 120)⟩,⟨(R Z868 u2 2),(R Z1585 u96 96),Z2633,Z3568⟩,⟨Z1041,(R u70 Z1949 70),(R u120 Z2790 120),Z3874⟩⟩,⟨⟨⟨Z463,Z4117,Z463,Z463⟩,Z1307,Z2339,(R u57 Z3106 57)⟩,⟨(R u7 Z700 7),Z1468,(R u57 Z2493 57),Z3333⟩,⟨(R Z897 u66 66),Z1724,(R u36 Z2663 36),Z3663⟩,⟨Z1079,(R u71 Z1999 71),(R u120 Z2833 120),Z4021⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4047,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1129 7),(R (R (R Z2166 u105 105) u108 108) u122 122),(R u120 Z2892 120)⟩,⟨⟨Z554,Z4150,Z554,Z554⟩,Z1372,Z2371,(R (R Z3206 u122 122) u125 125)⟩,⟨(R (R Z786 u72 72) u96 96),Z1517,Z2548,Z3425⟩,⟨(R Z948 u67 67),Z1860,Z2722,Z3782⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4070,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u120 Z1193 120),(R u44 (R u36 Z2240 36) 44),(R u57 Z2926 57)⟩,⟨Z613,Z1405,Z2412,(R Z3258 u125 125)⟩,⟨(R u65 Z837 65),(R Z1555 u32 32),(R Z2591 u122 122),Z3512⟩,⟨Z1002,(R u6 Z1912 6),Z2762,Z3837⟩⟩,⟨⟨⟨Z433,(R (R Z4091 u32 32) u96 96),Z433,Z433⟩,(R u121 Z1260 121),Z2317,(R u121 Z3040 121)⟩,⟨(R u70 Z667 70),Z1434,Z2459,(R u120 Z3304 120)⟩,⟨Z875,(R u1 Z1649 1),Z2644,Z3575⟩,⟨(R Z1051 u69 69),(R u7 Z1962 7),(R u120 Z2794 120),Z3880⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4122,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1318 u122 122),Z2346,(R u57 Z3116 57)⟩,⟨(R u7 Z706 7),(R Z1478 u125 125),(R u57 Z2502 57),Z3372⟩,⟨Z905,(R (R Z1741 u66 66) u100 100),Z2677,Z3733⟩,⟨(R u70 Z1093 70),(R u71 Z2004 71),(R u120 Z2837 120),Z4027⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4052,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1144 71),(R u107 Z2215 107),(R u120 Z2896 120)⟩,⟨⟨(R Z575 u108 108),Z4155,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1377,Z2379,Z3211⟩,⟨(R u1 Z802 1),(R Z1529 u96 96),(R Z2567 u58 58),Z3445⟩,⟨Z973,(R Z1875 u5 5),Z2742,Z3787⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4075,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1220 57),Z2276,(R u121 Z2936 121)⟩,⟨Z622,Z1415,Z2416,(R Z3263 u125 125)⟩,⟨Z847,Z1575,(R Z2615 u59 59),Z3524⟩,⟨(R Z1025 u5 5),(R u6 Z1925 6),(R u120 Z2780 120),Z3859⟩⟩,⟨⟨⟨Z448,(R (R Z4096 u32 32) u96 96),Z448,Z448⟩,Z1274,(R Z2326 u125 125),Z3083⟩,⟨(R u70 Z674 70),Z1454,(R Z2482 u108 108),Z3318⟩,⟨Z882,(R u65 Z1676 65),Z2649,Z3591⟩,⟨(R u6 Z1060 6),(R u7 Z1976 7),Z2817,Z3884⟩⟩,⟨⟨⟨Z503,Z4135,Z503,Z503⟩,Z1322,Z2357,(R u57 Z3123 57)⟩,⟨(R u71 Z720 71),Z1486,Z2511,Z3378⟩,⟨Z925,(R (R Z1745 u66 66) u100 100),(R u120 Z2684 120),Z3746⟩,⟨(R u70 Z1100 70),(R u120 Z2051 120),(R u120 Z2841 120),Z4032⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4058,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1152 71),(R (R u107 (R Z2220 u105 105) 107) u108 108),(R u120 Z2903 120)⟩,⟨⟨(R Z579 u108 108),Z4160,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1384,Z2390,(R Z3233 u59 59)⟩,⟨(R u65 Z821 65),Z1534,Z2573,Z3477⟩,⟨Z978,Z1886,(R Z2750 u125 125),Z3803⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4081,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1229 57),Z2297,(R u121 Z3026 121)⟩,⟨Z633,(R Z1422 u96 96),(R u107 Z2421 107),Z3270⟩,⟨Z858,(R Z1581 u96 96),Z2623,Z3550⟩,⟨Z1034,(R u70 Z1941 70),Z2784,Z3864⟩⟩,⟨⟨⟨Z454,(R (R Z4101 u32 32) u96 96),Z454,Z454⟩,(R Z1293 u58 58),Z2330,(R Z3100 u122 122)⟩,⟨Z682,Z1460,(R Z2486 u108 108),Z3323⟩,⟨(R Z892 u66 66),(R Z1687 u105 105),Z2656,Z3610⟩,⟨(R u6 Z1069 6),(R u71 Z1991 71),Z2821,Z4016⟩⟩,⟨⟨⟨(R u107 Z510 107),Z4140,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1351,Z2361,Z3178⟩,⟨(R u71 Z727 71),Z1491,(R u121 Z2523 121),Z3385⟩,⟨Z931,(R u107 Z1783 107),(R Z2697 u100 100),Z3757⟩,⟨Z1110,(R u57 Z2081 57),Z2847,Z4037⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446607 ok2446607)
