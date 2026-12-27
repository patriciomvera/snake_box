import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2474028 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132507057873101) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 3408215) (lf 2617548835) (lf 2617548835)) (node (lf 136901614297241) (lf 119860189937736) (lf 136901614297241) (lf 136901614297241)) (lf 14027432137)) (node (node (lf 647185) (lf 679987) (lf 647185) (lf 647185)) (node (lf 8486322021408760414342) (lf 3391869) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 106115691405495) (lf 136903762026649)) (node (node (lf 6641530511650192507012) (lf 3178761) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094009381) (lf 13422878792) (lf 4094009381) (lf 4094009381)) (lf 8412670170696942895236) (lf 14967038159)) (node (node (lf 102814874558611) (lf 3195187) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339638579237) (lf 136349643374616) (lf 31339638579237) (lf 31339638579237)) (lf 120410416455883) (lf 1071984270166769830))) (node (node (node (lf 1597603) (lf 62129856929895) (lf 1597603) (lf 1597603)) (node (lf 55528088969251) (lf 3514795) (lf 55528088969251) (lf 55528088969251)) (node (lf 1531963) (lf 125358687682646) (lf 1531963) (lf 1531963)) (lf 46734814781461)) (node (node (lf 1695919) (lf 1925339) (lf 1695919) (lf 1695919)) (node (lf 10920724719606218145800) (lf 10201636888) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 106115557171377) (lf 12765570287955624935450)) (node (node (lf 100615582834835) (lf 3490067) (lf 100615582834835) (lf 100615582834835)) (node (lf 3288719399) (lf 16644104312) (lf 3288719399) (lf 3288719399)) (lf 127007083520195) (lf 999920078052524192)) (node (node (lf 6241361941) (lf 3309881) (lf 6241361941) (lf 6241361941)) (node (lf 103915996881045) (lf 100067638165556) (lf 103915996881045) (lf 103915996881045)) (lf 5436448837) (lf 136904835899561))) (node (node (node (lf 1122439) (lf 132507192090831) (lf 1122439) (lf 1122439)) (node (lf 125905692598437) (lf 3391851) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548349) (lf 138553766936676) (lf 1548349) (lf 1548349)) (lf 1761367)) (node (node (lf 1812127763) (lf 901214) (lf 1812127763) (lf 1812127763)) (node (lf 8560081976655523119240) (lf 14362386518) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644392003) (lf 68725718556701)) (node (node (lf 31337759301653) (lf 3195163) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819226791) (lf 13422960712) (lf 12819226791) (lf 12819226791)) (lf 1477224663142154308) (lf 1603340847750594628)) (node (node (lf 4228128799) (lf 3547567) (lf 4228128799) (lf 4228128799)) (node (lf 11437260579666835849238) (lf 116560447045686) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8707854109071898132676) (lf 59930565173323))) (node (node (node (lf 237573) (lf 1657386792662171696) (lf 237573) (lf 237573)) (node (lf 56628540203047) (lf 3391859) (lf 56628540203047) (lf 56628540203047)) (lf 106115557138605) (lf 122060220711062)) (node (node (lf 46731190542357) (lf 138555110064320) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816082649251) (lf 1187847) (lf 102816082649251) (lf 102816082649251)) (lf 55531042086981) (lf 16980353181)) (node (node (lf 119309428007061) (lf 3227943) (lf 119309428007061) (lf 119309428007061)) (node (lf 132504104607913) (lf 16644186232) (lf 132504104607913) (lf 132504104607913)) (lf 8560262142083443769540) (lf 61029808365607)) (node (node (lf 14966579351) (lf 3195211) (lf 14966579351) (lf 14966579351)) (node (lf 66524279136281) (lf 128655343566906) (lf 66524279136281) (lf 66524279136281)) (lf 14966972619) (lf 62129722712109)))) (node (node (node (node (lf 286739) (lf 130307900350637) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 3539287) (lf 2886000675) (lf 2886000675)) (node (lf 101716973658265) (lf 131954818023496) (lf 101716973658265) (lf 101716973658265)) (lf 5839167571)) (node (node (lf 385055) (lf 25233924152) (lf 385055) (lf 385055)) (node (lf 26940786663461) (lf 3506557) (lf 26940786663461) (lf 26940786663461)) (lf 106115691372703) (lf 136903761928345)) (node (node (lf 1237015) (lf 3178765) (lf 1237015) (lf 1237015)) (node (lf 11879686315) (lf 14362402902) (lf 11879686315) (lf 11879686315)) (lf 47833655337027) (lf 1004422578034032798)) (node (node (lf 837756402579759250) (lf 3473717) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 29140480991253) (lf 102265856147496) (lf 29140480991253) (lf 29140480991253)) (lf 129207314784459) (lf 128108608659657))) (node (node (node (lf 172037) (lf 62129856897071) (lf 172037) (lf 172037)) (node (lf 55528894308389) (lf 3375461) (lf 55528894308389) (lf 55528894308389)) (node (lf 33539064487963) (lf 136353804124246) (lf 33539064487963) (lf 33539064487963)) (lf 1531270608053633044)) (node (node (lf 270353) (lf 2072701) (lf 270353) (lf 270353)) (node (lf 92919941079177) (lf 12080685108) (lf 92919941079177) (lf 92919941079177)) (lf 12953526449) (lf 14832853195)) (node (node (lf 118209782161559) (lf 3227925) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243499) (lf 10201735192) (lf 4228243499) (lf 4228243499)) (lf 118211393151171) (lf 6778806307)) (node (node (lf 10537361557) (lf 3506491) (lf 10537361557) (lf 10537361557)) (node (lf 101167217803412) (lf 116560312827956) (lf 101167217803412) (lf 101167217803412)) (lf 7315497029) (lf 132506789159081))) (node (node (node (lf 1122313) (lf 131407411994831) (lf 1122313) (lf 1122313)) (node (lf 8412490009117514285188) (lf 3342701) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 68723570860077) (lf 138553901154406) (lf 68723570860077) (lf 68723570860077)) (lf 52232641372183)) (node (node (lf 82814444134824463330082835) (lf 7382745150) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1400875) (lf 15301910628) (lf 1400875) (lf 1400875)) (lf 13624729795) (lf 12839492372788570325020)) (node (node (lf 10330428900450345598984) (lf 3178785) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1450033) (lf 14362484822) (lf 1450033) (lf 1450033)) (lf 1477224663142154248) (lf 1603340847750348836)) (node (node (lf 6375596059) (lf 3227973) (lf 6375596059) (lf 6375596059)) (node (lf 105015642742935) (lf 126456051843126) (lf 105015642742935) (lf 105015642742935)) (lf 7449747535) (lf 13355938164705535475754))) (node (node (node (lf 9887797121271134814212) (lf 1657386792527724592) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 96218610196643) (lf 3539315) (lf 96218610196643) (lf 96218610196643)) (lf 139100905971869) (lf 119311441764505)) (node (node (lf 83418980732527781374738436) (lf 3219847) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1053937981860438178) (lf 10201653272) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 112713432342723) (lf 1826911)) (node (node (lf 7969822186296669536392) (lf 3457321) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8855301943827363070096) (lf 98966247473176) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 8560262142083443769480) (lf 1612349146651181094)) (node (node (lf 1297054836638056464) (lf 3490125) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 66524279021593) (lf 13423345736) (lf 66524279021593) (lf 66524279021593)) (lf 16040845519) (lf 68726792478797)))) (node (node (node (node (lf 1204357) (lf 139104127590605) (lf 1204357) (lf 1204357)) (node (lf 6644129827) (lf 3490139) (lf 6644129827) (lf 6644129827)) (node (lf 136902151184553) (lf 119860995244116) (lf 136902151184553) (lf 136902151184553)) (lf 6107619411)) (node (node (lf 1302673) (lf 16712016089) (lf 1302673) (lf 1302673)) (node (lf 26940786663433) (lf 1105925) (lf 26940786663433) (lf 26940786663433)) (lf 864796144299327646) (lf 52233044189259)) (node (node (lf 47830836387863) (lf 3293453) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879686309) (lf 15301927012) (lf 11879686309) (lf 11879686309)) (lf 56630687899719) (lf 1827025)) (node (node (lf 2214830107) (lf 3408183) (lf 2214830107) (lf 2214830107)) (node (lf 33538661720085) (lf 117659019165736) (lf 33538661720085) (lf 33538661720085)) (lf 981897982156300482) (lf 132506789404841))) (node (node (node (lf 1220741) (lf 61030076833871) (lf 1220741) (lf 1220741)) (node (lf 88255274414894044026257412) (lf 3506533) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11584834534455804051482) (lf 128657491050586) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 119311307415701)) (node (node (lf 1319057) (lf 208915598639164) (lf 1319057) (lf 1319057)) (node (lf 101716168335497) (lf 12483338298) (lf 101716168335497) (lf 101716168335497)) (lf 1597507) (lf 999920078253801626)) (node (node (lf 118209782210711) (lf 3227927) (lf 118209782210711) (lf 118209782210711)) (node (lf 7449600047) (lf 12080783412) (lf 7449600047) (lf 7449600047)) (lf 7896134315035445444742) (lf 7181459523)) (node (node (lf 12684894365) (lf 3277117) (lf 12684894365) (lf 12684894365)) (node (lf 34638441930791) (lf 126455917625396) (lf 34638441930791) (lf 34638441930791)) (lf 13758980293) (lf 8855486620552901755048))) (node (node (node (lf 79791760605864921497911300) (lf 1080995317913600174) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 25841275035683) (lf 3375473) (lf 25841275035683) (lf 25841275035683)) (node (lf 11658617006051033448476) (lf 136355548954736) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 1540282755446259734)) (node (node (lf 84672462880915) (lf 16980582593) (lf 84672462880915) (lf 84672462880915)) (node (lf 10994520702001000833058) (lf 15704563818) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 46734143692867) (lf 14832853149)) (node (node (lf 101715094462613) (lf 3457315) (lf 101715094462613) (lf 101715094462613)) (node (lf 11216124826914795126800) (lf 15302008932) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 128106595147973) (lf 130307497435301)) (node (node (lf 10805829787) (lf 3227975) (lf 10805829787) (lf 10805829787)) (node (lf 855785096552431766) (lf 138550679928886) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449731143) (lf 16040960235))) (node (node (node (lf 1417349) (lf 16175177961) (lf 1417349) (lf 1417349)) (node (lf 127005338443943) (lf 3424633) (lf 127005338443943) (lf 127005338443943)) (lf 9298010295745849426076) (lf 136903762043081)) (node (node (lf 117108257235091) (lf 3326211) (lf 117108257235091) (lf 117108257235091)) (node (lf 1417261) (lf 12080701492) (lf 1417261) (lf 1417261)) (lf 125907840311491) (lf 6376087631)) (node (node (lf 32437539397651) (lf 3195179) (lf 32437539397651) (lf 32437539397651)) (node (lf 3557187603) (lf 109961363914776) (lf 3557187603) (lf 3557187603)) (lf 50032947060803) (lf 131407277777095)) (node (node (lf 10805829785) (lf 3342673) (lf 10805829785) (lf 10805829785)) (node (lf 101717107974313) (lf 15302393956) (lf 101717107974313) (lf 101717107974313)) (lf 62127843418185) (lf 62129722662957)))) (node (node (node (node (lf 1335431) (lf 9298240007368015970476) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 3211615) (lf 11476983971) (lf 11476983971)) (node (lf 9150449853405433594024) (lf 131955623329876) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 6107586579)) (node (node (lf 1433735) (lf 136904768684216) (lf 1433735) (lf 1433735)) (node (lf 89462576903014139050622984) (lf 1187845) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691421857) (lf 52232909905995)) (node (node (lf 84022336846697872777953286) (lf 3244303) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15906218149) (lf 15704580202) (lf 15906218149) (lf 15906218149)) (lf 98531217785703672605851654) (lf 1810641)) (node (node (lf 2214830101) (lf 3522871) (lf 2214830101) (lf 2214830101)) (node (lf 11363464594523139899412) (lf 128654135607336) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1679437) (lf 136905372803301))) (node (node (node (lf 73735) (lf 7449927759) (lf 73735) (lf 73735)) (node (lf 99517413499043) (lf 3424615) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819341499) (lf 126459138850916) (lf 12819341499) (lf 12819341499)) (lf 120960776315028)) (node (node (lf 1543675923) (lf 16980484317) (lf 1543675923) (lf 1543675923)) (node (lf 128105521160357) (lf 13422862408) (lf 128105521160357) (lf 128105521160357)) (lf 6644342851) (lf 51133398294557)) (node (node (lf 7896026205551489900678) (lf 3473689) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16040468655) (lf 12483436602) (lf 16040468655) (lf 16040468655)) (lf 44535120453701) (lf 59930162520133)) (node (node (lf 14832607389) (lf 3244351) (lf 14832607389) (lf 14832607389)) (node (lf 34638307581975) (lf 138550545711156) (lf 34638307581975) (lf 34638307581975)) (lf 15906513101) (lf 1925227))) (node (node (node (lf 7379454313395251101828) (lf 62129856946225) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 56628003282983) (lf 3482023) (lf 56628003282983) (lf 56628003282983)) (lf 106115557187741) (lf 122060287959238)) (node (node (lf 29139004465171) (lf 2040049) (lf 29139004465171) (lf 29139004465171)) (node (lf 129204361732267) (lf 16644087928) (lf 129204361732267) (lf 129204361732267)) (lf 55531042021443) (lf 14832804045)) (node (node (lf 101715094462601) (lf 3227941) (lf 101715094462601) (lf 101715094462601)) (node (lf 132503030849705) (lf 15704662122) (lf 132503030849705) (lf 132503030849705)) (lf 128107668906181) (lf 129757741613220)) (node (node (lf 10671579287) (lf 3457353) (lf 10671579287) (lf 10671579287)) (node (lf 31339772813337) (lf 117660227125306) (lf 31339772813337) (lf 31339772813337)) (lf 14027448519) (lf 1941613))) (node (node (node (lf 1679533) (lf 16175145137) (lf 1679533) (lf 1679533)) (node (lf 127005875298467) (lf 3539321) (lf 127005875298467) (lf 127005875298467)) (lf 4228341791) (lf 16711885013)) (node (node (lf 99516339658901) (lf 3482023) (lf 99516339658901) (lf 99516339658901)) (node (lf 7315234859) (lf 12483354682) (lf 7315234859) (lf 7315234859)) (lf 125908377215173) (lf 12913148743045081579550)) (node (node (lf 10404224882845128286226) (lf 3178801) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959840803) (lf 125354526933016) (lf 3959840803) (lf 3959840803)) (lf 12175256455500821782594) (lf 130857454854342)) (node (node (lf 12953329821) (lf 3473749) (lf 12953329821) (lf 12953329821)) (node (lf 106115288719513) (lf 16644571256) (lf 106115288719513) (lf 106115288719513)) (lf 14027448525) (lf 68726792429613))))) (node (node (node (node (node (lf 286725) (lf 132507057873069) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 3424599) (lf 2885984291) (lf 2885984291)) (node (lf 106115288703145) (lf 125357748158536) (lf 106115288703145) (lf 106115288703145)) (lf 132505178579145)) (node (node (lf 253959) (lf 203416228479026) (lf 253959) (lf 253959)) (node (lf 8486322024707362447494) (lf 3416479) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691405487) (lf 16711885001)) (node (node (lf 7822122132367603810436) (lf 3211529) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7315234853) (lf 14227767303) (lf 7315234853) (lf 7315234853)) (lf 8412670172895966150788) (lf 14967038111)) (node (node (lf 120407060603027) (lf 3375413) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339638579221) (lf 138548666662936) (lf 31339638579221) (lf 31339638579221)) (lf 129206509478091) (lf 130857387475110))) (node (node (node (lf 873787397950718084) (lf 7584211051) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894275619) (lf 3195235) (lf 55528894275619) (lf 55528894275619)) (node (lf 34638710399027) (lf 126458199326806) (lf 34638710399027) (lf 34638710399027)) (lf 51132995510293)) (node (node (lf 927837191354318982) (lf 1925307) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10920724719606218129416) (lf 11274616837) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 12953559225) (lf 12765561280206010400794)) (node (node (lf 118207768879251) (lf 3522835) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228259887) (lf 16912449543) (lf 4228259887) (lf 4228259887)) (lf 118211393167559) (lf 6913040483)) (node (node (lf 6241624093) (lf 3359035) (lf 6241624093) (lf 6241624093)) (node (lf 846777897163456660) (lf 102266661453876) (lf 846777897163456660) (lf 846777897163456660)) (lf 6241787981) (lf 128108474212521))) (node (node (node (lf 1237127) (lf 132507192090799) (lf 1237127) (lf 1237127)) (node (lf 125906229469349) (lf 3441003) (lf 125906229469349) (lf 125906229469349)) (node (lf 33539064504365) (lf 128658296356966) (lf 33539064504365) (lf 33539064504365)) (lf 52232641470535)) (node (node (lf 3422740499) (lf 901182) (lf 3422740499) (lf 3422740499)) (node (lf 8560118005452542083208) (lf 14630469637) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 97322144410151951708749891) (lf 12839352759550854397980)) (node (node (lf 10330320810210796666888) (lf 3244315) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16040452263) (lf 14227767313) (lf 16040452263) (lf 16040452263)) (lf 12101424440460528091144) (lf 1603340847750594596)) (node (node (lf 6375612447) (lf 3457347) (lf 6375612447) (lf 6375612447)) (node (lf 11437260579116744491030) (lf 117659958689846) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1695823) (lf 59930565173291))) (node (node (node (lf 368669) (lf 13577312605488510795824) (lf 368669) (lf 368669)) (node (lf 88858040197222780681601030) (lf 3424627) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115557138589) (lf 14564384981)) (node (node (lf 46732801155093) (lf 3162371) (lf 46732801155093) (lf 46732801155093)) (node (lf 129204361715875) (lf 1105937) (lf 129204361715875) (lf 129204361715875)) (lf 97926090784102505085681668) (lf 139103053717709)) (node (node (lf 6789122479188201341064) (lf 3309863) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7084346957107568115856) (lf 16912449553) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7969930299079227113608) (lf 56631493189671)) (node (node (lf 14966841503) (lf 3244363) (lf 14966841503) (lf 14966841503)) (node (lf 31339638497305) (lf 131953878499386) (lf 31339638497305) (lf 31339638497305)) (lf 16040714443) (lf 68726792478821)))) (node (node (node (node (lf 548883) (lf 139104396091621) (lf 548883) (lf 548883)) (node (lf 3422871587) (lf 3359067) (lf 3422871587) (lf 3422871587)) (node (lf 136901614280873) (lf 136352864600136) (lf 136901614280873) (lf 136901614280873)) (lf 6107603027)) (node (node (lf 647199) (lf 25233924152) (lf 647199) (lf 647199)) (node (lf 31338833174565) (lf 3539325) (lf 31338833174565) (lf 31338833174565)) (lf 105015911309487) (lf 9150562459341049888920)) (node (node (lf 30238247673875) (lf 3195149) (lf 30238247673875) (lf 30238247673875)) (node (lf 11611234469) (lf 14630469639) (lf 11611234469) (lf 11611234469)) (lf 56629748359235) (lf 1827037)) (node (node (lf 981871590655615122) (lf 3506485) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538930286629) (lf 12886278184) (lf 33538930286629) (lf 33538930286629)) (lf 120410416439491) (lf 128108608659625))) (node (node (node (lf 303109) (lf 7584211023) (lf 303109) (lf 303109)) (node (lf 55528894341157) (lf 3391845) (lf 55528894341157) (lf 55528894341157)) (node (lf 34638576115755) (lf 138552827412566) (lf 34638576115755) (lf 34638576115755)) (lf 12544200348022960848916)) (node (node (lf 401425) (lf 68726792364093) (lf 401425) (lf 401425)) (node (lf 128104447402149) (lf 12214255621) (lf 128104447402149) (lf 128104447402149)) (lf 12953526433) (lf 14832853147)) (node (node (lf 100615985488019) (lf 3277077) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449468971) (lf 11274616849) (lf 7449468971) (lf 7449468971)) (lf 127007486173379) (lf 7181492323)) (node (node (lf 12684861595) (lf 3522875) (lf 12684861595) (lf 12684861595)) (node (lf 103366241058964) (lf 117659824472116) (lf 103366241058964) (lf 103366241058964)) (lf 7315628109) (lf 136904835670185))) (node (node (node (lf 40134926082057) (lf 131407411994799) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526040113556504708) (lf 3285391) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 68723570860061) (lf 131957099724906) (lf 68723570860061) (lf 68723570860061)) (lf 1540282755446358086)) (node (node (lf 10134659219) (lf 7382745150) (lf 10134659219) (lf 10134659219)) (node (lf 58827831877675) (lf 15435874309) (lf 58827831877675) (lf 58827831877675)) (lf 111063963566275) (lf 14832853205)) (node (node (lf 10330428900450345582600) (lf 3211553) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 62125695688745) (lf 14630469649) (lf 62125695688745) (lf 62125695688745)) (lf 1477224663142137864) (lf 130307766132933)) (node (node (lf 4228112407) (lf 3342661) (lf 4228112407) (lf 4228112407)) (node (lf 104465954168998) (lf 128655075131446) (lf 104465954168998) (lf 104465954168998)) (lf 6375989323) (lf 13355938164705535279146))) (node (node (node (lf 1286289) (lf 16175194349) (lf 1286289) (lf 1286289)) (node (lf 100616656707747) (lf 3252619) (lf 100616656707747) (lf 100616656707747)) (lf 9298023808194401697964) (lf 14564384969)) (node (node (lf 83418980840616371454885892) (lf 3227907) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1053944579064430763) (lf 11274616839) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 117111478853827) (lf 52232909938767)) (node (node (lf 7969822190145161576584) (lf 3506473) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3691421747) (lf 100065759117336) (lf 3691421747) (lf 3691421747)) (lf 8560262142083443753096) (lf 1612345298024710182)) (node (node (lf 88521357631641) (lf 3457359) (lf 88521357631641) (lf 88521357631641)) (node (lf 11511025036863824265240) (lf 14228652116) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 8781650092566125297862) (lf 68726792478765)))) (node (node (node (node (lf 1335429) (lf 139104127590573) (lf 1335429) (lf 1335429)) (node (lf 87650737709102135901454371) (lf 3195229) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 136902151184537) (lf 125358553464916) (lf 136902151184537) (lf 136902151184537)) (lf 5839151171)) (node (node (lf 1433745) (lf 16712016057) (lf 1433745) (lf 1433745)) (node (lf 31338833174537) (lf 1089543) (lf 31338833174537) (lf 31338833174537)) (lf 864796144299262110) (lf 52233044189211)) (node (node (lf 47832447000599) (lf 3326221) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685025453) (lf 15435874311) (lf 12685025453) (lf 12685025453)) (lf 56630687883331) (lf 1826977)) (node (node (lf 1946378261) (lf 3424567) (lf 1946378261) (lf 1946378261)) (node (lf 11363464596172608782372) (lf 119858042454056) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1053955576194228418) (lf 136904835915977))) (node (node (node (lf 1351813) (lf 61030076833839) (lf 1351813) (lf 1351813)) (node (lf 95119098552483) (lf 3539301) (lf 95119098552483) (lf 95119098552483)) (node (lf 11584834534455803985946) (lf 131956025983066) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 121510330671253)) (node (node (lf 1450129) (lf 1711436585126035516) (lf 1450129) (lf 1450129)) (node (lf 128105521160359) (lf 1572869) (lf 128105521160359) (lf 128105521160359)) (lf 4765294659) (lf 1810525)) (node (node (lf 6715326495144419672198) (lf 3277079) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11879702699) (lf 12214255633) (lf 11879702699) (lf 11879702699)) (lf 8486430125394151096454) (lf 7181459491)) (node (node (lf 14832378013) (lf 3309885) (lf 14832378013) (lf 14832378013)) (node (lf 34638441930775) (lf 128654940913716) (lf 34638441930775) (lf 34638441930775)) (lf 14832738507) (lf 9150634525732254580904))) (node (node (node (lf 110512261243017) (lf 1080995317645164718) (lf 110512261243017) (lf 110512261243017)) (node (lf 30239321546787) (lf 3408241) (lf 30239321546787) (lf 30239321546787)) (node (lf 11658900734477227884572) (lf 138554572243056) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 12617996332616565440534)) (node (node (lf 1220629) (lf 2072817) (lf 1220629) (lf 1220629)) (node (lf 10994736874783114616866) (lf 16107044869) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55530236715075) (lf 121510733455565)) (node (node (lf 119307280507029) (lf 3522851) (lf 119307280507029) (lf 119307280507029)) (node (lf 11216124826914660876304) (lf 15435874321) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 119311039013063) (lf 129757943210180)) (node (node (lf 10805829783) (lf 3342663) (lf 10805829783) (lf 10805829783)) (node (lf 104465886920854) (lf 12886425658) (lf 104465886920854) (lf 104465886920854)) (lf 7449862223) (lf 15906726059))) (node (node (node (lf 1679493) (lf 16175177937) (lf 1679493) (lf 1679493)) (node (lf 127005875314855) (lf 3449251) (lf 127005875314855) (lf 127005875314855)) (lf 1564735) (lf 119311441666201)) (node (node (lf 99516339626131) (lf 3350935) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288703019) (lf 12214255623) (lf 3288703019) (lf 3288703019)) (lf 125908377182403) (lf 6376087583)) (node (node (lf 50031738724379) (lf 3244331) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959873587) (lf 116558433779736) (lf 3959873587) (lf 3959873587)) (lf 58829979623499) (lf 131407277777063)) (node (node (lf 12953329823) (lf 3375445) (lf 12953329823) (lf 12953329823)) (node (lf 101717107974297) (lf 15436611686) (lf 101717107974297) (lf 101717107974297)) (lf 12396576851988690042896) (lf 68727060930637)))) (node (node (node (node (lf 1597575) (lf 9298226494919463764140) (lf 1597575) (lf 1597575)) (node (lf 93469629776035) (lf 3277151) (lf 93469629776035) (lf 93469629776035)) (node (lf 9150449853405433594008) (lf 136353669906516) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 1744981)) (node (node (lf 1695879) (lf 2072811) (lf 1695879) (lf 1695879)) (node (lf 10920724719606218145828) (lf 1089553) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 12953575613) (lf 52232909905947)) (node (node (lf 84023517438318590189256710) (lf 3260687) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15906349229) (lf 16107044871) (lf 15906349229) (lf 15906349229)) (lf 98531217821735768159698950) (lf 1810593)) (node (node (lf 4093911069) (lf 3178809) (lf 4093911069) (lf 4093911069)) (node (lf 11363464596172608667668) (lf 131952670539816) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5167996997) (lf 132506789388489))) (node (node (node (lf 188423) (lf 7449927727) (lf 188423) (lf 188423)) (node (lf 125905692565667) (lf 3457383) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819325099) (lf 128658162139236) (lf 12819325099) (lf 12819325099)) (lf 118761551593620)) (node (node (lf 1812111379) (lf 16980484285) (lf 1812111379) (lf 1812111379)) (node (lf 128104984289417) (lf 14227767301) (lf 128104984289417) (lf 128104984289417)) (lf 5033746499) (lf 68725718605901)) (node (node (lf 7896026205551422750854) (lf 3490073) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11745452199) (lf 1572881) (lf 11745452199) (lf 11745452199)) (lf 40136939708425) (lf 59930162520101)) (node (node (lf 8117414157133615939732) (lf 3277119) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11437260579666835947558) (lf 102266795671606) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14832738501) (lf 61030211084387))) (node (node (node (lf 237585) (lf 62129856716849) (lf 237585) (lf 237585)) (node (lf 56628540153895) (lf 3506545) (lf 56628540153895) (lf 56628540153895)) (lf 139101174472891) (lf 122060287959190)) (node (node (lf 46731190509587) (lf 16712081601) (lf 46731190509587) (lf 46731190509587)) (node (lf 102815948431523) (lf 16912449541) (lf 102815948431523) (lf 102815948431523)) (lf 46734412161093) (lf 16980353237)) (node (node (lf 119307280507017) (lf 3309861) (lf 119307280507017) (lf 119307280507017)) (node (lf 106114751766697) (lf 16107044881) (lf 106114751766697) (lf 106114751766697)) (lf 128106595131529) (lf 1062977070777794724)) (node (node (lf 12819095707) (lf 3490121) (lf 12819095707) (lf 12819095707)) (node (lf 66524279136309) (lf 119859250413626) (lf 66524279136309) (lf 66524279136309)) (lf 14966989007) (lf 62129722712165))) (node (node (node (lf 918828892453732484) (lf 8892402629997261095088) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 127005875364007) (lf 3187075) (lf 127005875364007) (lf 127005875364007)) (lf 4228309039) (lf 14564368537)) (node (node (lf 117108525703317) (lf 3514795) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288703013) (lf 1572871) (lf 3288703013) (lf 3288703013)) (lf 125908377247941) (lf 14967070935)) (node (node (lf 10404368998033204142098) (lf 3211569) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959840787) (lf 126454038577176) (lf 3959840787) (lf 3959840787)) (lf 12175328513094859710530) (lf 130857454854310)) (node (node (lf 12953329817) (lf 3490133) (lf 12953329817) (lf 12953329817)) (node (lf 136902151184567) (lf 16913006716) (lf 136902151184567) (lf 136902151184567)) (lf 14027448521) (lf 110016382146554406048989228))))) (node (node (node (node (node (lf 548869) (lf 139104127639781) (lf 548869) (lf 548869)) (node (lf 3422855203) (lf 3473751) (lf 3422855203) (lf 3422855203)) (node (lf 106115288703129) (lf 126457259802696) (lf 106115288703129) (lf 106115288703129)) (lf 16174948553)) (node (node (lf 385031) (lf 2039929) (lf 385031) (lf 385031)) (node (lf 8486322024707295297670) (lf 3441021) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691405471) (lf 14564270233)) (node (node (lf 7822230220957683957892) (lf 3227913) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7315365933) (lf 14228185172) (lf 7315365933) (lf 7315365933)) (lf 8412670172896167501956) (lf 122610245099727)) (node (node (lf 102815008776339) (lf 3391797) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538661834789) (lf 98967321215016) (lf 33538661834789) (lf 33538661834789)) (lf 120410282221763) (lf 132506789404901))) (node (node (node (lf 1089541) (lf 7584211047) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 3228003) (lf 29140078370853) (lf 29140078370853)) (node (lf 34638710399019) (lf 128657222615126) (lf 34638710399019) (lf 34638710399019)) (lf 1531274456545771588)) (node (node (lf 1187857) (lf 1794235) (lf 1187857) (lf 1187857)) (node (lf 97318121824421) (lf 11275378728) (lf 97318121824421) (lf 97318121824421)) (lf 12953559217) (lf 12765570287405265141786)) (node (node (lf 100615985504407) (lf 3178773) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449485359) (lf 16912539772) (lf 7449485359) (lf 7449485359)) (lf 127007486189767) (lf 7181475939)) (node (node (lf 85837127663781805736280084) (lf 3391803) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103366442524836) (lf 12886376500) (lf 103366442524836) (lf 103366442524836)) (lf 7315529805) (lf 136905372803273))) (node (node (node (lf 1368199) (lf 132507192058063) (lf 1368199) (lf 1368199)) (node (lf 125906229502117) (lf 3457387) (lf 125906229502117) (lf 125906229502117)) (node (lf 33539064504349) (lf 131956831289446) (lf 33539064504349) (lf 33539064504349)) (lf 52232641470487)) (node (node (lf 5570224147) (lf 770110) (lf 5570224147) (lf 5570224147)) (node (lf 8560118009301034123400) (lf 14630821978) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13356277955) (lf 12839492372788973043740)) (node (node (lf 10330428900450345598996) (lf 3277083) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16040583343) (lf 14228267092) (lf 16040583343) (lf 16040583343)) (lf 12101424440460528091144) (lf 1603336999258325028)) (node (node (lf 2080595991) (lf 3178821) (lf 2080595991) (lf 2080595991)) (node (lf 105015777091735) (lf 119858981978166) (lf 105015777091735) (lf 105015777091735)) (lf 5436465223) (lf 61030076801067))) (node (node (node (lf 630813) (lf 13577312605488510795824) (lf 630813) (lf 630813)) (node (lf 88859811084653856798556166) (lf 3473779) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139101174472885) (lf 119311441764553)) (node (node (lf 46732801187861) (lf 3187075) (lf 46732801187861) (lf 46732801187861)) (node (lf 129205167022243) (lf 1187975) (lf 129205167022243) (lf 129205167022243)) (lf 97926681079912863791333380) (lf 139103053717661)) (node (node (lf 7969714099905612644488) (lf 3408169) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8855234388183685070992) (lf 16912621692) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8560226109437932765320) (lf 61029808136231)) (node (node (lf 8191210140627843104918) (lf 3293515) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 66524279119913) (lf 136351925076026) (lf 66524279119913) (lf 66524279119913)) (lf 14966972615) (lf 59930565189709)))) (node (node (node (node (lf 548899) (lf 132507057823949) (lf 548899) (lf 548899)) (node (lf 6644097059) (lf 3391835) (lf 6644097059) (lf 6644097059)) (node (lf 136901614280857) (lf 138551887888456) (lf 136901614280857) (lf 136901614280857)) (lf 5704933443)) (node (node (lf 647215) (lf 25233924152) (lf 647215) (lf 647215)) (node (lf 22542605918217) (lf 3383707) (lf 22542605918217) (lf 22542605918217)) (lf 105015911309471) (lf 1794139)) (node (node (lf 47830433718291) (lf 3244301) (lf 47830433718291) (lf 47830433718291)) (node (lf 12684992683) (lf 14630838362) (lf 12684992683) (lf 12684992683)) (lf 47834058006599) (lf 14967087265)) (node (node (lf 981886983952629915) (lf 3522869) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33538930286613) (lf 109962437656616) (lf 33538930286613) (lf 33538930286613)) (lf 129206509461699) (lf 136905372803303))) (node (node (node (lf 565253) (lf 7584210991) (lf 565253) (lf 565253)) (node (lf 88253503491431971867082756) (lf 3424613) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 34638576115739) (lf 125358956118106) (lf 34638576115739) (lf 34638576115739)) (lf 1531274456545656852)) (node (node (lf 663569) (lf 208915598770268) (lf 663569) (lf 663569)) (node (lf 97318121824393) (lf 12214902838) (lf 97318121824393) (lf 97318121824393)) (lf 12953460897) (lf 14967070923)) (node (node (lf 118208171532435) (lf 3162391) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228243495) (lf 11275477032) (lf 4228243495) (lf 4228243495)) (lf 127008023044291) (lf 6913024067)) (node (node (lf 14832345243) (lf 3178813) (lf 14832345243) (lf 14832345243)) (node (lf 846777897163456660) (lf 119858847760436) (lf 846777897163456660) (lf 846777897163456660)) (lf 100344827939109294114947140) (lf 9150666052579048063176))) (node (node (node (lf 79790579942186610048679940) (lf 1080995317913796814) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526040113757855876) (lf 3309935) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 68723570810925) (lf 136355146301546) (lf 68723570810925) (lf 68723570810925)) (lf 1540282755446358038)) (node (node (lf 10403094675) (lf 16980582641) (lf 10403094675) (lf 10403094675)) (node (lf 58827831894059) (lf 15436128358) (lf 58827831894059) (lf 58827831894059)) (lf 1613893) (lf 14832853197)) (node (node (lf 88520954929301) (lf 3277089) (lf 88520954929301) (lf 88520954929301)) (node (lf 62125695672361) (lf 14630920282) (lf 62125695672361) (lf 62125695672361)) (lf 114912455614661) (lf 130307766132901)) (node (node (lf 6375596055) (lf 3162439) (lf 6375596055) (lf 6375596055)) (node (lf 104465954168982) (lf 131953610063926) (lf 104465954168982) (lf 104465954168982)) (lf 7449731147) (lf 13355929156955920744490))) (node (node (node (lf 1417361) (lf 16175194345) (lf 1417361) (lf 1417361)) (node (lf 127004935774371) (lf 3375481) (lf 127004935774371) (lf 127004935774371)) (lf 9298023808194401697948) (lf 16711885015)) (node (node (lf 86321931657363) (lf 3260675) (lf 86321931657363) (lf 86321931657363)) (node (lf 1053944578930204834) (lf 11275395112) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125907571876035) (lf 6376087639)) (node (node (lf 7969822190145161560200) (lf 3522857) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959857203) (lf 102264782405656) (lf 3959857203) (lf 3959857203)) (lf 1663051) (lf 1612349146650951718)) (node (node (lf 10805829789) (lf 3178833) (lf 10805829789) (lf 10805829789)) (node (lf 11511308765289750265880) (lf 14362869846) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1712209) (lf 68727060930661)))) (node (node (node (node (lf 1597573) (lf 9298240007368016167116) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 3277149) (lf 11208532131) (lf 11208532131)) (node (lf 136901614182553) (lf 126458065109076) (lf 136901614182553) (lf 136901614182553)) (lf 5839151123)) (node (node (lf 1695889) (lf 16711884985) (lf 1695889) (lf 1695889)) (node (lf 31339370061861) (lf 1106053) (lf 31339370061861) (lf 31339370061861)) (lf 860289795624386718) (lf 51133398278219)) (node (node (lf 47832446984211) (lf 3162383) (lf 47832446984211) (lf 47832446984211)) (node (lf 15906250925) (lf 15436144742) (lf 15906250925) (lf 15906250925)) (lf 56630687948871) (lf 14832836817)) (node (node (lf 4093878299) (lf 3473719) (lf 4093878299) (lf 4093878299)) (node (lf 11363464596172608782356) (lf 125355600674856) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1053962173398221003) (lf 136904835915945))) (node (node (node (lf 1613957) (lf 7449960527) (lf 1613957) (lf 1613957)) (node (lf 99517145063587) (lf 3359079) (lf 99517145063587) (lf 99517145063587)) (node (lf 11584825526706189451290) (lf 136354072559706) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 120960776315076)) (node (node (lf 1712273) (lf 2072813) (lf 1712273) (lf 1712273)) (node (lf 128104447402121) (lf 1572997) (lf 128104447402121) (lf 128104447402121)) (lf 5033730115) (lf 51133398294605)) (node (node (lf 7895918115861830975622) (lf 3408153) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879702695) (lf 12215001142) (lf 11879702695) (lf 11879702695)) (lf 8486466157489704943750) (lf 106993846205060452603936802)) (node (node (lf 12684861589) (lf 3162431) (lf 12684861589) (lf 12684861589)) (node (lf 34638307680295) (lf 131953475846196) (lf 34638307680295) (lf 34638307680295)) (lf 15906480331) (lf 9150666052579047833768))) (node (node (node (lf 6198790635083801870468) (lf 1974385) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56627600613411) (lf 3441009) (lf 56627600613411) (lf 56627600613411)) (node (lf 106115557187765) (lf 138555109113976) (lf 106115557187765) (lf 106115557187765)) (lf 119311441649815)) (node (node (lf 29138736029715) (lf 16980517057) (lf 29138736029715) (lf 29138736029715)) (node (lf 96218878664867) (lf 16107217008) (lf 96218878664867) (lf 96218878664867)) (lf 46734412128323) (lf 139103053766869)) (node (node (lf 101715631349911) (lf 3178789) (lf 101715631349911) (lf 101715631349911)) (node (lf 106114751783085) (lf 15436226662) (lf 106114751783085) (lf 106114751783085)) (lf 128107132035271) (lf 129757943210148)) (node (node (lf 12819112095) (lf 3408201) (lf 12819112095) (lf 12819112095)) (node (lf 1515577) (lf 109963645616186) (lf 1515577) (lf 1515577)) (lf 100949364644900102929465414) (lf 131407411765419))) (node (node (node (lf 1417373) (lf 16175177905) (lf 1417373) (lf 1417373)) (node (lf 100617059360931) (lf 3473785) (lf 100617059360931) (lf 100617059360931)) (lf 4228341815) (lf 136903762043033)) (node (node (lf 117108525670547) (lf 3416479) (lf 117108525670547) (lf 117108525670547)) (node (lf 3020251173) (lf 12214919222) (lf 3020251173) (lf 3020251173)) (lf 117111747322053) (lf 6376054863)) (node (node (lf 50031738740763) (lf 3260715) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691405347) (lf 117657945423896) (lf 3691405347) (lf 3691405347)) (lf 50033081278531) (lf 128108608413863)) (node (node (lf 106113677893785) (lf 3391829) (lf 106113677893785) (lf 106113677893785)) (node (lf 136901614297269) (lf 15705047146) (lf 136901614297269) (lf 136901614297269)) (lf 12396716465226540220432) (lf 68727060930605)))) (node (node (node (node (lf 1335443) (lf 9298240007367613317292) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 3318163) (lf 1351717) (lf 1351717)) (node (lf 9150449853405433495704) (lf 138552693194836) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 51132995625029)) (node (node (lf 1433759) (lf 2072795) (lf 1433759) (lf 1433759)) (node (lf 10920688686960707141640) (lf 1187973) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 12953575609) (lf 12765570287955625001034)) (node (node (lf 84023517546408279781031942) (lf 3293455) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8707709976289488486564) (lf 16107233392) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 113812943986883) (lf 1777873)) (node (node (lf 6241394717) (lf 3211577) (lf 6241394717) (lf 6241394717)) (node (lf 103916265447589) (lf 136350717116456) (lf 103916265447589) (lf 103916265447589)) (lf 6241755211) (lf 132506789388457))) (node (node (node (lf 319495) (lf 110620845065368920025317422) (lf 319495) (lf 319495)) (node (lf 125906229436579) (lf 3506535) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325083) (lf 131956697071716) (lf 12819325083) (lf 12819325083)) (lf 120960574849172)) (node (node (lf 3422724115) (lf 16980484285) (lf 3422724115) (lf 3422724115)) (node (lf 6789194545579406164104) (lf 14228168788) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5570617411) (lf 68725718605853)) (node (node (lf 1253401) (lf 3522841) (lf 1253401) (lf 1253401)) (node (lf 12819226795) (lf 1573009) (lf 12819226795) (lf 12819226795)) (lf 44535120453641) (lf 55531981545509)) (node (node (lf 1302559) (lf 3309887) (lf 1302559) (lf 1302559)) (node (lf 11437260579666835947542) (lf 12886392886) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 15906480325) (lf 61030211084363))) (node (node (node (lf 368657) (lf 62129722499121) (lf 368657) (lf 368657)) (node (lf 56628003266595) (lf 3539313) (lf 56628003266595) (lf 56628003266595)) (lf 103916399665325) (lf 118761685827734)) (node (node (lf 46732801122323) (lf 2040001) (lf 46732801122323) (lf 46732801122323)) (node (lf 129204227498147) (lf 16912523388) (lf 129204227498147) (lf 129204227498147)) (lf 55530505183301) (lf 14832803997)) (node (node (lf 119309428007063) (lf 3162407) (lf 119309428007063) (lf 119309428007063)) (node (lf 132503030833321) (lf 16107315312) (lf 132503030833321) (lf 132503030833321)) (lf 128107132035209) (lf 1892455)) (node (node (lf 14966579355) (lf 3539273) (lf 14966579355) (lf 14966579355)) (node (lf 31339772715033) (lf 125356808634426) (lf 31339772715033) (lf 31339772715033)) (lf 16040730831) (lf 68727060930667))) (node (node (node (lf 253969) (lf 811091) (lf 253969) (lf 253969)) (node (lf 6715398561535624495238) (lf 3219847) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 4228309023) (lf 136903762026697)) (node (node (lf 117110136316053) (lf 3547567) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094042157) (lf 1572999) (lf 4094042157) (lf 4094042157)) (lf 7822338331541218279556) (lf 14967070927)) (node (node (lf 87421711769747) (lf 3244337) (lf 87421711769747) (lf 87421711769747)) (node (lf 92484965266054652776169490) (lf 128653061865496) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 12175328519692063703115) (lf 1071984270166769830)) (node (node (lf 7084274890716363292816) (lf 3539285) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 101717107875993) (lf 116561655005256) (lf 101717107875993) (lf 101717107875993)) (lf 132505178595529) (lf 110016824868412175078228012))))) (node (node (node (node (node (lf 286727) (lf 130307900350669) (lf 286727) (lf 286727)) (node (lf 6644080675) (lf 3490135) (lf 6644080675) (lf 6644080675)) (node (lf 136902151184565) (lf 128656283091016) (lf 136902151184565) (lf 136902151184565)) (lf 8855378520966094717072)) (node (node (lf 647175) (lf 3080313) (lf 647175) (lf 647175)) (node (lf 1384489) (lf 3473789) (lf 1384489) (lf 1384489)) (lf 106115691372719) (lf 16711884953)) (node (node (lf 7822230220957885309060) (lf 3293449) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 97318390292645) (lf 14362001415) (lf 97318390292645) (lf 97318390292645)) (lf 1630279) (lf 122610245099679)) (node (node (lf 120407194820755) (lf 3424565) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538661834773) (lf 100066832859176) (lf 33538661834773) (lf 33538661834773)) (lf 129206375243971) (lf 136904835916005))) (node (node (node (lf 73733) (lf 62129856897103) (lf 73733) (lf 73733)) (node (lf 55528357437477) (lf 3309923) (lf 55528357437477) (lf 55528357437477)) (node (lf 34638710399003) (lf 131955757547606) (lf 34638710399003) (lf 34638710399003)) (lf 1531274456545771540)) (node (node (lf 139273) (lf 138554170359994) (lf 139273) (lf 139273)) (node (lf 101716168335525) (lf 12080021509) (lf 101716168335525) (lf 101716168335525)) (lf 12953559201) (lf 14967087323)) (node (node (lf 118208171548823) (lf 3195157) (lf 118208171548823) (lf 118208171548823)) (node (lf 3154468903) (lf 10200743953) (lf 3154468903) (lf 3154468903)) (lf 127008023060679) (lf 6778806339)) (node (node (lf 10805813403) (lf 3440955) (lf 10805813403) (lf 10805813403)) (node (lf 103366442524820) (lf 109963242962996) (lf 103366442524820) (lf 103366442524820)) (lf 6241755205) (lf 136905372803241))) (node (node (node (lf 1630343) (lf 132507192058031) (lf 1630343) (lf 1630343)) (node (lf 6641602578041397330052) (lf 3309933) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 68723570860085) (lf 136354877866086) (lf 68723570860085) (lf 68723570860085)) (lf 47834326425623)) (node (node (lf 5570256915) (lf 7382745150) (lf 5570256915) (lf 5570256915)) (node (lf 8560118009301034107016) (lf 15301640197) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624713411) (lf 12839492372788972978204)) (node (node (lf 10330428896601853558792) (lf 3490077) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8781505959783715651750) (lf 14362001425) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1477220814650114056) (lf 13134568224772871192612)) (node (node (lf 4228112411) (lf 3195205) (lf 4228112411) (lf 4228112411)) (node (lf 101717107859607) (lf 125356540198966) (lf 101717107859607) (lf 101717107859607)) (lf 6376005711) (lf 13355938164705535475786))) (node (node (node (lf 630829) (lf 1657386792661942320) (lf 630829) (lf 630829)) (node (lf 88859811120685952352403462) (lf 3506547) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 139100905971885) (lf 136903762043093)) (node (node (lf 83417800140907063963435012) (lf 3195139) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 837765199746654370) (lf 10200743943) (lf 837765199746654370) (lf 837765199746654370)) (lf 97926681115943859833552900) (lf 9298154428528259072156)) (node (node (lf 7969822190145161576596) (lf 3424553) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8855301943827497320592) (lf 92369177608216) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8560262138234951729288) (lf 1612349146651181126)) (node (node (lf 1318945) (lf 3342667) (lf 1318945) (lf 1318945)) (node (lf 66524279119897) (lf 138550948364346) (lf 66524279119897) (lf 66524279119897)) (lf 16040714439) (lf 59930565189677)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507057823917) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3422904355) (lf 3440987) (lf 3422904355) (lf 3422904355)) (node (lf 106115288604825) (lf 117661971955796) (lf 106115288604825) (lf 106115288604825)) (lf 5704933395)) (node (node (lf 9961593105864873607174) (lf 25233924152) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 31339370061863) (lf 57349) (lf 31339370061863) (lf 31339370061863)) (lf 864796144299327662) (lf 52233044189267)) (node (node (lf 30238650343447) (lf 3260685) (lf 30238650343447) (lf 30238650343447)) (node (lf 15906218155) (lf 15301640199) (lf 15906218155) (lf 15906218155)) (lf 56630151028807) (lf 1827033)) (node (node (lf 1286173) (lf 3359031) (lf 1286173) (lf 1286173)) (node (lf 31339638464533) (lf 116559507521576) (lf 31339638464533) (lf 31339638464533)) (lf 129207314768067) (lf 132506789404873))) (node (node (node (lf 1122437) (lf 7449960551) (lf 1122437) (lf 1122437)) (node (lf 88255274378863047984037892) (lf 3457381) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11584834534455804051498) (lf 126458467762266) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 121510599237829)) (node (node (lf 1187977) (lf 208915598770236) (lf 1187977) (lf 1187977)) (node (lf 128104984289447) (lf 12482723845) (lf 128104984289447) (lf 128104984289447)) (lf 7121298999747529801888) (lf 14967070875)) (node (node (lf 118209782145171) (lf 3211543) (lf 118209782145171) (lf 118209782145171)) (node (lf 7449468967) (lf 12080021521) (lf 7449468967) (lf 7449468967)) (lf 127008023109831) (lf 6913024035)) (node (node (lf 10805813397) (lf 3195197) (lf 10805813397) (lf 10805813397)) (node (lf 1499191) (lf 125356405981236) (lf 1499191) (lf 1499191)) (lf 14027432139) (lf 9150666052579048063144))) (node (node (node (lf 79791760533807327459983364) (lf 1080995317913796782) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 3342703) (lf 1368103) (lf 1368103)) (node (lf 68723570810909) (lf 138554169589866) (lf 68723570810909) (lf 68723570810909)) (lf 1540278906820018198)) (node (node (lf 10403111059) (lf 2072825) (lf 10403111059) (lf 10403111059)) (node (lf 58827831861283) (lf 15704342533) (lf 58827831861283) (lf 58827831861283)) (lf 42336097181763) (lf 16980353243)) (node (node (lf 84122774184073) (lf 3391779) (lf 84122774184073) (lf 84122774184073)) (node (lf 11215841098488869093392) (lf 15301640209) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 119310502125765) (lf 128108474179749)) (node (node (lf 6375858207) (lf 3211591) (lf 6375858207) (lf 6375858207)) (node (lf 101167352037526) (lf 136351656640566) (lf 101167352037526) (lf 101167352037526)) (lf 6375989319) (lf 13355938164155175485482))) (node (node (node (lf 1679505) (lf 16175194321) (lf 1679505) (lf 1679505)) (node (lf 100617059377319) (lf 3408249) (lf 100617059377319) (lf 100617059377319)) (lf 9298023808194401632412) (lf 14564384921)) (node (node (lf 99516071190675) (lf 3293443) (lf 99516071190675) (lf 99516071190675)) (node (lf 1053944579064422562) (lf 12080021511) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 117111747289283) (lf 52232909938719)) (node (node (lf 1269787) (lf 3162411) (lf 1269787) (lf 1269787)) (node (lf 3557187619) (lf 12886147096) (lf 3557187619) (lf 3557187619)) (lf 50033081294923) (lf 13208364209366475784230)) (node (node (lf 106113677910169) (lf 3211601) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115288719541) (lf 14631305306) (lf 106115288719541) (lf 106115288719541)) (lf 62127843434569) (lf 62129722662989)))) (node (node (node (node (lf 1204359) (lf 9298240007368016167084) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 3342685) (lf 11476967587) (lf 11476967587)) (node (lf 7084382990303170461848) (lf 128657088397396) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 6107586627)) (node (node (lf 1302663) (lf 136904835801273) (lf 1302663) (lf 1302663)) (node (lf 26940786647049) (lf 139269) (lf 26940786647049) (lf 26940786647049)) (lf 106115691421881) (lf 51133398278171)) (node (node (lf 47832447049751) (lf 3211535) (lf 47832447049751) (lf 47832447049751)) (node (lf 12684992677) (lf 15704342535) (lf 12684992677) (lf 12684992677)) (lf 98530627489893313900199942) (lf 1810649)) (node (node (lf 6241361947) (lf 3506487) (lf 6241361947) (lf 6241361947)) (node (lf 11363446580124630417428) (lf 126455112319016) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1053962173263995074) (lf 128108608430249))) (node (node (node (lf 1105927) (lf 7449960495) (lf 1105927) (lf 1105927)) (node (lf 125905424130211) (lf 3408231) (lf 125905424130211) (lf 125905424130211)) (node (lf 11584834533905444192282) (lf 138553095848026) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 990910679573102740)) (node (node (lf 1204243) (lf 2072765) (lf 1204243) (lf 1204243)) (node (lf 128104984289445) (lf 13422362629) (lf 128104984289445) (lf 128104984289445)) (lf 5570601027) (lf 68725718605909)) (node (node (lf 7896026202252887867526) (lf 3424537) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819243183) (lf 12482723857) (lf 12819243183) (lf 12819243183)) (lf 1646665) (lf 1876069)) (node (node (lf 14832345237) (lf 3211583) (lf 14832345237) (lf 14832345237)) (node (lf 34638307680279) (lf 136351522422836) (lf 34638307680279) (lf 34638307680279)) (lf 14027432133) (lf 9150666052578913616040))) (node (node (node (lf 7379382255801213173892) (lf 62129856946257) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 30239724216359) (lf 3457393) (lf 30239724216359) (lf 30239724216359)) (lf 106115557187757) (lf 122609976533143)) (node (node (lf 46730922074131) (lf 2072769) (lf 46730922074131) (lf 46730922074131)) (node (lf 102816082665643) (lf 16643981317) (lf 102816082665643) (lf 102816082665643)) (lf 55530505150531) (lf 121510733455517)) (node (node (lf 119307817394327) (lf 3195173) (lf 119307817394327) (lf 119307817394327)) (node (lf 106114751783081) (lf 15704342545) (lf 106114751783081) (lf 106114751783081)) (lf 128107132035269) (lf 127558718357668)) (node (node (lf 14966595743) (lf 3424585) (lf 14966595743) (lf 14966595743)) (node (lf 31339772813353) (lf 116560715481146) (lf 31339772813353) (lf 31339772813353)) (lf 14027448523) (lf 1071986469458493610))) (node (node (node (lf 1679517) (lf 16175145169) (lf 1679517) (lf 1679517)) (node (lf 127005338427555) (lf 3506553) (lf 127005338427555) (lf 127005338427555)) (lf 4228341807) (lf 14564368585)) (node (node (lf 117110136283283) (lf 3449251) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094009387) (lf 12482723847) (lf 4094009387) (lf 4094009387)) (lf 125907840344261) (lf 6376054815)) (node (node (lf 50031738707987) (lf 3309867) (lf 50031738707987) (lf 50031738707987)) (node (lf 3691405331) (lf 119856968712216) (lf 3691405331) (lf 3691405331)) (lf 58829979607107) (lf 131407143297191)) (node (node (lf 10805813401) (lf 3424597) (lf 10805813401) (lf 10805813401)) (node (lf 106115288719529) (lf 16107700336) (lf 106115288719529) (lf 106115288719529)) (lf 114912858317001) (lf 68726792429645)))) (node (node (node (node (lf 1597587) (lf 1957999) (lf 1597587) (lf 1597587)) (node (lf 29139809902627) (lf 3342687) (lf 29139809902627) (lf 29139809902627)) (node (lf 9150449853405299277976) (lf 119861129461846) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 51132995624981)) (node (node (lf 1695903) (lf 2072763) (lf 1695903) (lf 1695903)) (node (lf 10920724715757726105608) (lf 10200743941) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 12953575585) (lf 12765570287955625000986)) (node (node (lf 87421443301523) (lf 3326223) (lf 87421443301523) (lf 87421443301523)) (node (lf 1433647) (lf 16643981319) (lf 1433647) (lf 1433647)) (lf 118210990497987) (lf 1777825)) (node (node (lf 4093878293) (lf 3227961) (lf 4093878293) (lf 4093878293)) (node (lf 101716973625493) (lf 138549740404776) (lf 101716973625493) (lf 101716973625493)) (lf 7315497035) (lf 136904835899593))) (node (node (node (lf 581639) (lf 132507192090855) (lf 581639) (lf 581639)) (node (lf 99517413531813) (lf 3359083) (lf 99517413531813) (lf 99517413531813)) (node (lf 855787295844155546) (lf 136354743648356) (lf 855787295844155546) (lf 855787295844155546)) (lf 990910679573102740)) (node (node (lf 5570207763) (lf 7449862207) (lf 5570207763) (lf 5570207763)) (node (lf 8560118009301034123428) (lf 14362001413) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644359235) (lf 68725718556749)) (node (node (lf 13745439023113) (lf 3162395) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040452267) (lf 13422362641) (lf 16040452267) (lf 16040452267)) (lf 44535120437257) (lf 59930162274341)) (node (node (lf 2214846487) (lf 3350935) (lf 2214846487) (lf 2214846487)) (node (lf 11437233557518980268054) (lf 109963377180726) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 15906611405) (lf 61030211084331))) (node (node (node (lf 630801) (lf 1657386792662171728) (lf 630801) (lf 630801)) (node (lf 56628540137507) (lf 3359091) (lf 56628540137507) (lf 56628540137507)) (lf 103916399665309) (lf 999917878962077846)) (node (node (lf 29139004497941) (lf 1974465) (lf 29139004497941) (lf 29139004497941)) (node (lf 129205167038635) (lf 139271) (lf 129205167038635) (lf 129205167038635)) (lf 55531042054213) (lf 16980353229)) (node (node (lf 119307280490633) (lf 3211559) (lf 119307280490633) (lf 119307280490633)) (node (lf 132504104607917) (lf 16643981329) (lf 132504104607917) (lf 132504104607917)) (lf 128107668906121) (lf 61029808365639)) (node (node (lf 12819095703) (lf 3162443) (lf 12819095703) (lf 12819095703)) (node (lf 66524279136297) (lf 126456320278586) (lf 66524279136297) (lf 66524279136297)) (lf 13893198023) (lf 62129722712141))) (node (node (node (lf 385041) (lf 811059) (lf 385041) (lf 385041)) (node (lf 8486285992611741450374) (lf 3375485) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 11732412989545260630046) (lf 119311307448473)) (node (node (lf 117110136348821) (lf 3383707) (lf 117110136348821) (lf 117110136348821)) (node (lf 7315267629) (lf 13422362631) (lf 7315267629) (lf 7315267629)) (lf 8412634141899923931268) (lf 14967070879)) (node (node (lf 120407194837147) (lf 3309873) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482805) (lf 131951596797976) (lf 1482805) (lf 1482805)) (lf 113813212455107) (lf 127558852591782)) (node (node (lf 1335331) (lf 3359063) (lf 1335331) (lf 1335331)) (node (lf 136901614297257) (lf 117661166649416) (lf 136901614297257) (lf 136901614297257)) (lf 16174948559) (lf 132507057873125))))))
set_option maxRecDepth 524288 in
private def p2474028 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x23d44c28cdf155e36345594dbf9afe1c345538d011556000454f83f9156536f612787829b7734646a84db98e2605aa386c70d1afe000454f8db9111629bc47a89f51aa219ec55d4ccd805a009c6664db980022a7c3378abe9ae73434537470d9b72000454f81091afe222c53788f513ea1c346a88abb01fa059c55984a7074d1c360848abf0e1a35cc55d470d80022a7c08480fd02ce18e4386865a9b73000454f8405156536de127877a947b28f43b34db5849e0f3a6d9c8ff13fe192a6ccc6751131259654189649aa729cc5014d23951a27fa68dccbd145101866918aca800304246bd8ad70002044c555806107d20f9c5518aa71a362aca691ccef158d346e69384731b31322e047847f1236292c4dd49af84861e743aa40618002044c5558d7b15ae0444084806092d329f44d748fb9916284a030cab30052009c4458a6f14ee23d447d89851276052c0308d23154d01864458a7511f225a45598061152e00ac0138a8f1a4e0fbc23983cf118a230c12786f503d2252447289151a36023c565832504e6354a6bcc72b1a2f14443b34001821235ec56b80011af22aac55983e71a2e2614691ccdf155e363424083f707a62a8c1278d229af335ec56b83e71a0300ac014836b1a2500066bd8ad71af22aac5598109154e349c1f783cf00020fa455182731a022b2a6bbc2430f3a1ffc3aa4d018936221c53788f5145633bc68040019af62b5c6bc8aab156604245538d2708e6018454b8029004e0004547888b14ee23ec49d88c50296073408e81e9125a29ec4a44d258b8e35da68dcd1b08e60f4c1e6824f07e234926bccd79157d36c61ab84ae9b0f11541d24d79804e00a46bd8ad707c2222c53b88fb1276052c53a88f913b22acc087810900c22a5c0168a8f03d2237c4a48ad311ca24546bc88c3118211ec0478d290b9e171c3358d869af32a5c5478d78923f287c479c08f11e6247a6d7c447086136b623983cc9b57349c6d4c4731189369e44086289b4b13142994da3907223026d0c36b072d367e1fa889892db203403d48fd91fa25b24b3ca7312cd36763ec88ae99df00b40158cee9b3713e43a94d99945e09cc56588c3104a237c5694cd798ca261a51eccd71479365e63289f69b2b20946c9c7230ecd3646391876a9b1f1c8c41287689b1b12041e64d8b84e61dea6c4cd6f12c9361e2a18ab69b0b149c3bc4d839076230a6c0c825118124d66ba89349aff35ec56b4d7d8682028a6bdc8dd156535e6415882d011d35de2e488c09aeb2a0c4c24d7399962b0c6b8c6fb0cb535be5418a2a9adb052c6b5ca771ad3288449d4d678dd223126b2c82f0edd358e27a863491ef23dc538493f94f624fa6b0c7ab1a15357e46285d311853576047817b122e250653e89409ab71fb465c4d5989e615fc2654d57905623026aac6ed1189354e14c8aa29aa300b40148d4a9a9f29d464c87689a9b13ec03d4d4b8c1218a26a4c3f50799351e47c89689a8b13bc31a4813902601ea183c40708aa12bc21f83a511460c1c1998d43842e0ba26a0c6e9118134fe29686609a7b22c469dca6f1a732a0c5404d3791ea2a044584d358cce2262699c49b074934c65658d2f84e60f3a665c02d0052332a696c787113134ae47a8a369a531ba432d4d2787de0f32692caa31a4700ac0138cd599aa0a7a675cceb12d1348638386609a372a5c54788c51186174c68d4ce599ca263a68fc81f0ef5347666383929a3720ec047498d91fa263268cc9f51a2f23d468aca6f1115344e4468a6f150626141cb4a2f87e20f3a4fdc8fb13f527e63148a2f14b227e2688c9fb1442262a687c9d51a1b2a0c4fa4d0b88162262684c6db0c69341e41288c29a0b100c681c45519fd34065638cff84860e9267ec7ed158d33ee3b38cf9997a29b267bcca1111933d65388cf394e62952678c50f0ecd33be391874499db2764675ca5914e933a6535896099cf10bc4d1c8ff1345339647f8ce394da223a670c64b0ba2230266fc36d19bb00ac014839699b7149c6644cd599aa25a266cc4f90ad5335e2a389db91f6276a66ac8f919a729d44474cd18a4e1dfa4e8ca6b13a1333e3958882999b14442a346eb8c221bac28a864a9997182c3144cc98cca1972663c88d193f327c4c24cc5811e2454472894903d1330e1fa83ce92eb292c4ba4cc186da111c1c94cbf8e5a184c4414cbd951a28d265dc4df0e8932e63918742996f1fcc3fa8068996b13ec31883ab08c632ce230807a9963199c32d4caf8eae1d542de880f00f532b63ab87550b7a13f2652c5e7194932ae39287db0f9132a642280a2994f29fc51fca8d147d32961a280a299471c943e74ca19456327e5418a6e993b045c08a8c6c9937265464cca591475325e10e8758992b034c1cb4c9394ea1d04648c8f9145d323e08983bc91d323a406e88e7001d31fe007822b18fd3236339865c991729f44a54c89922e321e0348c8591d2242a641c8210ed1238e471800e9903003c63fc06911c629ec4844c7d911a0eec63dca6d18f32a344c74c7398e6245263bc9ff11fe31d6536888698e729ec4f64c7188ea230a637c5270cb131b612f826118d7003c04788e714fa245a634c917011d319e4568c6591ee2a12631c3fd02d53186094865c98bf09cc3bf4c5d81fa18ea62dcc59177a316c1ef82431715316e1ea83a518b32ef462bc3db1749) (ReplayFast.packedGroup 6 0x3a4e749839690a71b6c4294ec384520e5a760c64b0ece3a6e64c8a049d0b02d40578ae5012a15a42b584eb0a69214e762885316a223945ae8b650d6639ce3f68e029cb705945944d3d84da1dea4ecc8250ecd214e38b8e3700d601bc3738b651d821acc7618b6110a6396c59848538d661c2c4ec8b6116ca196432d8b3d012601b404a88df16ba214c69e80210992221c7538a6f16b22a0c4518a8105ce22b43ec87d69a7b2a7457280950a6613e466c863b0f4603dc07e8e9b165a008c59483ef047a0fa41d28889088234f24eccb6116ca196432d85070a4e14b45a08e5b166239cc3c2878b11c227645964e5b9d962a145398a7111163a1472d8b349d973a3c59e8b3911be2d744518e9916b139ce4728b61016602bc47089d9165a100c73949d9953a2b9476589d9025e008c13c823d1a660f2a4ecc0b1015e2cd474d8e850c7605b444484cd165229d40258a5913b13b2e1ea83ef080a222474d8b2914ea18ec0258a59099a27664ec85469d9311cc1e54ec78f0e1dea760cec11d8b2d84761c8dd16793b064728b491c6e2d345b286110dda1acc5ae8ea7110e2d645378a8315022834458869f118a228c2138b389d7f13346b94ebd9ca2223a75dc52d0cb1336605a80af19b13ae652c8a569d6f05b45944d73910e35cc3124eb58f12366a759c2431d631e2c3ab4eaf8fb638ca756c3b90ed93aae48c808e9c07380c4434ea98a22193a753ce991d4b34ec4434ea38f0a1d4a750c10902c53a7e3ce8b2c9d3b0f844474e0187d238045964e9b81222b9407e80f702653a663ee88ac9d2f158c5a04e958d66380a47ac8f5150222b2749c22916593a463088e489d1f111c4584e8d888222c2745c8890fda380a744ccbd14fd3a1e43f876894a32a345284e85816202bc1ea83db07c22cc459486691d0703f40b64e819c06222273fc40102d539f6410872b0ecd39ee07b83aa9baf04a46eb4e7986e218644414e77883203f420e4e7584521d12739c243058d39c640f88c09cdf1f643a04e6d8a4e1e4c33885689cd719c444c4e6981c60e5a733c25b0ed134ae12d88830ed234ac5304e6594e6264a51cca731471398e0948e6187f205aa72fc0e31be337c44464e5b816202bc1ea83e71cb53976069862a9cb72ca472cc12902d5265e5038a21132d395e0b58b289cab222c6b98e449ca70fa44464e519a4629b2727c0d301c60e9c5984e498226193247fc16b11fe04247244e4d93e6044c725c8ff1c9327fc3264e478c121892698cd311975391630486269c8701a42bc89df1211380605980af07aa0f847004e418e4a38fe69887429c7b223c65087429c7709e43c14e3984f21dfa71bc8d7167938d641188c09c671c943a14e319bf6137c4fc4e2f905e1d9a716cd97116531966328a2c9c570fd41d24e2989ba1d02713c7e3115d389612d876a9c471c943f284e10e81388606983a89c3f2b8454c80a501ae03846404cf399e624da70ec81f0ef1386e3928e198fb61d02473ca7d11cd385e2078b3c991332240474e158226193a709c113077d38463e787c90b3e15e2707c8ff146a383641787689c17037c1ca4d4b81c6352a704c90900d1381e4588e059a76222a701cc6714e138061628273166937fe3048dfd81c6189a6fdc4df0e8137e626f8d310e8137de1f3888a9beb2d74472c8df1679238e47288e29be714443254df194ee27ec3134def81c60e52526c08f107a247450e8a4c991b04a46464ca98f1e32a43bc49df94f6277a236c4c70b62140a235c46d00ea11aa1e3c215078e0ea26f6c273058937ae2dc85b70ea537a642382770ef5379e1fb83ca9b7f14bc6df4de58b7613f26f1c6830cda2ffa6f0c5bb0a05377e1f18ddd8096052a6edc40f03f605aa6ecc5250ef125964b289849baf19a432e4ca9908e32a26e3c0fd0cf6059a698cca1110d1c3613482c2836735fc0008a9f02122a6454880250e1a0f540d98abb1a622a8c1ef83e515562a9c5598d27093e374c55f8dc700b23756337816a9b8f2a64548870d1afe34c455183df15562acc08483e5154e349c24384890146000454f86731b8534c66bf81b31576000454f81091ba62afc698866f0cb9370613583ce9a6335fc0d98abb1ba62afc6988001153e370455386731b8d37066bf81b31576370455f8dd393ea35426e0c001153e19bc6bf81091b8234c432e4dd18c5227d64fa88f51b9729bc4434d31956e141c6984dc18e1a0f540008a9f0212014c0b5816901de370432e4dc9894e0e926e0c001153e014c38683d515322a4401285230a3e008c11a8ab3095a07bc15e8269014506ce38683d51afe000454f81091b82000454f867b0365371647b88869a6300b40138dc8999b29644ec41b39afe372c55f870d07aa04240d98aa707b62aac6e28ab7199a34c26e7c7831b9b207c4614ccd91f233326e2c70d1afe06cc6e28aa683670f540008a9f02122a6401280fd02ce18ec31c81b30b7601ec11f83ad094e2aca6e5c70d07aa000454f81090cd2196c6e58aa701fa1c4c0b34dcb8212000454f86690cba141c6bf802d004e371c55b8dc98a8e23e64ec88f914ea221a6e3c70d1afe37161ed8aab15660f540008a9f0212014c0b5849f0799370e38085230cbd370655183df07ca2aac5538ab31a4e03f424d83a69b7f21143bc470d9b7e35fc3868aa71a022aac084888b14de)) (q (ReplayFast.packedGroup 6 0x14c60982bb02122f047a2c55d18361a147b34ccf887e228c6a18d8692fb0074067843f11460ba2183cc130576075c32083071ed6306c5828a5103ae190444f8c1d157a1fb44be813903a6221c2578a6f088232a65418a81115d25f6029868503f605b425780cb1ea10c1e609810914a22f045828abd11b6234460c8c1d0fda15745b981370272007406781d3060e12bc5d4844108ae0dac1ec88af04962a1415f8a73049e264c1df455d8d12226215dc7970f561ea460a8c190aba0aec2afcc1b104a221c46b8f5d0fda30722aec7ab18361ea460c8797182a29445e081d70c822c1441288d7183a25f43f68b7302720f840f081d3110e3a2c7ae86b30aba157c390497d8f56306c3d48c190f2e30545288bc116862aec02981fb0d0a3cf44be888883af29445e08c0f199e3054293879703ae340c735877f0ef22ea460d824f103e0dac1ed82ad911229b4546898f077e04246a0866083af303c6678c150a4e1e5c0eb86611c3a35020ebc1d706ae0d846098c0f199e30543cb852714a22f047bc8c1b19522dcc1f0888914ea296452b889f18320d243cb8527183a1fb4335886110d2207c2f68781055a15a2654cb05168a19cc02981270ad2028c2ed865883af304c6078ccf182a1e5c2938a5117822c145a28f7116e63dec7358c1b07c2227c4448c1d14de2a0c5408f7d1832075c22084a71c4e3d1441f8c1683af149c2578ca903ae19827becc1d0fda19ac457865f08821c4c2574f7b968a2c146078ccf182a3dc45b98a5117821e5c2938f7918360f8444f8889183a29bc5418a811ef630647be8f45095e20fc2208e27182d3df60e98ca89ef730743f6866b115e110425787130cb13de63cb8e6a9ee31e5c293867300a60b142b482710cba196409385db0145333e6078ccf1ee13da61ed888914ea296451d88251eee295c5378a83130a0dac461847d08f63da27bbc25f0e5e1da27bacb43160623044618d250be6073c23d8c729ee33dac41288c10dd23dc27b9c6010e413dc6335865a9edf16d440c4f6d905e2302639cc73011d3d967b28c1892fb20943918537050e29bc53a8f5d150629643f787f11456295c51d8d8f1b2a093c1308507057a08743a284cd0966138c2b189c90bda29ac433897d069d383e3d58898999f303c6678e0e9ed3209443088670fea3494047891714fa39e64858957196e08bc06f8396999f1e8c7358c1b14a22f046818ba906d604247b48b7307b222245378a7514da29dc5418a59151a28844c28a611476263c49d83bd077e11f41278f5b199e30641b082c5095e01240f38148999f2f041b58b4315762c0c41288a51146304460b872b0ece333c71a8e790b9e12f46364f699a062ea43d1867300a6226460d8f6787b622241b58a6f14da2a0c5468985131e0efc12782c5058612b410e8c9502d93d6e22084a51ed1383e6098f5b181e383c7b38f6b91be30627b4c393043a0afa7b3cc1b14a22f045b983e1111229d452c8a3b1ecb20946ca850711823d8e3358f5f8dd21962707cc1314a21c8c3ae8c0f160a2af4339805302463d7c60c83610f520b1c162821d049e085401182850a3e0cec1a185670ad2133423688730e8a1f5c5148e0f182d3d7e6098f5b1ebe3d8644f8c1c9ebf20940298c1b0fda221c7aec72314de29d45418a591456295c51d874310c21da410e8349049e0af27adcf53181d3d6602981fb0d0a05aa7abccf9110d3d2e7a587669eab11044574f498fda22ba528cf4911ba306a51aca5114693d4e3d58e6a9ea3115422c81049e93221c53a8a5914760fdc1e5824f04e630547a487690e563d1a7a7c58d09953d261fb8f4907953d363088c109e9721f43274f4984e630544178f479146305a7a2cb45157a12bc46a844108b2115c60e88af00f61f64301887a9e8721847a0c8af1a72294a79fc4f70ea53cf61ea83db17523cee22a84ae9e731f64434496d946a263c3b4876d10fe19241df4817901e25b240ac81500f2205a79bca7b13993cd63a187490e4e138a799c27307953cc61b9847508613cbe6388bbc9e5b09e41e9449183be078c658448f892202742474f2b8a223ca64438e510ca13c9e23e86f711893c9629885d90bce21ea791c48d19491b8637286e300f51b7e36f86e100f53c86251849b07953c7e0f184929e3b1f7442f4f1b911233e43b54f1987520e940da81029e2f122409283cc995b32b401a87569e2b29844414f1389be3002788c2370ea93be612d8ef90ecd35f60228d7c9e1f00c401a863a9e1b0db41b58bba9e17199c31c4f098e461c946214f0794f62452782c4c70b253c0e3b38d1b0e813c0601880350c793bfe04781191236292c4994efd86da0e4a77dce9b0c953be664d83ba9def0dac6474ef58fc622b2633c741145b319c5164e97816a02bc28385111d2d3bce3f68ef293ef29cc4fb4ef389be3bc63128eef98ce27da47ac85f11ea294a776c6490a913bae5398a2c926f29cc49b4ee996ba3b9e4118ed29d9f3b3c7624ee58fda365474488ac9dc72a144ebca7313ad3b863328c6e9dbf1b2c4294edd914a2ce276dc72b105e399a767cecf1be926664e089989db30fe459e4ed78e461fb46fd4ed589be18b2767cecf16ca214c359888714de2a0c5408e991da722845ac4ed1881e12ba767c89d10a53b364ec8b549d9711cc461485380d601bc4298e370dcd) (ReplayFast.packedGroup 6 0x200e3088c0e90032004401807a92173c1c0474137826e3daa484c44f116114ee198832f077504de46e8c1b026e2ff429d840f16e629445e08403175237dc53a8a5914ae29bc541898515020dac1ea828716862aec58188d7183a116c461847b08fa25b43fa8917196e24244858a7b14fa24544bd808f069e17bc433491781be113c1ca453b94a22f0446e8c1b050e2d0c55d8b030a76303c4438a6f14ea2a0c52c8a81130a295c22d88d7183a3c9c46188c108f61bd40478917122a29f453d890b12f224ec3f68cb71826340c5d4836b07b6113c458898f83420e5229dcf610a761f747a3453b8a7623744c78c1b14a23cf41a48f40931f2c145a28abd103e209460a87790ef614bc296827104da028c011870303e6061409681e48a7714ec7b0496d915e217c4e3844f089a17c4642491180d22874488453b91ba306c5288bc1026e2ff41438b4315762c0c5388c0f110e29bc53a8a6d150629645468a8114c2295c51d89ff1e4e14ec46188c108f61bd4047891514f625e449d87ed1826340c3c58ba9182a0dac1ed8511197e25b464e8f4a927722bc43082fd069d14ee4438f2714ee288449d8a6d151a27fc4c78a7514b2295c5378a83150228ac1438b431606207c416882510563054047878b122e246c6098a7d14961fb4509894d115e22b422081a303d214ec5b981fb095e0d2415788690f0617c428386c312331bb4308864a8a77044c1f0814912321944326853b10fa1d02538c8dd183629445e0845b1146305c3ee8f3d06920adc4308d8714aa2ea453983db14e2222279ec8a3182e1f745e08f490882129c4578f3d1c093d264518c170fba22946088b05095e1c4c38f81fb03e6196c09980cf110e3a9c21f8a6f05922a0c52087cb0d2223027a0c8611cf3371452a4ccf836e1c82501c7d90eb127363ee88ae938f2184457844d069d264e69c8a0092c3141c32c48e79e82217a22dc8231e8d0ab6473800e826f29445e0813708062ea41b584111836103c5b983d50a6e0a1c5a18b03111229bc53a8a6d150629645468a8114ae263c4ff896118261e8c1568113077e0ef4196847d08b6230437a88df11ae023c60c8c1d122a271c53d87f50fe625e47ba834f10cd116e127845a855b04dc2088c1b081e2dcc5288bc108062ea41ea896118261e8c607899306d60a1c1568c151ed614dc46b8c1b111229d452c8a3b1eee295c5378a83130a2a041b58b4315762c0c60e8f6911860c8c4e387f5139a0d3c53e897a938f307442f89c711590ab63d185270efe093c15649cd8fea39e24c9c9931ed5258609b83d50822306c5288bc108062ea44448a6d151a27fc4c78a7514b2295c1b5840f16e614dc4b08a0302260efc1de8ccf11be235c4e68c189e8b0d3c642c069190a25ea667c24f0226116e40f88bf0ca2141c3b2845a9407280c7b549c994d62722501cc0f12c204dc1ea8411183629445e0888914ea296452b85371326227c4e6cc1b183a1fb442f8e8b138f168c7ba4993903e20946c28c1492c304dc1ea8411183629445e084031752222453a8a59147629bc5418a6106d61e5c3d48c1518321c8c4b08d95104a2304321888292c31ea43cb8c15026e0f542088c1b111229d452c8a3b1eca303a48cc6f7117e023c1e083bd12320dd4535896104c91e0653e89c68abf29cc501864c860f207c45f83068abb03340d48104860f1944283877c8577014c0b141d78fda3d5209bc13714a22f040eb8537050e2d0c55d8b0305760d241b08c19060e304c3d18d0317520dac46e8c1b07b6221c53a8a6d14b22a3452b898f1eb22dcc08983bf11ae093c60e8f69182a1dec40f886110ce1fcc7ba430785760d8460c834914a22f040eb853716862c0c46e8c1b110e29d452c8a57060e2dcc1f088d7183a1fb4745886910c23c9c2d18d250be620b46394307826e3d6215dca511782075c18387a31a062ea41b582bb0882129c46e8992857729445e083071a062ea41b587a303ae2d0c55d8b45157a12bc0f388dd18360f6c4438a6f14da29dc5418a8d144226144c7893b05760b1c162821d0482093c1c98397077e067c089811516e603a40fa892900f629ac2cc890d00d211347b0445b8f023052183ca511782075c60983070abe110422a845b094e2ea460e836b0aba264e60d8f3d110e29bc5368a83151a26144c783931eb6087412782c7077e014c4bec11316e515765288bc106d6304c46d855d18322dcc3f6811307b222bc5428a73130e264c1c983bf043a093c15f455f98260c1c09b8a511782075c25781e711ba306c4438a77144224ec15d82c7058a08747b5824f110e29dc510893b14da2a344ff898f14ea296451d8a6f150628ac0f38537050e2d0c55d8b031b1e3d645b9811307c205241df805110fe220448087450c9a193c53d86f50966273428c43078f561ea460d8c19110e29bc5418a81060e110422d8f4918390c1e5288bc103ae1eac60d888714ee288449d87a918321e5c60a84af03ce157c15dc04900a62dcc08983e1029104de5288bc10576340c5d487a30212075c3208b05060e0d5c1ad84a512fa04dc0298f44860f29445e082bb1a062ea41b587a30212075c3208b0511ba306c1ed888914de29b45418a8d130a263c1df824f058a3d6c02984af03a604e215dc30706ae0d6c2528b0503ae1904528897d027607646678ba9026e))) (q (q (ReplayFast.packedGroup 6 0x1d4c18c82469f5b04a41e64fab888608941c94fa985460a8410082669f4f186430b817518d536ce6d98a6c9f4b133410e87569f4709f4010821519593e8623a83bc9f3f179c2984f9d8f0e1de27cdc34b19113e6627984ca9f2f0d2c4334f9588f211dc6444f9382120f327c8c17719013e3e494890c9f1b03043524b4d969a006c00b801914213e2e4f1857a9f0f12fc2e286270c4a037429c85a11f0d3e261b689ea9efb3df40bc4f8789ca271479b88e30e5e14627c2c4771dfd3e0e4988eaa9f03146400789d29eff13843124f7b8e4e3dea7bec94118d13dee3948c6a9ef32e2c1f28ba49eeb3dd41ef83e517413dd65c283db170d3dc61b983ba9ed7176c2f285689ed334ec7134f6781fe118c1d34f65822619427b0cf61170e0fa45b54f6187c20f7c5b34f5d97961f8c5e34f5b87d2012c1514f59902e01ec27d87589ea30cfc1a1821a9e9309dc3c14f47979e2c745f24f418f1e1de279ec04700861972792c5e50a6938363958e0c9e473c5c5e94f1b88ea2ef278bcb1d17793c565e68e3517953c1e41087c69e0b3c24781c7e30e812c9652c8a2116431c943a04b099612312c3f18c3c963b11d44624b19806600c41d44b1583c204d2588c4f50ac52c36275856280b302bc02c4b098fba1fb461d4b0595b22d8403d4b01973a2f945db8ae9187d2bf65e38a9d17412be65bb811317892bd631d81b70c692bc609783cc952b007454a4aed9d1e22b43f68bae95d3111c3f68a9d15cb335c4574ae380ee0622562c047008a1e0a539c21714e52a761148cc0952b03dc548c3a9074e0c5c1244a8d8cfa2a0e3c988988b1f163c2654a7d8cfa29ee3cf889894e70c2c123402395aa008a535cac114d529a655e8a6894cf2ad45334a65955a2992531cadd14c5297e56c8a5e94b32b4452c4a4b9572292a513caa9144d28965508a2494472b345114a219592288250ecaa51439284e5588a1294232b1450840a3953a028a506ca9d1419282e54d8a0a808300bc0204037952600da4dfc025137d0166017805880ab00bc02a4057805e015a027c0a7009d0136053804c80a3029c028404f8072013a026c0390099014601c805081472a54051401b8036028a00cc0190145005e00b80a280472c740114a6b9612008a534cb050045299e57e802294cb2bd40114a63964a008a52fcb210045296658c802294972c040114a2795e2008a512cae90045288e58a802294432c440114a1d95da008a509caf9004528465868022941b2b940114a0b95c6008a04cc0990045025e04b8022808f011c0114045808a008a020c041004500de01b8022937f2a44011409b8136008a021c043004501a64df8068801f26fc007408f943a023a477ca1d11dd279650e89e4920f2874483490f9496243a478ca4b11e123b652588ec924729ac49148eb94d623aa4cfca6b133d25665358958926329ac498492994d624a2482ca6b12091cd653e873486fb29f41be4a0794fa284a4f0ca7d13c125c653e897092af29f44ab492794fa249a4daca7b136925be53d896e92bb29ec4ae492d94f624b24a8ca7312a127ae5418f14923b2a0c48e49e9950628324d2ca831349253e546894e93832a34505491b9382246a064c9c1019126ae4e089aa927b270449e45ad944216b20d2ca210349244e51089129387288450849819442281a2eaca590ba9130e52c84c284272964109488394d2220a4a9ca67110525465318882929f297c441494794ca220a39aca230e69248e51287349243289c39a45d593d617522d6c9e90b59130e4e184c286fb26041be421392a2084a48ec94f0425246e4a98212834b251c0d240c992460322489c9210191023e48e808e921f246c0474069922601a2486c90d00d123c64878068801f23c400748ef91de003a476c8ed001d23ae475800e996b00d465a4e6b8e463c0a64ec03b193931b601e8c6c9bcb011c7924de187ce397a6d2c7231e3535964108d789a071cac6b24d01808e3c8a65fc3f91e2d32de1ed8d00823700ec08d435181560d421a9c0ab06a507a605481e881d300a407440eb805203aa1a7c0ab069d08c60158230845b00ac116422f805608ba08ec03b0239046601d811884cb00f41324263807a098a133c03d04cd145e01f85168a3700fc28d4519807e1462272c02d09c9138e01684e289cf00b427345f3815a17ca027c027009d0136013804c8beb02b42fa4051804e0142073c02901cd32a63cf8e6a994b011c6d24c85806a3792540c0351bc114d602385348a63011c2984533808e14ca280c0350a01016602080588c0f02d4303410180620402081c03102050416018810486cb02cc1b2436381660d8a1b4c0b306d107f605881fc80ab010402a40578082015a538c047194904ce0218132826b010c09a4139808604e2141c045050509f6022827c8277010c09d44fd806a13f2083c031020d0d9e0598366849b00cc1264281808a0a02142c045050909fe022827e8a0700d428144ff806a13fa282c0350a09092e019824a849300cc12442478066091a2aec0310ab929862d88f0488db00d42364a578f422262528c05302d529162fb856288b714bc3c1413791be306409b847308b6230a520c8251d9528ee52c8a44945711ec46149ff80a605b24c3ca73130d271e3768c10930b09043aa496d9506290249dc4f70eb524564458ca914dd) (ReplayFast.packedGroup 6 0x41ee3ee907aa25f0d3c434505586da29fc4d1842f065610c454289872232023c4878c6912ee251482a860f205205ec10f904ca25b1d543ac879f09f944ae66b8e8e9bdf0f8c6f7512999ae0e52889cd571f294236660908d2225449e27c863aa24b184c325512397e63db45fa512191422fd288fc29510cd44764508c24a2370d343fa8860a23300a40158398a22f02ac43350ef99623c2c06590eea22b20b41698977122222845ab419180c60db40cc81910732444e21a821f05a544464508c3aa21f2284621510d9142312a885c4131505442628391078c12192a882c7931b09440e4e7851695071a245414e7f825219d473f51019ee22ef287fc4bf0a3143f63388c6ea1f70f8c7058fab190d43e641190f0a1ef141c2654feb90463faa838c36d088641c287ac67d20c5430e5b790c31e5d43ce5fb8e3521e3226c5fa50ef8cce3c2c31a90c7020213143588077114243b62ef8592a1d71ffc3a950e9855a428a873cd3b1d1d17563c2880b0ea915d66438e0918d2238c41585750ba943966268725187d438e7d88c54a1c317c43ef885ea1bf012c6ef90dd8292035408e50d7a1ae27aa86dc1730d3d436634f859d0d49435e23c84771d56274449890a320f2193428384bf1f0a1de428c80090a6e1cd439b87b6a1ab15ec35250d3899a141c868c04b0a8d433e46a8bf2a19b09ec3c150cb821a0ab430989eb097e192a864c2750795431e0d480cd02013efe2a48fbf0a95431612d888918f63dc285ec36d2179430e7dd8beca1831e246c24d5d86da0e54218842f01ba07246ae50bba14642ec2d18c86a17f11dc23a84791a1a428c7c284d51d56243c643800d13a2286c37c86090c9e27ac312872f09b6146285ec445131d42ee45f90a310be16ac64350b992e20b4a85bc5070a9142d628390b38a922cfa858c2d3086d42be10f83969c170db42228e0aa15b208c82c50ab91aa2e2a854ce3520b1429e7dc8b80a0af0f9482b50a5889222bc17c842e9f2f20b47cb50a388f211dc63450a19a4a17442a44fa186e63e8284fc1090cb53dee5428a7f13821a7c34e8177085a17347bd8950a13b2cc400b801b0032289a84dc5d11f0942662b8869ca12f29bc4d284310d262312845c9a52115425660a8825183107160e280c102f5424e7028e8ea123012c0a4508f839607040a4508d838e416a845c0bb017e10d44f5832920dd339e1b684471d1e22bc2d58ce7210e065c0d0843121130e544c389a692cb0db42238e8f115e16ac4b29087033a068448b89350295421e36188f1142925961128fab05fe259415150858342331e6638394a10716ac3618a1720ae01a2840c019143941fe00c8a5e996f32dc555507d91162c7a673c36d19cd3e3e7c780e8a0f722845cc50798ca2192c0628118a0ef319445750758172185432647c5921e1f14495800901d141ce4178c46a0e308941cc506f8f860b4a836c029004e00040a3506b89f21d6a834c12902d11f164878c6912563fbc07480bf017625443e28434a0cf029c056888b14de29d46ba8ccd072a034c31e84cd09f241962a58b3ea0c713e431a50619dfa3eac82fc21f190141762798634a0b70db47d5839511e202ec4a2817aa0b322846265057998e3f3282ac36d150a29fc4c38951134610c421782110f8a0b4c031822502f6414e06e8398a0a3357c824c36d088e243c485894520923a3c45786bf0d823824673cfab05f2339c4c1504986da2a1453f898713464124218504f8f8a0b4a826c0e50731412e33a8fb8a0930db47fb839501ba05ea823c0e5208b0e64313821f2051410e30780dd0c4d410664c894699c31bd4670503f8ba2192a81ec6f51b4540ee1f2836d088e29bc5368d391aea269474788af1f9a3bf47fb83950b56087c06e861f1c122434475894f127e25bc398817b20730b4c21a44d59216135463450378e4a2eca81acbb5104a2ec2819cbb310462ed2818c4df0a8d40be3c78d8489ab382426a82aca05b149c3c1502b8e521c9c15650298c1a183c156502784320b9a7c2c4791f0940964c883bd118a34a60848d28a04704a480f5021a03a09e433087051fe9407e33985270cb9407613c852f1fe9406e05380ab054540661de8bcea02f137c312887d19754056192832f0535404e25c89eaa023183c06e8df089ab183426a86249f070ef429d8f830235403e2668758a01b222c5fc500b89be1d22804c82517e5401e5f88fc70f3220945fb5005987a208c61d500397ea208c5fb50018e4a30927ffc24f1c193ff6306873112a13fee304864c9ff318244a84ff786da111407283949feb006c00b80449fe7012c1504ff18f92167c3e74fef928225c416984351fdb02ec0bd4feb9142313a7f4c7ff1fc53f9e40487589fcb012c2a54fe38f0a1d527f0c7250fca1f227efc229198e3bf27eec2290e9135761958d5c9fb71cb47ecc72f18d53f5e35a8f7e9fab20fc3bc4fd3904631c27e8c4cd0c513f3e1a488669f9b0f947d5c36d1f5518861cb887d0c421d127e5c82518e124e666689389f93183430788e29f8f2fc43c38bf29f8b04a40b34fc38c3223aa7e0c5cd19113efe259851a9f7b2d4c5898c889f7719a47dcc1290cb53ede39882cf8c2e27aa109cc9906da1cac4f586190c2e3ed43b488331d5623ac167821f04253ed612c825518d53ece33486349f630f944454faf8eae)) (q (ReplayFast.packedGroup 6 0x23741094eaf84523aba8c3cd110c5146164608e35104a310a109c2131716084c46b8b9ea30727b42f951818e061c047fa5173884a230a4a3cc91128d450601c803d161e08a414f5117815a445a880c47722dd204e4088812a1f3406c1148b4ea1c7276c4c550df837e07a286bc4db0a8142fe4028033006a1d62858d02b13d5413636d86389cc707ec3378e629fd700fc01d864e9ddb24040274cc585460a7c1908350923b1cac4f5444586da111482646c589c21fbc7ee421384261b1447090f317ee247487c86e91e362dbc8b98bed192b19bc7dc491d97ee40345fc836d111229bc53a8a771aea3ae46668d691f563374705891d1abe230c4168b3b15f62fa456e8bed1dda33145f5491d96762bec5f4804b1cb22472362c05906da235c5918b6318aa314c8718c0d07ca29bc53a8a6d14ee35d44d28eb9199a31e46918d691f561b1486b8b8303f63254615866f1cc62f4423a83bd1ee231c41298d5f039a0cbc411808f1f0625dc06090b0992b0f946ba8fab18a61bb461b8c951fd6230a64ac6ed186e2e0c0fd86e91aea2b6c5b18b2306da11cc23a88bf192a2f4460e83f90cf61b2c0b6872101a617b485f8394a1af0f947d58adb16c62c8c0258e0b15ba30ac72c891d118620b47768c1d198b038c6ef81c31989432e4a681e89ddb012c37486630cb2196c28381090a9205242f881c32281396669285cf0a912b76705804b1f561bdc37a891d118620b44878c69129a43ec0f485f11dda052248ec8bf1f2a17c442f85a91fc91b168718a771ad229b46918a75199a351c5378c0d18a6315456d8b63164601641b688c5163a230471a847908ee2f4440f88251056243c6348933129a1b145c181fb07f22474615866f1cb124765c18bd118922d8c23b8b2308f2243c4998c4f00b241e428387830ef209ec13c87b7123a307430490d6923b2d9456e867b02da05ac078812514c63fd42798f4e8d8b35d41f2836d0096382c87d81e90be2052486f85492196191c10f89eb041a0a7a109c91d04262384362900d87ca2fe2362cbf70d8a460437491731186207c412900d14da31e45b78bf317da1a1429387830cbe093c0949100a3031ba478d8b6f0d0a45cc8bfcfb917d91b165fb86c521f343e4461517b97e63b845f646c587c61ba41b68bf915662cec57d888914de29d46ba8eb919323f34705917317da45ec5f580e3072e087c36290a32176460a362c6f10d8945ee33586db1dc219645f990630a0e36545f851738dda1b1644e8bee84271ba446b8c5518a6438c1f28a6f14ea29b46b78d0d1aea31e469182131abe230c40f8823104a20b462486c517061a148b98c2b0a4e1e0c32f824f02523dc45e85173989e1bb44508c368d8b0f94374836d0d8a30ac77090c1183a31040718ec28d8b0f947058adb16c62c8c1b686f70dda23cc6348a1721f645cc62091810b4e352c362517981c618a2109ceb90dd211d45e8821317061a148bc8fb9185545e623a8bd117060fe434281fb117e11cc6ba8fcd07ca2b6c5b18b230dd21bb461b8c95183a1b2c8bf8721188217b47ef90bf90ce11041a484ae992b1bb437a8d751a1a0db47fb90bb208642fa109c8bf08ee11e46ba8fcd19323ae46868d6f07ca2d9456d8add16c62c8c1b6813d1c1601548bc8c4922ae45ec85190bb11e63e5450f859922e631048c08c2b0df219ac1098c4f192a30748c1d0291bc1325627c8c9515ea01ea8c0c6ed186e37fc60e917d8cee45fa8bdc6f11a4a1bd42e78c3710ce30ac6ca876d0cd63104144917f072e038c60e517987ca382c45f8fcd15b62d8c59186e906da45ec85190bb1f2a45cc620878922f21bb461b917d0cee37fc60e517da2fa217c2d48e47183a45fe3659062a2fb17b42d0856b09f2391c60e517b8dd21bd48bccc2b18df19ac637491d923a23128bbcbf922eb3de4444491d923a43cc5fd491d9182207c23b847508f211cc29b836d11ae2c8c5b18c5518a62f441f288251056222462490a31d5629bc53a8a6d120a33a46ba8d471a4624745c1804f03f61a141fc8fa9069212bc2208fdf072a3104069878902ce1dec3bc812104f21484531491d9aea35bc1f28adb16c62c8c1b690fb22e631043c4877b0ef2093c283891d218230aa48ecd7507ca0db4325865110fa432c10f891d084a0e4a8b9c2290fde0e5c3a180d5205545c63b3887d0c9545be41688c2a2db112c458516b8fea45a61a68868a2cf11248b2c7f5115d458e4ab804b1eb6042c2a3823109a60ab2192c325065e0a828afc90b1d5625e4674915f1f51458618188aea2bf0d4417f8449115d4576150829f05f60d426cdc79b1b35456e23b847911e63e545278449107a45663f588aea2af1cbc12a8768a2ab18d48a9c4c70b6213fa8a8c781190e089c79a514f8d6618e28a6c9051219403e10e900ea297182c3125149993e3ec28a3c5092249451627c91438cca18d28a0d0fb18d1325627c86651fce18ec10e8c94a27f0c8c150513d8daa18e2837c21120dd42261b686b30d263c2c21880d3211144ee07284db1f2944e635f86c122363e52829c22920a640aa89bc36d088e37bc23a86bf0d823e5483880dd1f0a3fea89ac68914f542364888977088e0db48465133888e263454588c11d1e22bc41586bf0d821fd47ca513188ee11e48518f9521c23fba85ccc69104642e2884d1090ef1) (ReplayFast.packedGroup 6 0x1b443668b0505e2411c2d090670c563ff439988e8a08f428c1b690471f29419e4a0836d00ca168431580dd1fde05ec10884349e3b306c3658f1ca0b71acc78ec7210bda3c7282cc7ed10bd3c764508f1d1899415e5af8b1f15ae111c82b4b019f7230a24d4cf8520722d7c58f8ad7088e108458089a9131a2a2c82bce8f115e459c3ee9059186a1bc489b49a9a0722fe423a8bcf117e2d7c58f86e9088e0db46608395043e034c82b8a8714fe3ae482d86f10dda428c6149067183637bc4d4506796be2b5c7dd8b810c7643ec27c87f3181617c442f505b93460db41ca80d31f562fe423a8bcf08ee11e45af8b1f15ae30d48c78c1b1bde3fdc06e8b8103f63f1461486f50c12428c4a78fef0e620ab282bcfab08ea2f3c5af8b1f15ae1ba4223836d1d1e22bc85e87f311e23e5450a86f10dea1b0c6148def214d40e6223836d07ca22245378a751a7235d44d28eb91d1e22bc8b391190726440485e87f30fba087c81c842f0862230c84b81c920b644545a55039a17a0db42239119117e445c704908d12de1a4c81c4f85888e0db46288b1b15a62d6c1f28fdf1f62415c5378d391aea269474788af217a16ac4888a470ff6130439ac42f0f7e230a260ca6f1a723a3c22388af0b5635d41f290bd08f211dc7ca86f12076420a25fd189212613048ce88c520ce2d7c58f8ad7097e0f8c5c0866f0cf630a460d855fa266182423a88c11c6a2094415873520e203745428f850abd12fe833844706da45246608395043e12fc6ab8ee388ee11e45af8b1f2146133e2678eaa897f111c1b68c1b097e37bc614866f1701133e5af8b1f15ae111c33b867b18162e0406a90fb11d61fcc2f884cf115e3b8c7f25067888e0db41f288891fbe45245378d391d1e231458e88c11c6a44043598479104a466c5a7914f20ce439a8cec44718a22c6c5698b5b07ca3f7c7d8905714de34e46ba8e8f115e231446090bd0b563e544888835148e1fea849d00d17ee45245fc8b3b118a466c46049a9970215c60fd8fc48983462484984c1118a11cc23a857107aa0f941f18c29179e3eb45c0457186da111c8a4839501a611dc23a8479118238d4412857116be453c44490e7135229ba2d6c6b31d1d15c64158825103e0db4223839501a6330410f8cdd08ea10848cd8b1f160230a45e78c472146430402c8c0b1cc62e0407180d521f6306c15687f30be2133c8c788af0c7230d454486b30ae216b28cdc82b104a3eac1b68cdd08ee11d4223888914de29d469c8d471d1e22bc85e87f310b224347ca865399d200e47d444c1a312424c32983e507c62e040fd88c50ca60f945af8b1f15ae13044c68a8b118238d474791671056313489b909aa0e33a3c8b390a88e6b428c223836d20e20e6410f822921523a3c54289f712a218ac25c8734a1531b0435f8f948983194c1f283e317022d7c58f8ad707aa42a461a8611118238d4412882b0982034c0b381090c9a280469c8e8f22ce44da260d0a3088e0db48388399043e08a489b8e8f150a29fc4a889c10e6a130434e51378d761af47ca50a987ca42a2329d1490ca6231425fd19b226e184425f90e796be2d0c845c8890d6e439a25fc8c11056330410f8fab06da111c1ca8cdd15d2428c25f888918363fdc06e86b71f2a0ab474785710aeb29fc4e0869c897f230441590a312e2209471a847708f20db4223839519ba29bc53a8d3913d63a3c4578735097e42f435d8857211615d289bc47708ea11e48cd88c11c6a44dc412914ea33700fc58f8b031b6722243048db2a29f330410f8fab16be466c444826714de453c4af5137918220ac71a847708f2330410f8fab06da111c1ca8cdd2146453c5008a6f1112306c7fb91371fde3a3c4d5c9ab1515453e1b68447072a34e44d28e8f217a3fba8a4c447131a2a2c53c88c5118238d474788af22ce22244158c4d0fe62b5c58f8b5f1f2a1af484dc8a11869194e223836d072a034c8c78653118926a669c91488ca711dc23a8cc1043e3eac1b68447072a186c57488c11c6a2094415914f213618444d4895f04ce466c851803f00762c7c75e8652a337029c0558b5f2333222467582a09353249c4b882d322b610d44d389a912a2270c39a84c10d49456e0bb817301d1426e660821f1f560db42238395186a426c44490bd21cd453e460882b1c6a11dc23c8cc1043e3eac1b68447072a337448b80d5213618448a78a8514fe23dc4e08889163e2d7c7558f9511d61aec84c514f86da111c1ca80d32293453c747509b88ee11e461a8b0b169622248518a6f134a3fba849cc512136309c8498c1922920f94223836d072a37bc0698b7f03f63f1458e8bcc9f8b0fe47e2509387ca111c1b69149072a034c8498638a1370f945ad8b1b088e0db48ad8c190c123ec45378a6d1aea348c1ca8def1ff641d432588c5163a426c460515ba29223141f284471fbe30f45ad8ad316360db41ca80d3231e30cc8ad8c0909f218fc849c6b32125456e30883e5111229bc5368d391a463a3c32588c103421aec288850d22b5465e3048b8ea31723748c551958aa2464e26284fea3234634634518f8d9618e249cc0e307c63fdc87d81e90be2136c6ef89391fc9247e48f86f8a31b40ac4a75189842646248c5c8cf17f5417e025860901c60f8c1b689f7126e261c4a88629028e0e5c7058fab09b612e4086905ea313)))) (q (q (q (ReplayFast.packedGroup 6 0x3ae4544905b08ee23a47c2905f0fe61fd43ee9049160a1bc48518f9512e203940c8817303492c1682d9053150a2a1c75c8a7f134623a47c2905f0fea1fcc1b68447130e44641f188bf0dd23dec37a904716093dee7bd88dd22fe3c6a824c6b72091417e1b68447130e44644fb88bf10be34948519139208e182c82f8f4322360a542228c86a0bf1684312504788f211dc4798a1f1d560db42238987223222fc89c90a313ee1be43048951208e168482f862b1ffa1ccc06e88eaa08f0db422391192272446c823505f80ce419a82dc8bf08ee111c1b68d7b11d23e148298a85150e29fc4c38eb913463fdc66083951f56087c06e905b20be217c3f987dd1f2a1bc4846505f93ee11dc23c8d2509a9416e1b68447130e0e5406e8fab1fee1adc35f908d1ffa4182829c4471d1e22bc35b87dd209126265fa88a117dd24ce26780d912663e141f188e9117e1ba4223836d126a414c542898720b61bb47f7918f01a60e6414a8f430fba2622829cd7b088e3a3c45791670fe61f7432986bd20933fbc4c4c8dd224124ce06c88bf08ee11d423c84cf0dd2111c1b68ae91af623a47c2893513122a144c38cc1072a034c8c78fef0de21bb4851890b121e2524499905b21f6245c3f981e92092414a82dc8dd2185414e49b90dca0930a5c7a14fef91ba2fba4c4c9351f0a23a46bd84770dd2111c1b68e8f115e459c35987f30fba194c0c786bd217a06840ce81971306262c4d18d69086a262437a90a312e20b4c0ff8211129e191431c8635028a3dec07888dd17e213cc5334f7b91ba2dba4c4c7351e1632c406581011f76237478d4735a23a307a329d0870de23e522afc9a70e69036606c86870cf219b43418989118a0db422388590ca60f8c5738a9f0abe2dca329c36d088e21644428d7f0ca62a144c389351bde2b9c2afc55f16e924d646e8bea90b302a45938b43126a2cfa329c447115e1f743f991671d1e194c7bd8e8f088e22bc3ee91670ca61fcc23c88f110b2253401d803915ce2c1c0f48ffb02923e9e49e8a089ef72c0c55d91129313111c1b68b1b15a62d6c5bf8c19184e30241f18def0c12417c02589891306253c5428d471a46231458e88c10c9611e423b875f0ba2457a06cc0d911892c0629c862881b33e1406c47c58fda21a206cc4cf11d2412406c88c110560db42238a85130e4464775847708f231a47f782290fda414c3a140d9918220ac4128e35150e3ae458083e308ee11d423c84471f4e1fb447480d9015a02ac43440d9950a3bac11487430e4e21f47ee898706da0e6488c8a7f1382268c5438eb918d2036449389e11ef6456c2d390d481b33bac11487430e4e1ca47ee898706da0e6488c896718d23aac3c0902b19d2036413387c500ce0d3427188690a7e0a72824c447115e1fb47f7cfef160140e646e8bf09fdf36047d3c3d5113223747e34b0188ee11e4223836d11d235ec7c28b01150a29fc4c389a3138233041ca8fab118238d410f882b18d225c41698435032602ec6438fef055a1aec7d390989f0b237459d4b01888e22bc3ee87f31d1e459c6bd88e90ca6444a49cc8dd17d923a646e8afa90b33a3c8b38d572151194e23b847508f20db485e81971312260c6a389a3086a2304412882b10b223a4169897712e6194c04748e9843e082414d44cf91ba2fda25fd189088e12fc7c2903915ae2c7c5af88e912722c0426783e3170219bc33d8c2918361bdc37a90199dc641544614ee39d1e459c36086bf20912c0681c8b5f163e2b5c223836d0dda415c6148a850cde198c4c38b811bde306a267d03912722d7c58f8ad7088e0db45808a8514fe261c4d189a919820e5421891011abe306c10f81c9099e31a2580d03912722d7c58f8ad7088e0db467389a9130637bc78e8b810dee19bc614493996be2c7c56b88bf12722c041f18b810d0a19bc33d8c0b1852306c37a9071150a2a1c4fb8eb9223644e4723913b1c89335e0728f94927311dc23c8b5f163e2b5c37886ed2146242c61489490cd619bc3318c0b1702306c49c8cd720e12c0645f8b5f163e2b5c223836d16022a145438a7f130e3ae44d18cc1072a3eac10f8ee3183637bc7fb8b810d0a19bc6058c290dea44c2771c6631dc61bd46144b0188f22d7c58f8ad7088e0db474788af22ce1fcc58090710d821bd44788c29129a19ac33781e918162e0449ac0e31bde24d46ef4b0196be2b5c60d86770cf6302c5c0804b12c923a67c290390dd223a480c83e307ae2e045e7905b0dda2c0282dcf85207230d485688c2a03323a47c2903916be2c7c56b844706da406437886f320ae2a1453f8987134633047d5842f2202230c10f90b8a0af1bcc3788e8f22ce1aec35e9049990e440463450199f0a40e45af8b1f15ae111c1b68c3520322a1453f898713520e5460d80d3231d40667c2903916be2c7c56b844706da339c4d4898317f20e546f780d3170207ec78e81c90dee07342188c29134e3f1473290189e3b440482849a9888e0db44d184312202357c0e4904891d33e1481c86e908ea2f3c4d483e31702415c5428fb9130e30a43768f8520720f8c5c0905714fe268c5438eb9150a2fe40fd8475179e22fc5af8b1f15ae1ba4223836d186a3ee461486f520b63c74304894f11d2217c3f987f5160b3e5488f844491d3182458f8b5f214630d44fb847708f22b5c1b685ed0e42) (ReplayFast.packedGroup 6 0x1c8c41288c31182073c51a905f0ece39ac7728a37147200b42d38d6f1a72295465c88af222e217c43081a3060224447048d2512fe242c1a7803d052a36944748b1ea0bf20944618a3508e6230439187ed007e417c2e7907114aa294c7758a3911ee34e465c874119de363c45688af0966093c2d381a30602419484489cf0a2e190c84150898b4e093c10088f708e61e0415684e30c1e420e443895116be0ed41c28b33165e41ee1fa83caa0cb00fc8325071904a23042e7905f007e230c51a81cf0e461fb488b885f121627b4838874119222a1c45685a30be541c62e785a10be5417e41288c10a22141c41286e920be445c5a38a551dd623dc76b8b43110e2d7c833c6670cb1417e833905f19de324453a88871afd419e01f88250e461fb452a8a531dd634e465c874119de22b445788c3060213740d18a3520cb321c829505f807e209439187ed10be21842f885390e82324454388c3115a22bc51a905303460bf46434a35904a1fb419683231b1e28d4430505b98f2253c1de83bb0e5a042c0878c6c9a23111c35b83951a22189a82bc4051b0d41560ec8132a0a7173c828c1cf18d141261de832d077d411e30985090c9d411613983ff058540ee06a83710729353631c863b03723532659cf67196540663d180530acd320e3958c829fbf1d343a785c09f8b13d48a14f7b8032006c0214f1d8a1214348744ee383f605b26bdc6f11b45130646f8bf0888b13040458def07ca111423b84791af6422c5598afb16760f9481d888a9bdf237c5fc4de387ca3f7a4d3c83f0ef513062228447011635ec8068b3b15f62fe45598fdf17e222345378d391aea3a3c4578cc11f5642f484191370fb208742608da3134d35ee46f808a99cf00c401a863e99af19742f28ca4993f133431a4b0589f63a8a574c0ad014e419256ec6f111812a2e3768c20935307ec1fc816c934f3f8c5f9498b8c161a7a4c1c0cb020113567708c2a888b022c0d2c8d311be2fea0c8c92f129604740f4814481170db48c48447010e2cac5518aeb1736022c0c881a5088a221c5ce86870cda231488088c31abe2d9c5c886f71046038c0478ee312ee2a1453f898713460e6425f842e888b111c1b68a6f11ee34e47479167118a1afc3608c87130506965758aa316562e3c33d867916ce2e746fb8a6f09aa23120c8caeb15462cac223836d034a262c5ce88c52202230c6af8823104a2e645cb8191150a29fc4c389a3085e10c40e4890f011e31a44a28977097e33041cc844507aa03740bd860b12a240ac6968b9483232bac5518b2b20ae06424c5c1a515d62cac223836d118a262c5428a7f130e23dc4d1842f086244044618d5f0392208c634894112e2222425f8f791eea0f9c1cc844516ce034c06e81fb1f8a05ec3768b9093172bac5518b2b088e0db474791670d7e1b046438dc51307269c21891011abe0724634493381c637dc64f8394834b069442ccb9d11ba2e2a25fc20305ea0b4a0d2caeb15462cac46284d51b95022e5c588dd17362bac5518b2b173a069404584bf171e21641f38b670cde221c5c88a6f0dea34e48384859897e2e3c5758aa31656111c1b6888b14de34e46ba9071072a1bd40718b910cde2d9a25fcaeb15462cac1b686630cf62e445b386f507ce37dc5378a751a7235d475c8e8f22ce245c85d408b8dd211d45c38b9b088e022c1f38b671f722e443768b93097e194e75288ae897f41ec5cd408b811638143748475170e11e45758aa316563a3c8b390710d7e1b0437a8c871722252c7dc865b03d22d9c08480e31bee35ac0a2408b9c0a2bac5518b2b088e3a3c45791670fe6022c3294211840e08ba0d2cb9d1d4a2e6c2238e8f115e459c3ee8b9911822bac5518b2b105644dc0c8c8a1172503663048ebd0c99022e4448c9f2179021e8c484bf110a03642678191010e1a1c33c866d0d0635fc1b6844710b2022c1f18ae716e62dd449986f70dda4062045c36d088e21640d2893301162a1453f8987134637bc21888c315ce2dd40e486ed20a9022e223836d1d1e26a435b89831bde2b9c5ba86f71e39021e04383d51af63e14474844706da44044618d5f011608a43f688af150a29fc775898713461d0c1cc842f0862084439381c9017631aa26ac44706da34e44d28e8f115e459c82b84310fe6065c843408b91ba401c44c40879f0a13546bd844706da021c4c584d51af626a44c1808a93533a3c36091670d7e24444bb8447115e1f7435b836d134626a42179101000e0b4a045cae9088e22bc3ec8cc1043a230c46e8bf1200e1d52043c08b010e0234378905089ab35ec7c2844706da357c26a898b950a29fc4c389a319823eac21784312202230c10f81c910460b4c4bb88e9011d13562238e8f19ce1bb482b8b0321122c1a0c8c4cf01b2111c1b688bf03221a1c33c866d0d06216426a83e316e62b9c54f893320e2428c5428a8714fe27dc4c38eb9134644e488d905f208a1fcc66b44d586da111c42c88851afe069449984d5131626346b48a8b20e200ec01c8ae712cb038c0a344d588ee11e4223836d1bde3fdc66083951f562b9c10f80dd215241c46cb84d492671bd42e785c71bc62dd40258def21c615220d2c36d088e21645b98b03181e2ff4376804b12ca2a145438937130e275c75c8adc83230364267893306da111c8298a85130e446453f89a3150e)) (q (ReplayFast.packedGroup 6 0x28740438a1300e61d62758c34304fd2906556803100660fd41d448bb91260f2a45cc0350066290456687590eae1e1445c8885006201cc5588eb1115222ec1d582129d63005400980111d6142fe1f78ab49d63298c85f803500661d643ec80150026004445c8a1d1d622452039c07100e6228c44f8818a17f29045668033006a1d5c00a801300221e143ac803108820eac51391b514b242fc531844723ab228c50951c587f207ec25751b58026004400a807100e61ee440c88d714cd469612783d294832ad45208ad5226300d4019875910e21d5a520c0150026004445c8a1d1d62475c513888914ea3ae442a80350066209404391311482280c8615131802a004c00888b9143a00d4019834b14062182758c3d507ca4712520caad075e2a6c54988c31a4a23040e78c8a9173221c5378d3911722902580c6b3115922e600a8011002600d40198f010d661d643ec88b9234929065568013002a004453383f7246a008c7588a23110e48c43d18a6d1a46221455e8b011d4244c40948a41079944c600a801100263ac45118a67245e289c91a8023110e29d475c92310f462af455c8c9914de343451280e307ce44c2750cabd157200c40178ac10d16182428881fb1d42193a580c013002200547588a2314ce48d4011888714da348c53a8eb9155a0fdc018802f16022a848348169158204248da860923aa193a91bc1f30e412c065568013002a004453383f7245e289c7588a231bee29d475c9235004646d455c8c9914de34341f380e3006a00cc3ac87d9104a2c0291acaad07ee1e748d05131904a2c0489891e096032ab41fb802f006648cc15e824f0ed2430c3b6887d160148ce1a4882510c148c601a80330ead46d601a802f00661e8c3ad82c70ad61f648da522f955a00c4019922d87e20ea2758c03500663ac2915c7850ead48a61bb860f13d5489e2e285f4a44b1344640515b89be456c6fd5223849e0f02910c6b71161487e6b88a10a43b182c35b8626955b2ab455a521b92b208ba90cc5cf0ecd485e67482648a1b1bd4286864aa42b208c461521383a604ea908c7951131483e4628d5f123d39363058dff0dda3932556caad241b237456c50d584b643528e3c687238d45fe114917ea3871e9c8d04aada38600c40198aad155211541d5520b904632aa592cac9002a004c0088ad10fc62c92904c8351215481e69285f2a40b23042e686a4a40711f41de81cd118948063fb8fdd23ff169c45651fd817605e28fdc8df15a947ae4518a58955b2ab43598f0123d62ab48e180150026004455e86b723f322945085165889a45928fbc47d021e0ef28fac40f1dc547ce44591f19ca2193a556d1eb155a237c1ed8035002a004c008803300463a2c564888914de34e450188aca3df1f6474051ed9d1238328f5d1c323d300440098015113e298a36ac03500621b528f3c0e3153600946f086290346169c8f2c45311e226c28e1d1c323c9084e00a80130022084c51351e5802a004c00891e191ae298a8eec8d114c5471e2098ee2a3872ac455691dd1552471c8e18ad8a38f2ab48ee8aa9238e11d41b98a9b1526222c5378a6d11ee34e44d28c7911862c746af83bd077614ec0e6808f12ee47828f1c6bf115947861b98475214a00c400a8013002200cc1d483ab0806110450e88af085e094c2af82d2a3bb0054009801123ba237452f844708ea0dcc54d8a93004a24544458a6f1a7235d44d28e8f214a230c58e8d5f212e42f42d591df9aba421a771c031005e3b8a8eec031005e0f541ec83db15422b643438ee2892f0ea424b83aaa3b712d42bc4499806200bc24c849702c5476647889b108a1475e01880330752128c1d551d58a222ae28e1c0310066470a8e9cc9919a5474644491cf929e29b28e6c4411229353e12d83df1a9e22228e5c0310066472623283aaa38f0f541ed91c596322aa28e1c40707514706410872b1a5546fe46b8ab4a37b20ac37a88c8a37716842d18e46a373068c0cf8e44a36f1bd46ab51b5869217b443451b3888e24528d8c26f090e0f42898c035006644c28d7c8df156946b623d853b11851b5636a863c8e7334e439c88aca3573f7411491a98c460e5a8d3c83f205d1ce668689eb0e7218928d2c8ad14c5468e4458a5ea34300bc019919ca33f08a471e519d86c20b1a8a8c7790efe211c13e46c584522a6c54980250d8a454465d519b8e4e1ca4471518980e200bc019918785860b1c19a8366a2ff137c65d839710fa461a8afc8251e8541a6018802f20d1450e8a18022a2b721f431451518e4e1ca46404fa79f4e051a8a7c8910e412b965728394a2932a144575143946a288a42ec85d054544ee1988c88a2731fb4011513389c2136464051318fb21fb43ac8ac8a23f253c53f511d8cc618e288cc22b1c653e06691894f0c9e19341b8836f0966173c7c051159012201c03d511384b61cb41df811511d543a620690e781fa0e9a74dc64f1d361daa871c5130a2a31aa234c46708d201ea441c999110543762628534a1ab28dc3b450c390be42e667a8888864f0c9c10482d0a15b090c3aa50a99ade294a853c5f322a227ba84cceeb130e424e3a1908d90fe0e4a4a3c9470e81422e1218809100e0e941d481b500f54226394836f12a131fe1118c7ea107363c764c8c3049e3b22838c44d20bf1fe44574ee58e520dbc4f54a358fda) (ReplayFast.packedGroup 6 0x47a2513c035159200bc0518aad002a004c00880e314ce0fec1fb8a5f143a08a44478a6f1ade34346ba8397073621fc440836d0e86189c18288ab23cd27e626f89f915b101c60388ab4893314cc33043a389be43420ebc6bd116101c601780a3155a0054009801107f60fbc1fb8a5f110e29bc6ba807083231bcc4624071806a2b2400a80130022297c3918a27143a467c0188a63113e226c5588ad1088a1b12018c035159200540098011153a1f8c8f58a12805f00d4564819100e22ad405180150026004401881d714be222c53a8c99005e1ea43cb914283af00d45648015002600440eb91c3228500ce51a802280632ad490680150026004450e8035159246bc01181910fda01c429b80a3153600c40128033111e3a2c48a8a6f0882068c6b78d391aea0e8c51390712402467c7ee806910fe1c9c4e591ab09c5064600a8013002246fc531402f806a2b24556802f002a004c0088033210501c624c8abd002a004c0088aa514be028c038888f03222b045368d23156a2ae47508acd23c2004c0088015156a00d45648a5f0146223c5378a6d1632289c3048d75164a2ac41b68cc123661cec4a74b25806a2ab42408f3311be1eda55cc499157a00d45648ab909be00540098011154a297c051888f14de34340c88ac10c1218a469c8ab5006200cc51280e31552472c1d18a63088222bc3f691fa83232ae424c8abd002a004c0088aa514be2ab40188033164a41a45128f8b0c8200d456484df0146223c5378d0d002a004c00880e3032218a4084860b243d2c9624c8aa51649064601a8ac909be028c4478a771ad229bc6868d6f155a0ebc54d802501c6456c3168629028a16ac43e860f245e067465d81910456321a592c03515922ae455e84df01460054009801114be223c5378d0d156a2c9453191cb144e3b8c44e8a109dc7182c31480e30cde2a82592c0a3111e29bc6b78035002a004c0088b251142284430586d58d6e35ca24cc4990cc63c3a24ccab5093219ec7714499802a004c0088aa514be2b04051888f14da348c5378d39144a126408486d51dae47e236ac0130022005458c8a271562005400980111dae284436a8f010b5a298a76bc6111dad126600a801300222a9452f8b19144e186c051888f14de35d469c803515922ad45568a9b004a36341e68ab108e6382c6aa8a110daa298c8388447116212648d94ad9845245fc43f8cba80e301c456c8aa591ba2ad2038cab5014600d45648aad005e005400980110066223c53a8c9900e22a94841c2c304e646841278a231b1e008a7c5c3a9155101c655c91af00e11b1641788c280e30a1c05180351592223c53789e91aea35bc00a80130022008c3628a691632289c1148eaf00e21fbc3f687f114c61b547c5904589a61c9c3a24f8b802200540098a1114c6289c5498025208a420c1cb839b11020dc41b7819503461a7c35188eb0b963e2a841c015002600440cf8efd113e284a822c0110026005451388851536009470488f11362339c109839299cf2a4c012837106de238a109c21308a501c600a8013002200d456480230146223c5378d6f0d8a29a458c8a271d5e296411482871aea34e455a874919721d0c26984dd159a21fc3948393072e01c40abc89b14c501c60cf84410026004400a8b19144e008c01a8ac9155a2a6c5498071004a111c8388e8b1426382435984811b1a238c67383cb01aa09ec550836502ae12ba362c0a3006a2b244478a6f1a7234346b78ab50062005400980110066137c3628fdd1552472c1d18f5514c51b1601a8ac909be005400980110fda1fc453191cb144e08a465d887d0c52037407286c49b6b04246da4ed78dda19326d6c90100991e9e0848dac89331fdc84340a3956a0f5400a80130022028c534849914be2c6451383e5154a0f9c550867b23e912661ea80150026004458c8a27093228941f18aa514ce075c8e18a23004600d456480150026004476b44998d023c3a051c0a3150a23dc4438ad90f4e004c008801507aa028c54288f7110e2b6458c8a27155a28e401a90831591028e1ea803515922ab400a80130022028c56c8b19144e126451b9045210728941f18aa514ce075c8e18a2300462094841504581462b643d3d1c71569126655a84990026004400a83d501462b6458c8a27006a2b2455684811562234453184471d1e389c35b8a591142284224cc013002200541ea80a315b22c645138499143a0f8c53391c71541126655680a315b20f5401a8ac9002a004c0088f330932288c3d3802323123b5e51a91dc8f4f0f548d08ab4893300d456480150022004c0eb8a231ade1e9c3d5802315723b5c4678a6283af2ab401780330f2a4112051c88714da028c8d78ad48147348c01a8ac907aa2ab40188015002600440199235159a2ad40518f33143a0f940eb40a3956a348c1ea8aad006200540098011006611cc24384890146230c40f923b079209cc50e83e507d22aa45508499074548ee55683cf0f060424283852f158248e6304864ea46b2ad444280351592186c1ea8031002a004c00880331d4228941f381d79552472c1d181d714c53a86556802f1cc63b8c3428ea0a46307a4917c1c1038623128ebc3f9156946d619b8366a2630fe4520c1291b1922e6094866f1ae101ce1a0827e806b004c008801511722b645208a27006a00cc89892310f42))) (q (q (ReplayFast.packedGroup 6 0x273c3a282210559385e7428b5519b238044438a6d1a4629bc6ba8d0d1ade1e5c59680b1015e042470b8e5787aa0fa472b4e1782122d543c78b5d0f2e2cb47678eb716a22b8405a80b1015e02940498091153202548b88b2902ca034c8f48b35022e045470b84cd1966158c283864b0c1223045a2882d105603f4634909d01460ab270bc0d30126024404a8e170c522d1407e920d213947a605780b102ca034c0b58797165a02d40498091012a47a41f98563213a1334906c22923d545c60848b551d9e3adc5a880b5015e044c088810d166a47a48b88562a3d31dd46d483d2a2e31e3c5ae8e3516b213344608ae1014a2a64416882b18d240ac3a087ed11362d9270bcae1014a2a6443e861311821d14416882b044231aa700ce8519b23b3c75b8b5116aa190457080b5016602bc0528a9900de15a42b58507098a13342818e01111629bc5368d6f1aea348c325865110fa220430a861302122304462881f08e60cc40e58e1716523d9459a83d304e62cb43a087450fb2088443d82ad16ba20ac6344e17816202bc0498091012a05940b580d301fa42741cb82291c2e2cb275bc0b501621ba43904e01816602c40578093012202541ea8e01165205ac0b680cb027603f45068279213a0b141f28b2c99b33a145aa80b5016202bc3c48cd90ad215ac5a28507099a182474f8a011302343453b86291116034c1ea8e011d6d3a7e3048e8516aa02d405880af0c96193c37481090e421acc3128d0d14de222c74bc3d502d638045944e85816a02bc906888714ea29b464c8d2323d23a5c5a08e85168a182432585070ad21e6c6c08b5c9d2f348c57080b50166029454c85111be619448b8887d0c2a184c40f8825105e20e4462876b16ba2d640e587ff1f6a3a7c43d4e858eba1904742879b09f22d7474b882522e148364438a6d197a024404980950dda2d3405886e9016a1c843658b450c121b3c5b286b30dea1bdc57080a51532221c6b98a6f099a343469c8e970c4e22b4458819f0b520c146438c6923f720ec8fcc76d065a230a8f4d1e916a147d607e8638a3d71d1443f8396a3d347a459e50dd8ad243742b551e991ae237c5b28a3516b93cee047896304c5350e05980b11e750cce24083ef00ea479c0d481af087e12bc45183331a860e928f3c3ef074d47763ed87c6a3af2eec76d8be0a39f0f3c03983cca39706dc64291c7803e040a8d5c3a9074a06d48d551c3874a46fe22e845f00f546be1d483a50eaa1d5c0da85bd23570c6c03d516f864645ba8d1c7951a15468645688b10fe6112c7045171997a348c8b851898816103402a5181868a125404f8850a2ff1f6c6fd51438cce18d2895c5bf037201ea7e1c6171f85449635888a503a2069c0c45115908a42fe38085eaa1170cd443d4f7d8d4a1a740e381971ef9420e30591d0a0d3141c2888bc30cc61962828c791204309c43bd4e298fee38a280ec447089a11fc4da8e089feb2cd400c8017003629927cdd0c32236218487085ef1f353e2e365911c9f0300b401587489ef701a452487fa9eb3077c0994f3d9112328470d4dbd88ea31c41dd881f1b79289659480190036005c5124f1990422eca787c559190932ce2599124802300446594469802211a2780c01123013b8e0088f7a902700444094ea1802244526a6c0112115339e0088d4c995f004480e4c7f80223fd2592c01120412c660088f588133004404c40978022025a021c0110085026e008809a808b00440224ad580223cf2023c011008d2b160088ac48dc3004437048178022205a36fc0110dbd2006008880095a3004478c4acd802232ba03dc01100f52b262de84fe95831bb44604abd8e4a2ae68e7888686cf0c4c1b34ab583560622558c81f0f052ab6177831c95530c2c1734a9b80222a6a552c3db06d63472550c5c720a12a6e40f8825158a288a549c20904c9297e27084d918fd289e41f877c943b193c2e7864c93f3089c1108c8084270fdc2408f328147088c1b78396806b0fdc1e8402f81c627e2012c131079900568958cc080232ab4017801123ae2a82008caad005e004485f8aa88027012c7f292270a8d00460128213150a2ad401a8ac9155a00bc0518015002600441fd83f714be28744478a6f1aea3f34509889f20e2298a109c02f01462ab400a8013002223dc53383fb2345055e0ec813480e31bb471a40318f22362a012c011002a004c01a8ac9155a01c4566802f01462a6c549802514ce0fec1fb8a5f143a08a44478a6f14ea29b46b78d391aea351c018839b07263bf406f887f1102284c3a187450b5238246739045149647a471387ed14b22b5441f878f205e1dec560824f1f0204fc14f4031814600540098011005e2ab453383fb14be00d456483f7143a223c53a8d4714de35d46b78229144e2a6c0128aa5072e037c06a803110fa1d0c3a285a9096e321c486897b1392138c0258f5b053e0c841a88eaf0fda055c52c4031814600540098011005e2ab453383fb14be0fdc4478a6f06fe00c44f5801100260054531803515922a4c01287290e4e23bc4d988d5042500c60518015002600440178aad07f6297c01a8ac907ee28744478a6f1aea34e46b7822915362a4c01280310e861ca4393920119012a960518015002600440178aad14ce0fec52f803515920fdc50e888f14de35d46b7822910fe0db43a18a130062) (ReplayFast.packedGroup 6 0x2ce27d4cb2907aa0f9c1f48b3119fe2cb278ec88714de34e471b8b650126024404a88ad0d6e22845a64ef18b8e174c42f4c5f8f16317a774c7830ef20acc3db4edf8ece1db439782629db302d405887210df6030c5a44eb78fb638fa74fc3a901962b426d3c3e71266038c6d34e9386f627aa742c3d305660f3272dc88719421d12727cf571ac9392e3f187429c2f1aec45647bd8d3a1ef44604c678fda319a700c7dd1de1248e69c88538d6e22b2405c1092121172669c8e988a730dcc820450991be2d7209fc0d31be1030e7428b5519b22d0429c8109027e14243c58b2d1c96223c5378a771a1a260406191471d6e248c42940c3827e14e40848e8516aa14243c58b2d1c96223c53a8ccd1a8e17243c28b5d19b22d0457080b1015e029404980911532025406180d30172059459481110096248c6ab8e0119d2202c475909d04a2037c071890b1f522d141a68edf0c7e382426685f11fc938060618e17124714e408480af0162034c0b28b29027e3a145aa85090f162cb4725888f14de34e468685c9166a1e140498091012a22143768eb7169a1acc76f86cf168a2d944708dff11622cc422083ef1c9d030e09f853902123a145aa85090f162cb4725888f14da29bc6868e01027e14e40848e8516aa14243c58b2d1c96223c5378d750b921e145ae873715c2024c0488a99012a38d470b880b213a395c47589230c2a030c4a7480b90162cd2128c34b04a20a8272bc36f215d385e29c81091d0a2d5409f85090f162cb470b8e4b816202bc72b4e1799b22d047428b55027e14243c28b5d1aae17243c58b2d0a722b84052888f14ea351c70b811100963aac416834b11920cb41504e17966a042405880af16523b640b545c99d0a2d5409f85090f0a2d743c58b2d0a72042466c8b4115c202c405780a51532044c08b811507be2ca4447816b02ca29bc53680d31aea348c2e48e17228e355c31b8c6a9c2f04fc7428b550a121e2c59683df111e29bc6868539021202bc0588113165205940698e019d6e214e3598edf1c8a2d122e4c3df0b9118de23d882d119117260498091012a0dd459e8405215e4272284c539021202c40578093012202545a88ecf1d6e221c5378d75118a142444085c90766044c5948b3d02d60594202840f01a63a4c84e45c98a72142432386130c2a220443e8e8516aa04fc5a8888714da3b3c75b8cd914de35bc5a08d0d14ea33346918853168a23144608331039635d40498091012a2cd4700909d1c961724415854116ba13343c88637165a034c70b4e4b95c2029454c8c691d560ab4498822320f21d141f384cd0146034c31b45099d0a2d545a8888714da3b3c75b8cd914de2d0429c8d23118a2304198881f039635d457080a50126024454c80950a1a192c6348eab0a0e14247258b351c021e0c84e82731dca2cb447583e5045202e41b883969c972b8454c8115076e4632700cecf1d6e14e4405c8c508e604244054853821202c4057860909be18a472d80d3166205945948113166a2314239880b9a4e2cf209fccd916823a145aa8539021238044458a6d1a4629d46668d4714de3434320809510162d447678eb7027e2d14460881f0ef214c42628634827f042457080b1015e029454c860909be192c31286290a0e142406981a120ea05945948113027e2cd42a585a30efe093c1398b2d13f20a7a405ccd91d0a2d5429c81091c02222c5368d2310163adc460881f10a6417432080950a621de2429d1091689202e4058b651d0a2d5429c81091c02222c5378d391a1a2b8405a80b3014a2a6435988ad11621f641828853118a23040e5881f066221ec5ae882b1dbe1fcc6348b452372321a429c80b16ca3a145aa8539021238044458a6d14de34e435988ad0fb2214c69186490d962d1474f8a0d899a1d4a405c09301220254506880510162d645ae8e350dda3adc3678b4c941b33647428b550a720424700888b14ea351c5378d751a1a024c04880950ea61d54266821d141a427472d8b451c96034c1cb836d113e2ce272dc0b1015e182431480d301c6396a506c755043a1d4c26681091c022d0405880af00de42b411e8b2d141a2d1427e86090c52131406981651652012c14f8e97849e1dfa506c4f3141a03dc725c639227a214a700c0b1015e3a5a29cc539168a38044434e1d82da05ac065813a9c0318245368d230c9a3b3c75b45399dbe14e47428b551d6e31dc32885071c3a230229cce4b0a722d1476f86348a733a145aa8e010f0a2d743c58b2d19b22d0457080a50126024454c80950c12221c5378a7514da343469c8eb91a46193476b864f143a1bdc75b8b4d0d661b3c6b98b6509b614e445888ad060a46e46438f9718d1392e2668ee91e3a2d146b988870d6629b475b8e4a9e3b3ba476f8eb718ee1932774c093012202543048611168a2d3477486cb1d6d3ba67428b551c02024404980950c222d343c28ec396ba38d47694e0199b23a145aa8093012202547678eb7110e23045368d230ca2193476b8ffb10fa18545a68b451c022cb43c88ee89c03221c7678eb7118a29bc6b78e010c69385e1f28ec29c032d045a88ae1014a2a64266874504423c7476e4cd99d0a2d5457080b5015e2a6429b8cd916a23b3c75b8e010f2e1e3c4438b2d16ba29bc5368d6f1a46385c328864d1182141c43e86150c2620ac2b18519099a)) (q (ReplayFast.packedGroup 6 0x7c08040af89c235ca052c7230ed102563f187251c4e1d0c220821d0749024e10a824881231fc4704406f899214ca036c82d10cd01ae7628df500d62d140528b410cee3b3c05880b50e4202540488ed90e12418c5a88e3716ca1ba4057809300da01bc42a8a35103a2d542938b0d1c6a23042c88b59103e1f5c3c188a3204d050633d8e82816718443768df2814b2cf446f8b5d1d9e01ac5a280b5016202cc5a486630e421ba471a8b5920ea0292061c6bd0d76321a052cb3d11be2d7446e8b61110e02c476780b500d62d140598b490cc61c8437488c1104a2d544628473105a20ac0488093012a3b645a68a771ad229bc69c80af166a398c59480a51d9a2cb41f4804b211d029671b8b65167a237c5ae8ae1014a2a6448581410a1102ce59e88df16ba024c048809501661bb45a680c31dce230a061c0910126025459e80b30dda2d3437b86f511ba2d8446f888701863b7231bc5111e95142657080a51915030e53a8eb914de34e471b8b6516ba2b840528a9908ee459c48591a12176068c76988ae816701ac5a28b3d11ba2d84061867b1652237c5ae8e3716ca221c5368d2314de34e457080a50126024454c8095118223146ab882d01662d3430890911c92242c04789bd08fe05068b39137234102ce46f8ec280d701ac0a080b50162024c04880950c12182c5a48ecf169a19bc37d872080d7050431b868716c2221c5378d0d2276050431b868716c219bc5a48e3716ca2cf43428b41110e29b442e8d2314ea351c75c8a6f1a72336430d8ae1014a024c0488a99012a02cc36088e516ba14244fa8b35166238244968fc1167212046a1909d121620b48b788c310ce0cb4035864f0a2214f45aa8f33165a0f94150406b827a02c4057806b021204640b180b7020944ee0a086370d0e2d844438a6d1a4619bc5a4913b243f2314906c1cb0c993f0654c80a5190e2b847ca9101118a1bdc6344b31a2ca459c5988b391a8712046a149f5910e29b442e8a751a8e3ae45378d391ade2b840528a991e4e387c6348c8722ca1fd48b38b31115e2ce422082fd060221a48058b511a0a0e9c59680d30c5214fc1ef82a28a132b84052809301222a6404a83f9080a2cd484e8f271c3e459464440b3828218dc3378b49167a27d437a86f70a1205043438b610cde2d2466c8b3d1c6e2d9457080b3014a2a644438a6f1a7222b44588305088246e4704890b1c3e440459a8b39090247124face3716ca050431b866f16921a1c5b08cd915c2029454c88e516ba221c8db8a6f14da34e469188ad11622304462864d060a46e441681cb191118de66c8b3d028238dc5b280b5016202bc0498091012a237446f8b6116ba030c5a48ecf1cc61c8476c8b350dd22d3435b89f50c4e034c0b68ae1014a024c0488a99012a0f542028889213a29bc536836b1a7227a463c92031162459434e88c10c6e113c7e04cd99c6e2d9435f920d115a2a1453f89f7138238dc5b286bf028202d405880930122025466c8b491d9e19bc39086e90df62d34305869d0b36189266ccb3d028238dc5b2860922e22d043428cd911ba2d82906ce3716ca2cf43f98508a3d318246b9518d8d8222c28b8c6bf09b6189289ec401113144ee0a080930122025437b86f316923b3c5a6866f1db144263a9875905721ed20a0cec5167a0504443503f8be621a270fc82d145505065368d2314ea3ae45378d39110a38dc5b281410d7e1b0470f86091652190430d8ae1014a2a6446f8b5d018621743458537207e20b48488c691216321c4f687f5240e22bc857c2fd10d1424608886f70c9940fe53a8eb914de34e471b8b6511821bdc81f90798fea22bc17e8860a07f29d475c8ae1014a2a640348c8713e231a4903916f10cd3b361fb8f3299c3174c81f485d9a46338225cc23d075505066fa8141110e3b120a0ce1f0c122ca43208e3716ca186c0528a9914de29d45368d0d1a72351c6668c991a46189c3128dff116222b407084cd0b522cc418287d90fda01a45a889cb0eb21d4c10e8243165a12e429b81410a222d543c38b610d16030a0a0c04b0c9e15240a0885c89732d445a084e50f1212e42598ecc9c3f387c7624f1d9b2e487270fcb291e3a2d446e58d391a1a35bc59e8e3716ca41e45a08e1f0fda142283cce3716ca3b3c5a480930122025433588df1db22d745a68fa98fda214a70fc4df1bf6456c45788ad0e921c9c39486bf0602387a78ecb2920f23ea47678b491c6e2d9457080b50162029404980911532025478e866b0e421ba437d8b4d0d6e182c4458df114de03846868d3913d2189491088ad13161a7446088c50b36424278ecb2920f23ea478e8b3d11be2d745a090af1c6e2d944458a751d7229bc69c8091012602545a68ae1014a2a647698915115a068c35f88a511422ce45ac8449104638d464388c31de2428a857ce3716ca182c35b888b1be229bc53a8a6d01c6343469c8d471662189491088ad099a136c26883050eb2387c10e8243165a012c14f820d0416253a848c305038e173489d507988822d2471b8b650c36024c048806d00d6025483c9091111629bc69c9221169a3b4c5ae88df114a11ba769c7dd1da542462208e37122a2d9283ccb2907aa0f9c1f483e116622cb459e8b350486126c5788ad09e3b3c746fa4923924629ba78ec7d900da01bc71b88551e3a206283acb1d1146) (q (ReplayFast.packedGroup 6 0x152a927c3f1249d4cce99981b7255a040a999d32d02064cc603d84fb0c694cb603b81af26594cbe2378077036206e4996c6070e414cae568810300ea09226b5c3e90096223c6b58146a6530fa40258cd4a64f1dec13d8dd8a64b0c441b24de586c63792991c67b255a18e2990c23d07514c7e1d483a715223f7c985531d848a46ac3ac471f80b205a438f8162a6372fac5eb8bc1182a084c5c7531990864c5e1ac887aa62b0cd41b25209906e482286bd1bb21ad4c4e1fc8d8ca3e318248f88886a62303e41d34dc38d0a3b9c0948fad197e370c6be530f8d6e1a8a986c87910e20c72985c46308c201ea984c0fb00f54c1e1f891aaa60b2dbc981c3e117794c061358044a5ff0c3417552fd84f60f2a640c43708660de41bd844b08923202165c2cb1f294bee11a83a49f3f1dec7cf877ea5f308f43ac509794de34e4223836d212e3a3a89bcb91088a2eaa061ca6f1a724404061913725ef20ac56e513788f2459c89b890b2341030e8808a6f1a72459c4628d5f0de6242c63480c323414bd635e8c88a5e70b8c00c52f18e564742977c27904d61ed2976c45908ae01ea975c36b12394ba63c48dd89cef0e9473b83aaa5cf12041e552e58a221bb46004a4d9186357c52652e3934a3cc2895c3d507523dd2035c06b225546260359188a35701ac8d551c380d6470a8d7c06b235d0046035801088d301ac2344f0180d63c02771c06b1dc5204e03588129d4301ac7504d4d80d63532673c06b19cd32be0358cae964b01ac5924b1980d62c6200cc06b0031005e0358016803701ac00d46e180d61b8240bc06b102d34060358d008dbf01ac36f480180d6200265ac06b19692b360358acc80ab01ac02a405780d6015a538c06b14e101ee035807aa5c30c148ec52df8c12474296ec60d0c1e31b263ec25b18f94b6e3c788450a4a1df296ccd55186d4b5e03586d70da601ea96ac6690c754b4e1d4823500854b460d890e6a58703f49614e4b8e4a392a967c31704954b361fe8faca5970c641d5507f80d6006c83f52c98bca17a471d52c780d6090c85687570b7a46aa962ccbd18f2389443f83bea37f01ac8df52c380d6439c1d4801125830c5c95fc1b908dd4af618d831907594aee07c8405074d4206035801b2101492603583cf0efe49243bd52b9910e2f3a95bc65b256b032c09952b3868609f2958c01f003a140c03c824aa55f18e431e867709fd4ab603586d90dba01ea955c06b0032005c00d8a12a5530cf417352a780d613e483187530eae2bd42df831900f54a962ef84c90b2105c63ca877a8193321c15680db02e20322668c79719a14a8e09783d2a54308dc7a8529f813a0284298929d803e04d292fc1d924bd4a6e4398720a22b14bc2ff9114a5331c8c6fd5297835e07f294ac7dd17654a4e3c2877aa523137c2a0528f8f121dea946c5230cb14a2e46f8bb4a51320bc5d9528791be2e92942c3e1174147f6351869d039247f2941c72523a14a060968096a4ff11d41b983c2a4fb047c04b527b946a2ed293cc30906c549de1378de6a4eb09b416152738cda1962938c4df1cd549be13d877a841f083c169526d905e39aa935c9c1118a230434e83310b9a2932934c8dd17493c0e3928f02a4cf1444735526597460dcc5d0511fa23e22b2931cbdd04522e2257ecafd170d49865f187ed17b9497e0678188a4bb22b45fb925b8fda2fc292cc06b002e3b8a92bc7230e813c665da8f1917614956091810502d9494e093865aa4a3410473e524f84de0f2a531c06b0032006c00b8a62a49b14d4925c5670ad216dc281524983be29c2923c053058d49161a18c7ea2c704c432d4c7f80d631fa88cc00122c536f61b98dbc9f0f21f47c3444586fe1112043c287010d34463058d1092670f9c4994f058f723c1277bc3d91ded213e3f39118909b2134050884ea2c700ec8b150a7815a429a80ec44f20391116143844493f300ac4fc4a5f8056297a871c03f21c534461b68d1081170dfc0454fb5807a3ed28cfc3e5233d3ef65658fbca3bb1c948ee4b05901a2c12717c72b1c5d45fe392917ea0a3211c8284aa1815a2a82829c03f20a546c61fb91b0a487198c826506f85f241ba813c33b204d01be2ef806e9553085c5545055819e4152920c5670bb215aa511c06b0032005c00d8a22a47f01ac00c80170036299a6eccdd92479055e0678156a47b01ac00b801b00322b1291dcb9d04e6311a6bec06b1af931fe00c8c7e93fb24f44fe5235880244d26d5cffb021236aa89dc24f07de3b2c1e550bb88ea3dc2463c6e9118d424e45a8818a123110406983a6a0eb007411e8ad0a0bf34347234fc181aa0e5a036d16f00d93b9e09483f3079d3b762398d669db300740804ed395a23a7c00e91ce9d9f321c5504ec5888e2b92761c0e307b20e5268fc7a11a3d3ade07e8e3788120ea26fac447115d355e1218d4388060e9268fc68119b3105444c4c9f86020bf414d4b65849e347a5b0c6091de52d7614b854a96b3085c1244b558c5a034c1d64b5184d60f2a5a4c01d02092d16204867f01fa27fa5a0cd6f1aea424a59ec01d042a2b4259cc36b077d2cd6087814892bb09944ae8979069d2cc639482010e852cb64f58a009653327c79e4ae18e4a3ada54cc83b11860cb405249f58892417a496c3011911239675288b08a13101487340b594de1c8c6b787408163) (ReplayFast.packedGroup 6 0x31645fc46af945e503c9ee846d11924f640ed86af282215642ad8ae30bd61abc32c81db09261254a0e884d0ee612741e780cf224a4f5a571c01b002e2b8c281541d892612543c787a900e6507443685eaa7b311b49ec541da4b212741e753fb819a4feaa0dc3730c1247029e3c0cf278e41529ebc0cf026a4f1e9fd816c945f28bc46e848f0682503c2368473278e15646b393d69c3331046278e1918a5505e58488aea7af1ac43908893224a033c1e753c7813a11b423993d6945f4f741a083450f060cdc2668a2f0f5a1ebc2ad9417278e087424e82bca83328d46285417913a2382517d3dd06820d143c1809d08e628bc46f9415899a227423694130f524f5ea0893d6a8274f2c7bc888914de35bc46193c527a62feaa08c5010a0a007c571540f8aae16dc2824a2f945e123c9ee8341068a1e0c26684732796126c784849d074a4f2410e8e5a945f0d0444e809d08da23242398487281e01dc03c846f27ae062492f80cd145e09241d5540f88da140c282801f0ab2155c6b3940da24a1c82237c07700f211ba9eec551098a1402464c8a511914b2611c831c91934b249848019067a35f4464874f04354f6e6068c4f189230ac7278c52a613078c0ed93dd0d612326450809d11924b2400e8a6127b6156476e93090d614f6e9648a61013a008400e93db09fd501658494051881502e5ee8c3d178e3f4c61d540996121d244578bdd088e2eba464c8a51191501e170821aa80b313c3ed8c52a8074c14444540191ee4bbe4438bf891934b24464874f25de4f764508a6091934b249ee855100421334281846d269201dc977801d03121ac445088c8a78f11cc9e348c98dd200641a284731e9250043d291851191500600c8f49043a4f1a9eec0210a0213f43a785b125df4bbc9a4c1e303b61ac2977c0191afa0cf410d52c9914a4f7497785590ab6154427c84f51142027c05084952592124a984d3fb0c714b26050809f003a18e49fd92c90dfa18e432c930911ba237c3d75309803a09ac1fb83cf269208cc9848134a7ff4fb407f823900f54b2671d92c90bc61ac29fdc1a903114bbe45293dd27f61d3c450809f014212549fe8493280223740a7c7b525de4ffc1fb83cf00ae053c0ad8638a803028404f88df092543be8779066a7ff1ed497783f72693086c9a482bca7fb028404f801d114209e410d92c905d601d40c486b10bbe178c71d53fb813e2294010801d08e613fc03b85b103124f5a9fbcc4127ee314a9fcc36d1b5d4fde70d8c4ea7eb2ec45d58bb31aca2e9a9eec8a50142027c01093dd0b02175c2f084fd0ab2124c24fc49f0e414fce3958768a7e330643048c26a7df305c3958c14a7c731546298c4f173e2f44624882127bf1cac6a753dd914a4f7404f80a1092a4f7c37e93e2a7db4c2c9f5c3ef07494fa65ec860917ad4f8601084fd25de4f829f1d3e3013e008400e88a10d6221340c4807709fa15442ab85eaa7cf008400e86b1031201dc27e93e58ab2154432c53e38e9e028401088a10f1209e427e93e1843601e417553df914a4f74010879b09fa027c00e93daa7bb229404f846d003a008428193db80ee06249ecc47327af359c35853d39e124f4a9eacc3b184230e460185111c5d4f4e3a28f05176608a45cc53d19eea22229e6ca6f1ade4f349e7cc4f0d8a31229e6c8c3278a3c145fa53cb989a1b1462353c9a78a230a9e3cf0911864f1472d9073a0e631329e2cc3b105e30e29e1cc4d1eda311a9e0c887187d49b65848c45189630f461393bb24d923266228c4b105e23229dfcc451eda312a9dec51117d14eee622851118113c267848c3b0e5630e29dccc9114ea221c90a8c4ca76f313c5708c40a76b0e941d5840902054ece3928e5aa763314c71a8c4ea75f30846138e1b18494eb65db8ba1176a2ecc5d78c571e794eae2db84fc94d7010c02283d308e6026404d80971d96207c91e8a230d8a29640238043118a1ba433088a114d6355450853a990c2217c45788ad0be2068c9d3c2fd210d4e962d19086a7471b2c33b860511be463c82dd2970e413f6e82d894f08f63f6a019c03314414e860ec80cf02754e7e30387210b2644929cecc490d6e30ba238c07700f211c29cdc16d14ae01628e9d1d301494e66121840307594e5e3ee88210e561d9c3e4896d146d20ce12c88330ed149463959250a72b1fb471f539386c21e4416253918b5e132a9c7c07b26164c429c6c23524e94e2e2dd930aa7131e7496353878cee4dca9c2c37b129d4e0e3bc87830f1609f29c0c78b26ff08dc656537d899a3aca9bdc66923e94de611f83aca5ab03f496a53778f161dea7c8c1731f214dd61a0827ca6e71e24953537187921e0a9b7c4471bea26ac218536d87f20f429b5c44713994da6332928ca6cf18ec57a810082a718f40a98634a6cb1c3c3858634a6c74ab431c932d02014d861ab82bca6bf09cc668535d824a0f42688c0e317a634445fd535b8a5a011a9acc3fd00b205929abd2450efd4d563c5877ea6a704c424483d2a68b14bc244848726894d462968782a69f0fdc697534d84e60fdc3c8934ba4923b329a4c35b05d54d1e2448d7d07de121c92c83cea68b006499d53439096212492c5341908a211c92c533f92b2243299ec3f11e654cee296852f002e011a99cc01b002e0064535533787e234ba99ac27b195e1982913c547244e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1104a38835f090e2ab2a3cc47328f222e433083c5287151e69e5947902060fcc1d28ea51d1a51f660e91e9185551ee3628c14a8f30ea41d583d5111229bc69c8e8d279d51de0db81b9075512760ae86cb0939515604f9454a8bf2f640898b6ca7eb4fd45da46cf989e30346158c491aca314a24ece190e9e05742dd8c851e1e44b42ad85510aae1e243d1879b0d9e1272354cbd727d235ca24ec5bb0d52123c32c849d2836398698583a48d5316ec35481b711c24fb40828107019607ec73046a9909a238424384890d51515e5eb808b17513c66a2f888714de230c69c8f191d1e515a354c6a9092e17ac955808b2139346668c8e46a8eb0fcc1d44e1991423862a39c1df03b7076c0688096a8e3111c5d2546f9ef22fe2862cbe717a2312462a90c5173d51b632c85590b76141431786589c3305743658e18a8d74c2c1d34e418fc63902a2ac0a109295066a2a8dcb280a5062a2acc3f18aa319c6284e19913a3862518cc1323d230fa4fdca31192227ec53a943b910e306c7238c289c3311cc6b384cd02ba16ec23693dd281e2a0428285590ab61acc70c943b0f4a1e4ca2a944191ba2feaa1dc6590d665144010847328765014a2087971186207c2f58783003609f424488e0a8771e3c3d4886d0bd6006c0ea81df1e1211cc9e594412876122424e93c91eba05ac3f18f6117c2305c612837325bd50ee23988c317ea1f8c9e24e1982ba16ec28293dd099a1acc1a283410f063c24a1d87a50f56515470c8a29197a2fec2439468a8ab501423994419e125102a1dc15d0b7614142ac93dd0cb21334359943b28a3307461591e918a950ee0ae834527ba0d043c18f09099a1acc239943b280a51064568a851dd61d049e4543b868a4f741a0878308e6237c98454199ade34e44568e1882bb22840ae5349a37e0eaa76ecc3f18aa506462348c9978e0f845bc415d914a227476e88dd08e6359c0ae46af97ca313462a8c5126d62eda0aec6af0e9e3b740ae84fb119213cc9a494552876125404c80a114c20cdc19e86b10306510403d543b88e6359c3a784fb002211cca1d93cb28be221c53788f7118634e478c8d3318862094625543b8e9e13ec008848709e64d24239878b289e026ca1d863128ca05bc35880d10bc6177c9b84e7ba61639ea008c3ef00220e92a20c49b063928f66268c0b188e2e746148b810e5620bc288804b14794f6e6038b9918863094a208b7c9a671b145ef836d088e157c6fa415d9dba1abc3a793db02ba1e643c387a10f3e514469986fb283534ce2038d32a79b4fc430493cca8d3313c5e88c491db62e7aa28d349092a02846528a610d624fec24b9451283751a4a0d8baaa8d33c340458be127d22eec5ef8b8923822f8aa0dcbb517462e845d98ba9170a506c5d8536f86da4dbaa28c6610cb219d482a449fa7a2512a0aed3db1dba1abc2398d67269212540508a61066e0d043a784730d6205bc9fd849728ce237c24f874f28a21e8c65286610cb241540ae815b057951463da855128a136be9e593d114de29d44d28c9911864a2478691d71b5e4f3a8ebcbdf23ae2e22a28c6610cb219bc82a53db9dba23742398d6727b5513e428923ca7b73b749a486af0e9e11cca28944f28ce237ca3486b102de127e24f87a3279651649ed449f8f6a15642ab849ea8d329842eb94630ab2127aa33c7850f121e2ca3186b102de5196a23945b1186221c53789a520664fe4a30cbe110462f8aa27c6af0e9e4d2476e88c928a2121c239944f28aa4f94a30816f0d62518e2d884c709f95186a2c945f989251766838c52a8b35164443945aa863196ca188658a8b72f946268c51176e0db43ee936ea8b329bc46189a51e324fe4a2bcbdf104a2f8aa2ac8df1db9514e92f86b0a8a34fb41f785b107524fec358544fa69211cc99d8dcf8cc20f246e7544d910e512e5f2808b176d512698583aaa88f2f9c0458bb8a88b2f640458baaa887314c6c08c48a79b1f746124edd9dba4f32a20c51121a150e674f83cea79b4d2424980a114c20d041a284730d6222749fd93cd1f1650e2a1fd06d153d50f65f087dd17c550a65fa8bed17d22fcc6b28bf6a693027c5309348a79b123c35788c908e6124c05083450682298435893fb279a007c06783cf285250e6a178783261150a63a786610cb6154444b84fd0a6611bc3c583ab1172107a9e6c49306820d1404c84c50f0611cc9844cdf99be2aba984cbf50d8a2fca357c8a5113a1abc98488c9285250e4a1e93cd092950f676e943ca4c7498c5d1543d890e4c2446e94332876156433d87b722a61ac4a11934f0f5950ee984943714c2175c24f54338cc650caa1bd4370d6150e646f9428a5134a245d85437a7f618e2a1ac3ef152150ce32d865924b250c60978529008d50be2a89424a85b2fd4a15c82f17e550a69848493279b3b749e654278f1e509a984c09f26114f3635780a1013a0d141a08a610d624fec31c8559279a19e433187ad284f50943c153c188060e9c1d48441043a2c24a0b8a851dd623dc3a493c0a84b13142985423819e04d2a10ca7525dd4f3646f86af013a4fec31c855906820d1423984cd0cf2198ca1084c5279950860508531279b1e0c9e593cd110d507e627882f18914eb69d68f0d145e50745fd8b0926dd50765f08bdd17ca3cf45f146af914a1aba9ecc01700452b8e12d8c82945f) (ReplayFast.packedGroup 6 0x18244a34f5d910e529ca2c4f478dd238068c293be9b931acc2dd84ff0f2e380258ac86d02b63d743db85570aa215643d784cd1b9252348c794a90f06522ca4d86e90df63d1c1e983cb0196054458a54a98f5e1edc26694a90dd21bfc37e944f04f63d1aa54c5570ab2526c3908a6111c207e425580a103f6040400e80cb079a09f26e4c7b71eba13d42ab85590f5e52348c780ff01ee01ec6e487732916526c37e8851067e026411c821aa917178c5304dc98aae15442ac8ac5295a08e4356872111c212ac6e4531f9c762b127aec50300ee2a04a45881f263e35047ae531fa916207c2368a810f6e35042ab85590d621c84a0688e109560074066931ea917140c03b8a810f6e15443d784cd0f06522c7ae86e90dfe1bf491e827b28963dd4a544f5d88da1edc2ab85510ab21ebc26686b10e42238492f84ab03f60f347ae944aa917140c03c87af0f6e15443c1809308da2a042ab8559099a52aca5680cd0d621ba437f86fd289e09eca4554ad958a3d24a0686ff0dfa0062a55c3a90756128c237486d914221b2a52c4470869528632e80cb15a931f623a8c7ca93f096c8e95265a7f60eaa786cf0d24c952767068bf2a7870f341e5804304ea496268dc40502d52a5623a8bc090db22740ad84cd10da1ba4a4f85590f1e1ea454a949d187e31345ce8c55179e311c68d8f04952b1ba49e1948d0dfe1bec37494a511be1334a5083d51ef22a548fa81350799529626686e90a06237c03c846f29420f547bc83cb01260e92a50d4a11111527e436948d0dd2056c26684ff0a0201e4a5294ab0f22527aa55c6e91e8f3d1ca5494ab0cf63d82a55d4a91ec247d47ba54a9918a2224a0994a794de35bc78154a58df61bf437f94270f661ba4742925906b209bc1e583fd162a00741768e71068d509ea138ee3802e3b8c63f83d2a84f211c13d9426a94711d45e554a194de35bc4608bf517e220bc7828c48a93f524ca4ec88714de35bc9e98f031189522e7a3946f910e505653788c51ade3c0ca09cbe708ea2f42781c87908ea3c0a909c16d152a484c0b4486d91be21b29e9cbe71892313c5e893a3905e31c2781cf0317b921e643c8bc6a5df0dcc23a8f3118e23e8490190a51abe112c29d803b19113d764438f6114de29b46b78c7925de3d745f38dbd17a14bbe5ee8dbd178d3d7643c8dbd1e073c0c5f0487997963d74590486d82b65234266941525de15642a885570f1e1ea43908bfb17f221b443c82812746504c7bc8f1b17ea2fc49e98ba28503140c23680790d6244942f581d1003a005c14082ed068d4bbea4684cd22a613fc28086b100ee16dc237816f24be522ca4d86310cf639d43c88bf9110e29bc53a8d6f1a72269464c93d5292e2f9c6248c4f105e3cba73ac41d074e51bc73a8a6f25dd39d66b7949f293a2fc46278b9f17721c9473a549f97ba2f8493187250e8952764d28d7515fa51c4798549b8d621c840e89436a917198c6b85415899a52642ac85570f1e1ea43908bf9282a4e8c7bc8bf5111229bc6b78bf11e0a2fea9d1c63901ee47d4892948b27455056a4c87a90f1e140c23680770d62497c0e883d3079a07f412783d507e62224a0a8a7517ea32647068b9717be11145d85499a2a613fc35880770b6e497c1e983cd05661ecc79687750ee609ec02285eb030e005aa4bcf090e823d74a438f0511563cc45f054958d62497c742549397ca2f3c23a93caa92308a45dc548f802e0622a46c6cb1501522e04f8a60a7a74f4c3f18c9114ea2a1c4448df517c952266489420a90f2fc477a8bf482b722940ad547da8fa20944118c42a90b31146048c271af2312aa3ecc45105e312a9d7c33d066e0c7238acc1b189a3144614871518a947a65fa87dd17ed27ee4fd91e91826306470d8c16a3d327ec9d78a3123d2313470d8c50a8f750144fd93af0e8228c2a2aceeb11ee1d144449419978e0f6c5d74d1b9a363b6a800d00118414f3e6268c0b188e31446148c551d323c3e7448d649c3330ac5dc8bd11dee2e0a700cf092831373e8f48bec997b077c92c4ad197961f745e6415b9142056a556c62f1e1d05761ef8c7c82b70574353815a893b1b4403d4497983a1824615415b9c321d3c0ae85bb0d6611cc266849d003e131c26284ed09e62274556815b0f0e1e8424b9273288e515ca228e4713e627dc65e8a8527ea520c6998be08e2b182470044978d6611cca3b8497091e0fd47ac83a90882034c38a88b1279d1c5654289f70c5a51ec60b415b913a1d3c2dd86b308e613345688dcf0f6a51f432c86610e2a077c2479455026612546be815b081e0cdc15e547da7963a94354947d29073a3c78ccbb51d322eca38ac84d113a1acc23986590cc2077c1e283c902521c5402b8f190bd60af419b907e9b9f1acc266878b287619840ef8dcf23025154a40cd7d0f05373e26686b31b9e50eea2590c58d52511404591e91751373e2398dce95a31acca3b8ad1092e123a568cf59218a22e433083c515a14316a288e8d150a27dc47b943a9eb30eac1d283f302052ab624e815d003e227470c84f3098a1d3c2dd86b308e613343ce87850f321b44556848f092e431432c86610cde3d62862d3cb1eea3a9435490c51d1e2e849448c70892f125c985947f820651e620283a4955b1b4403d802100e6007c35994790e2e008432c847327963a94354947d1162)) (q (ReplayFast.packedGroup 6 0x15647b08887118229d453b86e9193235a439091d718e2079c2558bcd17922f2c5e18b6b075a39f432480d30289004608388a102021d3c0ad801105661b3c3da870711c20fdc57894db2192053a383c7b511c20fdc57894db21924f82367c74f02b61b3c097804327fa2984a278f51158a195c32a943727cd1b3e3838b2507a50ace3c48f4727c9004645081010e9e056c159886d0f16525427d88e100224c0431c84cd0d1a379c12791ed110e29bc53a8d3919321b3c9fa949d1bea111ca6087f50fd6312aa60c61b0cf653028f6cc4d188e47b435754c1910e29bc53a8a771a7235d46668c991ad22ba436793f5116222bc2d5949d29820f9ca66cb7f0fba2df2a60d43f29a552765f08e0d17bd0ae653082b929395256a31949509f952766a086b0a92b01dca3e88c1285f1ba4a4a486d914204040ad874f020e0acc43684fb11c20044a259295274e208ca23861b099a1a344438a6f14ea34e475c8ccd15d24bfc4618aaf1546111455353a797c6022c5da52ff8fba273474c882310c2217c0d185a3274d4a565f0808b176536be37486b0819f033c0214a5ba52a2ed251ec9db14b521b647084fd0b6e01dca3187b510da497c35886e90dfa50bca27827b1ce121b603c87071a4e513c1b284710dfa47141e6868b09561c82383c27b07a50ace08388a102021d3c27c878909ee2134470947d11821ba42ab85510ab2056c15986b10e4217aca5d81a70956129c2568017019e01ec1e8833b06390ace2ab855914c202842f0872103f207ec25584a7095a01ec18e82ef003a086409a83d0820f041c46f8101020e1e743c288a1013e2984971879b0a6634843a7870710da0acc04e828302de061c04b821b25fe39dc6d794931e363de44448cf923ad21b646f809d0f0a1e7404f8a6125c6056c1e9827f003a0f341ea824f099a1e143ce879b10ee1bfca06867b147a223c53a8ccd193252749ed4707813e298427e88df013a01e417586ff0d62061c04b821b049e2fd45f9886d1c19041e450809f14c24b8c080815b020e13e4383878b0a664ea67428d2126a7524c98fd47d2982221c53a8c9918e22f845ea8bdf299a2f8a971c1e129ad1c1e450815b0202041c27c88e10e0e1d3c04f84f909f6181c30d84cd0d1a533c33d8cb51e1a127ca23944b14de29d47b08d391aea3ae466694bf15d21c7c5f08bd517c6208c3ee93a88e3f022ca6f47078f6a1c7c9a9870702621dd4330471f8f6a027c04e885114c250bc98f818705671bfc3584107813e298404e874f099a041c38f878b0f4613f403c85b705d6238404f85330dfe07cca6786b102de061c0ec80970436198415982af056a1a2c0b184af01a61104a4988872982538c53792e327d1538e44394c11ba229bc9718bd6a9af0764358471f820e027c530809d0e9e1334a7184fd00f216dc175836511c21ed40de86ff03e6533c358816f030e076404b821b0eea19843459461110e1c7c537888127d24fc469c89a50116535c22084af080a537e81994dea9af3cc4a6b89cd179551865f28c4d18a23f4c5e7471f910e29bc53a8a6d1aea269475c8ccd1a462ba438f8f0d28ae511c7ba9445297e52cc7f594e52066022ca3054e59eea537c5f08bd517122f8c3ee8f9a8e3f101438f83a501a611046e88bd71e622f02a71c5590aae533c4705423a8462302083c09d0e9e2384a7184fd27c201dc04b8cbf030e04ac0688d27020d538e2ac8557299d537e04594dea9c3111ca6fcc711741537607d932298fb0dcc1ef8c7ca9b7010c0228034a01340245fb54d987e20e92a6bcbe7282610c2a6ac03d0ed9534e85e9086a9a34c8c20e54cf8dfe48daa66cd6517b1532e21781c702f5532643382ff10bd531e21a843106520b4aa62c5110ed9530ea388bd2a9832efc5e68bc91796393c5e154bf99ba2a9aa5ec2af095d52ee0c48077034e13f4a5cc5590aae1c82a5bc0e31ba1040644e8100a96b4cfc11654b39ba206846b954b186e62f3a91ec37313d52b1691e8f49158952be0658042a95b231478a847517c238d45f1410191420402a54c4030751529e1ed83e716d551565ee8c71178d508ea108825179a2c745f1542197be2c745e44033802e298c511801900654efe134821a9ebb2f345da83db07293b8e5f18e8f176937260c38096962b1fb46fa486d9932508215ccee304de0f2c1e983fd28450406436815b099a2c546e48f5d057215643cb8639277e3d1c3cb8f0909ea155c2ad8559280a1334a4d87210ada298447081f90956129c25681fb014201eca4c810128fa524c00e8285057a0874a2a8a430f8e230ca51d4a317c1526611f83a4a8131bec32c53bfa602238215cc61b280a133434684ff0b6e529c31893bf05724ee65f28c3f189a31445e78b2108ea4ee215cc599280a221c5378a751ade34e46668ae927ee0ae445688af2812068c0158301210d4efe3d69405099a3ccca4c83d50dd250749df93b0a94f1eb48a9949b0dd21bfc37e86fb289e50bca47c2711ce339c43c1548b978e28d45e653019d0a379c0659300a8b32fcc5f88bfb278328d45fb53bf9d9a3ccc99e947117f20f5448a42b9a78211bc1d382b907553d7628087970a0601dc7a38797109a3c242ac93dd08da503ca0284cd0e4219642f586b1281a23840f984ab094e523c0b7925f019a46c41d38f0d29263d746208c2b183a) (ReplayFast.packedGroup 6 0x4f9e4528010a7c3115428453db97e24f2e3f18bf482c30eac0b083a499f331546248c2b189e3034443872b19f14f2669c9416a73f3c146328e26a6030fcc89652ef95323222936d407003147b664c8eda8023227400851e9914252b2896d2e3026914065908bf48067026404d809700650a0651a8bdc80230044140855102b6523433c85010f261e348a984ff0b6e2284a4d86e90dfa1bfca2786ad91ba1ab47914aad81162eba356c89325f9140600888d900220a0433c8551291a1334280915309fe16dc55688dd11422fc45fd8bf3146a49b2280c01111ba00443d5814f0022237400882810cf2463c2a8948d23ea155c450947d0d5a3504a4d42818022237414080110aa214043d587a5029d225e23a93c88c931ba4281c8a11c010a0600885510a021e4c3d587a50ab24f74a07815b11ba140c44b807906d22284426864915020a04390489780f20fd483d88dd012611bc1d24551913a15443658896a257022c5da8bb11f962e82864c8250ed9416ea3e8f2e912f004446e8896955b1beca4d4897912e00443d08799029d1ab653086ad013e175c82d48978aa213ec008874f112e101c73048978aa200443a78aad1142225c3cc879f09f643242edc607013e176ca1b50c98c7203dc3c38f4728192ab6008874f0aa22284530809f0bc2175c55688978c62225c1d44aad8c7247d407f81fd0e411546008879f0e9e056c8968c8528c601dc450855111ba1e843c387992192506c33686fb155943263cc87870f42224c1e6925f0d621ba494a8f6d17e515463a788dd0aa12ab6a29865a8aa311bc44983a4820331943a04011802204042a887891559154600881010aa21e6c55650c58cb2141c7174551802216ec0808551155a311c628882517ca1d3c3d1944b17f24fb46388bce8aa300440808551155b1b2c6424551955a16ec359874f099a154427c87a3281243143548b1927da5124069888714de34343168c1518323f2c5e05069a98622c27f2c12524b13e6e5fd8ea51b9f47a44564b199b9e2faa008c89d0021156e7978bd285db4024460414f97a6041e0458ba480230404450810700221e6c3c2879d029e156c26682ed29263e6c73d93d114de29d447b8d391932475ca348b1918862f245d884751a652c6658c8c7c9f373d844438a7514da333464c8c7927b6475c58c8c2317922dec77cc1131f412c664438a75193238bc362882f08ea23045df86e920d1156e0a7810100221e743c2879b020e22843a7855b099a518c27e80770b322c6263ecbe1173231f45e54b198df61ac40b793fb24be35c4330866f0a0e2c645f28c4d173a311c5e78b81105e1cac23a837307ba3be258cd12b111a29bc53a8a6d14ee34e44d28ccd193231e46b48ae923ae51a4a1f92ef179238bc5e5455b9142040400887850f3a053c2ad88df14d64f4453a8c9923ae3c6c9844a6b97ca31345ce8c4718362f3c61483731db61cac30490408ab70404008879b029e041c46f84fd28c61d3c237855a829f040400887850f3a1e6c08388a102b6053c17686fb09fa01dca3193e70d62497c33083d30a66028413f414f82020044450815b029e1a34266874f0f361e143ce84fb21923e6c266879b0f0a1e74346874f09f6432446f8a6a937720bc3958e2f1c1a230401f832d0b9e073c4878a1b13761be423f8d17171a11145d34a6b8f3a1e143cd84cd0d1a11ac7f2874f0cf618e407d80f1163229ac8d28219261946961e5815107a543269f68bf91cf63f9267cc82f19f2345a7f2c88714ea333464c8ae927b62fcc7178e0d105e1b1401f832d17d2143c46081cf121e144450d86f89cf719ec8fa414f820200443cd84fd28c61e143ce810711421d3c0ad84cd029e237c73d4f9b97ca2e749e58445176d39ee27e807728c62fe47bc888914ea326473d8f478dd2448a73dc6b124be2fd45f9882f0e5646943b4414fa9564fec35888df029d12ae63f925907a1053e374846f17f20e9444383f314ea2304666942b27b5004608388a10202056c00884ab05da053a68dc5e50a6512866768fe485db1bec331943714c2177c32c414f8956053c3a784cd28c613f403b88e105da1e2c320868d0df61ac40b793fb24be52a433085070a66170c250888717ca31545e7847528b512865378a751a7226946668c9915d251f49e994ad1186073c37c8a1f09422f8c5e694e11e6112862508e2f0fba21b65ef8df51761128658b8be1220223ca24fc9cd17990bb63da84fd00f201dca3186fb0d624fec92f94bb0cc200743ba877126760bb41a383490942127ca238a751d724a549d3871f90461b3e3ee886089430ea425083aa8ab73c8c37492650d6112ae0a7855b0d9e12aa383d30b1a8512ae0a788e10e9e518430d868d0e0e192425547079e1a127ca238f75252a4e9c5378a75104634e46ba8eb9297e445c97f44ab89f639ec65a930b286e4e7c2eb872109560e922adc14f0ab61b3e3c593528ab751842ad86498dd252b22adc4cd0e9e053c3da84fd28c61ac49fd912b111229bc53a8d751d7252ac7869457288e50ec94a93a70e3e519ca5f87dd0d82208c88b88c115ee2f545c481cf1f350ace3748f22829f1e24a3e814f1a824f920a7c7890f4613e4a4984f70e9e2384a0d930b029e51e409c414f89ee13e43c487a328364c2c3a7941b0ab615640a781fb1a35053ea0d947d0aae))) (q (q (ReplayFast.packedGroup 6 0x3ba696b863c9d83147c2654e0391722dba6e7cc4f1cfa314a690c50f18d933e62538720963310149c749fb802e41fa4ddc6091d511276366849c8933006c92c84989177237c5b7471589024db2354c6cb0c691a9e22691588d1709149a445db91be2fca2a8c82f1d81131e4dd86c48203311c7178c4c802304042dd815b00221b2c345416197ea1c945f84011913a056c0b081010b761acc45088a5002213142a8946d0d96131a2a8c01f0b761acc266874f0f0a1e2c279855128761c54a3b8b19261651fca244551898a19643c2878b0d66154433784f30f121e143a785bb0d66472ca248f9b17f11546a259447274e3a9c94a44c7899a14143c789fa88d75014701415b913a1a9c08085bb02b611ac2ed86ac88d71a9c0ad81010b7614140b086b3099a22849f28f0928f613340ad86a702021acc2dd81610a0a4f94690415b913a1aa43d081010b761a9c2ed88a50aa213b426280210e9e05840ad927311421b4446e86b319f201ec235907b049e51f45fd8bf317ea373c74493f288d711aca0d88bb098e09fa67cccf927a51aa644e88a50aa213b4262874f0d4e058408085bb0d6613344508f031dd24f3ca2886a916324c7c44393ed14de34e4a414f038d4e22942a88161020213343598d21098a3ba638b86589ceb50045424d2191be2c645fc4cf99b9e2a1451c9428956b2e3c12d8bc094d74fcc3b68511180d1e963918d168d4f1b2c080468b8f0e1e4c28245db8f321e942824557867e0cec3c144c78676525215ccbb718aa2f94223939e82c31a9c080c15b27ce007c01084c7098a0404450889d057223642ed88a50d6244948a792730aae16dc303940f013e02843a787870f42058413f941b07a60f2c200912c8bb7236426388a5003e449427584ef0cf2176c39042b9914a0ae49f388a10202056c28086e914d61a2c3c986ad91ba5162345c68b0d5a1ec2535c6e90f0e3802345c7951c0115662f488508a031bf437f801a85df0bbc5908bb285df2c847ee8b988573040445088db0f1a3d1a0c4cb9118463b6c5e14101a7ce056c15c8101003e131c89294b9098e1ac40b7889d1142229400f9125098a13340c487b70ab2027c04e92e310a23a143db87ad0f060aac77494052772221c2808a6f282a22fc6b78d3927ee22bc22082ef074a4eb22acc4cd113a1eb43db940502de2ad49fd94111f1618e433d912d1d0a4ee44438501282a207c45f87831dd20bbc15583a9275914064438a6f1ade4fdc78188c285df1edc3d687831dd252f20c4c4c7113a008445088a50d62007c89284c509e613c41778189013e0274971860710a23484390938311c232fc34541898f1622743a7816f0d1a2ad40c48161031e140432086590cde2384a239457289651949d39295110e208c3ee8a6f14ea29dc69c8eb91ad2273474c911710c2217c46086bf06920bf469281cf095e1be41ea8a19287e321a280c89d0f16511c266943b289a5114a33945714de29d453686090d7e343469c8eb9199a348c7f58d5129764e9c94a8ae9117e1f744e6886110be45bc17e8ece85df227435891250f6a0bbc97193a885df1ed455a85010cc21964337813305de2382280c8e10f6a4d4c177c3f7297a379a0b0cab524c904069f3801f098e0ae489291770ab20ae49f3801f098e44948bb889d14d61ac40b7802111422294262815b099a44dc04e817f25c60bbc6908cf90f22237c08085050d1601e4237824902c22fc45fc888714de35bca2d8bf4820345dc26684ef0c6219ec03d8e750882140462a8c4d187e1f8c39281011c4d39d69868e75043a0f4c127930118aa313461f94891c954c0698093b317e14c066038b9926522df267cd2e30d6205bc44e84cd11be33e28bbc8770e4144de358816f113a22942668ab527f60624a0888df1f1601d4991912d19f21e441248e750756107c1e64cf98f662fe467c8e85110e29bc53a8d6f1a72269464c949727a929ae9f384c70572228445286b1003e13140ad874f0f0a1e7453586610cb24b8c3378ab527f604cc46f83ab083e0f2c1278bf517e6383464c8a7522ed29ae0ad93e7003e008426382b9114222943a784ed09e613c43c2879d113a1ac40b79137013a05fc97182ef04fe01ec1e993d314d6237c9868441110e29bc53a8d39134a326445791d71e3610cc7978f310f7e2f2a89bcab527f6237c1d58bf922ea29d49848c9917d22fd4a168bf31af244dc5ec42b9913a22949f3815b284e535c45086e9098e007c26686fd0df61bfc00d948f05721e5ca5d930128de524215cc8a10f5e51f415c94aca91f1bfc37e801b29ae1ba426287ad291e1edaa6bc4f10e9e228437484c7003e1bf437d86ff0036140c3c594d729760acc980c27b07a64c041e554d7a9764fb4a5654cf9836182461454c187be2f02a13c6fb0dfe1bf445288a10dd2056c46f9123284e0acaa5fc8df2245384e5e08e1316e514064438a6f1ade2fec5f893cb0a0152ee9d38e35252952ae5d48229171d52a646a8bf4a937044c59c5495866a0c72a48cc4d1c6a3142a46cbf51c6a2fdaa3ccbbd28c30f7c5c5539f989a31549cf8c3ea8b74ecc59087e32819514e41190c2a86f49b413b8018a8570b6c10d540da9222e7a721ca6f14ea34e44b68eb91c85501e4118c52a7fb36ec55d4e43939a3a643ee81a310c21f243e582fd0e62390a9fac96d0f91) (ReplayFast.packedGroup 6 0x414c3a287e512e2278425983270af2328a533c49f14ce51c45f88b8b1bc62e92533c49f22ea29bc6b78bf5114a2fc49318e4a8abf042469344c78212052224fc89d114a228424f8be5098e157c3d18b9d2926022c5db917d14cd390e0a38109079d299e62a8bf914ce4ee26d7c82f150a28e476493f294cf0fbc3358dc30df635c432c9075025e147c023455f913a127c45084c7114a456434687b5279e3e2c121875929260fc4a6c922d1b5e4c1c535846300d616d4358925f27f6122474244c79bde127e44e88a511424564263910914ce1e8c24f8403048629ac3ac83a9074a206403587d9036a16d42af88a511423e6c7008473285d157e3469301110e4c7c9e9449fa212299c3d1889d114a228424f84c707ee390c443889d114251f45378a751a7232647cd8e0108e6073c23b855f1892310c5d8936b1889299e88487b522fa442445088a5113a299c9b684c70f6a14dc44383ef28fa29d464c8f9b1c0211cc0e78d2707960424127949d08ee4c74a0a8c4918861f749cf541594ea3ae488b8477039e32645378d3914f2320c3b4876d162e2b3c6278c1710fa21fc396872f20a6459c9cf87f301914c766228e0d1895442646f84c6a0ff4d1c1e64e7587d22df2535c0792639157e1e5824f11421a34706876d14d62d5c58b8c070a1e247a263c4c70abd36be983846f29b1157e452889d11422fdc5e98bfb17e62fd43ee872b110e51f4537907f12da1f242128f9a898f131c44e88a51142456439b88550f3a1e6c2af8daf0eb2203c40b8ee91ce936be122823d114a228473a92d71dd218f403d839f239e497ca5785851b5e448a73ac8a1285a39d2749cbdf105e2f8273ac8a11cea2e2c5f98afb16762acc5fa8beb17d21cac4438a6f14ea326441991571c5e230c891850b20a640a474982ac9ceb22945e9455f8abe4f4a263c89d114a2284263879d0f46127c72191090fb239d45d28df517f544263d1879d22b21d6488482ab079611cc7cd44c7913a22944508a670f36131c5fd541181ee18f2a00cbe318e22f329f3cf1b17a537166e28a42a7cb1b0435f8e08a79f302c6268c4718a220945f28b5f163e1abc5428a390202359470088c32202143c23c891ea77330a429b8c51189a1f74623872b104a2d7c58f8ad71c02230c880903d0dee45f44798c1b13e2182463e8a3714a6455c080885f21c6481c1bd86bf223d31f669c896d18fa27326a6c2431a9a1d629d6c12100854ea65a38b07123d4e7e5378d3922ce29d475c9117115e22b442f8ef10896168c90389ed13de242c5478c86a72f1d3440391aaa71f03e41d653838e5a1d9a9b6d47d27a64c3498f8886a6a73bc42e78a55147238ba98fd47d14de29d469c896d1d7238047cd8c7117962bcc5558b33179a2f24568872b139a3bc463e530d97be2e245f093df17754c0657b8b3717aa2f7c5f18bbb104a221c53a8a6d1d723264691885f1186230470f85ef08fa3ab448f512d9bea2e9264bcd751a7237d466087d9192d3ab62888ead0c6d390ea3e868d155e2bdc59b8be717aa2f7c5f18be11746393c5ec8e4307ce22e45b64e438fba222446090c3118617c42f781cf1c860ca448f449f8d1a44b4443947d14de34e49e994e118e2127c5e552e3974e0f6c5df526597520f6c5e0512da8fa2bdc59b8be717aa2f7c5f18be117462eec72787dd07b6430c46088c30bde11f423d891e94cf51f43da93a7288e4a5489687dd075e299c0458bb1170a45f4932866b0df622e432c913f0a0e4e5c461842512294996a2b9447288a51343048a6f1186247469c84231399299e94a93a70fba51f45578b3717be2e245d1872b07ca222486188c114de29d44618d391932073c4e68e991066168c80e44ab812e299c04c83ef09553ba607f8ee8a24b23cc4f89124838707340e151df821247c28bbc44706da10ba889c72f222544fe1f283e916d144de12c913e8387070c0a451258a8e15242d085f491971bdc4654f478d9639ea63ec449089610947f88f94956b2784851455f8abe221a4aacb8907be2eea2afc37f14de29d453688f71a72269464c8c7923ae44dc55a8b53162630146218bc906e60f7c23a920318e20eec852920904a625541188c7d0abe22ba63ecc4314da2f246388b1316a60dcc89b83df18f2480c9048979106e29bc4d28d3908ea42945658a751a8e112c1a891251c123d6c7a386bf16f61acc73d8c14956b31f476d882f1c5e38343628aab16662efc6bc850f0a1611e45e18fb506f6247430780bf018a2ad46b592d516d545663a5815aa26f2e5c5cc93a3170d44965a98b131596310c5e487e906e6480c63892091c113f362d59086898f1a3489683af1f9a2cbc5d98bb1110e29d464c84c69f9b221c89683af0d1a29bc53a88f71a7235d44d28c99226e3a3c6fa85ab224a3f3459584c717313f36223836d088a3f341f286c5118623146af8cdd217a2d5c58b91dea26f29d464c8a6f1a7223dc5578b3717aa2f7c5c48be1293a20bc6998e2f118235e428385cf0a161ba40e78bd91f6a0dc4330891d021204a405f8d6b16d944b69e88a6f14ea23dc69c8c9923ae44b45d98bb117423b6c5c2512da25a44965cb9125188544b663e882f1a6631c42228b86a24b1114699507f94de34e44578bfa9f3751f44614f8b8dd252427a3ca6f14ea34e464c88ad28d13c0e60685111855)) (q (ReplayFast.packedGroup 6 0x29bc53a8d391d7222b4457837d0346218442f88c305fa45bc2d18ece86fb2284a3e420b812a0df41058d8118a5082e04a849f1dba1eb42818095093e3b74105888684d309a49b0420b812a34cc1be8c53104a2d8c5918adb0e46127c3d687af050e29bc53a8c991b2a363c28385cf1ec6082a50bc069142e1b1a105cca30c121bdc2898ee9118627ac196820b1e753ba69148c6c8a07140c4434e8d89ea39ba281c7231f150df604a8503012a127c76e8887012a28d45698b5b06fa4432172c2e504353a1604a88e09b4f06bc0d883a69a67306451a8c1c9947309c51a8c2a98cb1184a4c4b558cfe47d255acfc9270a238a533c609178118866b78d750c4227aa43bc01d020521c6201823f057921b61c48dd0812b227404a470787ee2d4457894da812b025445094be857302b40538b470a22152212ace2910fa45c20adc3890c51040609b8bea812b127c12a87a90d1a025458f8b5f188e30fc6058c550e46228462687e3105e056c5db88a517ca0ae46fa84dd09a62a145438a39147604043e388c30b9e2ad42bc42c9909e3194838415b988e20bc62a88a517ca2fe42018423146e38344618c71049e11cc1e58bce812b127c12a87a9050e1a344508f09012a2d3c5878c39278a300c61d8c41110e29bc53a896d1932383471786c5065a173c829850b039e3aac4b889e119d23844104826308ea0ec419387eb05ee245204ac8a1093e3c2412a87a9050e1a3404a8b2316c631246278c0d283e221c5378a751ade25b464c8e0d1c5e1b1419685cf20a6142c0e78eab12e227846748e110412098c23a83270fce0bd43a1409594ce228424f8255110e3c244388a6f1ade056c69c88a50592025465187e310da29bc6b787e31f0234e4713896d105e0df436287c9084a2cda04ad2d714de34e46b78ee900f61c1c7258e27043a1104a6c8095080634c2383c70706c22fd2383d4110f522d5411a8a590b0a21dc2e042c98f5229bc6b7815b114a25b469c88f706ba1c1c65187e31c96389c10e8441063a0b243e49289117e34ca383c07914de34e411f8b551c4e1104a6c87071a634f9c9844b55980e310c53a8c991e8e1b2c02b86350cc630942888d91049e0af42018bf494cf228424f82550f521a345338b4f161e30e49e28c031876221c53a8c991c1a38bc6bc86c5065a3a12533c49f11423c2412a87a90d1a22944438a6f14ea299c6b78c9915b62c8c5b18c49189e303460e8be72532383471786c51a62137c71187e72051299e784828710aa29bc53a8e8d1ade343469c8ccd1b4e0dfc5378d391ade3a34784828716aa392c7138ef50602299a5aaca6f1ade3a347848c071a6237ec10e830316a9369e9e793d3180e2ecc6fd90711b4d4f4e3f18f811bf62cfc1be8c04a0530cb410085cf20ca40a48514b5586fe3c241438a6f16aa299c746cc15182e2d0c55d837c94cf29bc6b78a671f0237ec59f8c0506fa301a533c6c114de35bc3e78a75193226943f188ab16ae2b3c6218c0717c238244868a67153232ec4b78959097e08b41bc842e96ab34e46868ef51d1a521c6038c170806137c5aa5029a05252ca6d3c7e30fee22ac5ab8acf180e305c26f86c11b4e321c913c90313de013491353cf9ade343469c8ef51162301c60b8bb31976137c1c8862ca77341c4704423384660b7418e52999892303494c8c1c84ab09546f74515907214543b3539f87de0f2a9b6c24f07954b2616e92c8a103005c840536b8b8a1d9a98fc44b1f2945b6360916ca63b235459d5307a02a230c191832d05354c061f785230a3e4d1c57893c2a3ff096441d80a4a31b16ac3a0510991be2cea701ce031779433e36685c099df34e46b787f723fe495a533c72314de35bc3e78a7519322a646778d391a1a22fc0e780a50ece00f42e78a67123d42ae46f8bea84ab228412a4a319a7234346098b0f169e2b1c53386bf14623f862d488ac9f6b113c8c64f8b94de35bc0ad8e6f8cee1aa20adc4cd1cde056a5acc30b16b1095612a8ca29e0b141c084865e9947237c5fa4a678dee31a464387e58d8246e445847cf89c21fdc3a0425584aa176a3d9c5cb23b509563e7849f0f6620bc3f28255118242ac5958aa3173e221c1beca6f14ea35bc69c8c991c963c1477a8e271c5e2a6436283010b4e068c8324255905e3c2429b825514ce23544608b3b110e0df45374a6787aa3db453384bd16c5299e6e58f090a6e221c1becd6f19de29d464c8e0d06fa38ba25ecdcb084735bc69c809484ab20bc44491d3118229bc53a8d6f193233bc717825511aa2cec1bec6c5105e108a12ac8890d8a29d464c8e2f14de35bc6778d39105e474c12a825b04b223041bf837d1946108e0e785cf12da096c12c803d011e3aac4de89d108fe12f453389ea86fb1a3459d81cf0b9e25b469c803d20a63aac4b889d1097a27ac211837d00ce0b447f044bd8b9e190c25e851699472ccc5b183ef0129299e1bd842b1f6a12ec65144238846389c5fd437d93c225c41be47e5893e13023e7ca672952299c3e790ce834f07440d381fc8f9f299c46a849f22ea29d464c8e0d0d8a20bc4608e2f1a8e29bc4b68d6f1ef23c243468bf10fca2e921bec37d001615e43e387cf0fce0c9a3f2cb8b109e0cb42e790f9088a467c11487e494cf237c5334ec99396138a742c5cf039e247a6f1c2291c95299e5338bfa8fcb) (ReplayFast.packedGroup 6 0x4d640b34ec586da3b12592c27b1649363e33d8d8e90e30d6c438546b86da5292a34c663281115c633785709caf0f9472b4caf84f632ba93bc48724ed1ece2cd87b2a8cf0dfc51751db8b36476a8e5c633239501ae18d806aa48f103c923425d905209743b454658e462ae249dc0bb298d22f645e893b08d13dbe122875481932274064497d89be2f520a7c97d181d03260648f6f0cda237444c88d9029e0fd4450905a829f3dbc064866d1132236446e946507fe053aa32c8dd114234c2a2dc4a5058d5146a168243058e0b0c1ab82849edf23747b7543184865362a16c23d235d4f067478d971bfd3dbe9e080c928622364a1683f5227a226497f86830e2e1ac4a3188a114d63dbc3a9544d8486102c8d7543197a60324a168bed11b22fcc5fb8beb174a18241b6808b07fe22643418be90a224944890513d8d0e44f2a16c8d914bb2f4c8048f2e91fb23f452e5427847a32b2a0ac40d22694f6620a9134a78323745fd88dd17e24ea65f988d927814cce0e981fc805f0f8c017532f87b22dba699cd3318254bfe08183a7075211bc97f52d7862e01ea081c0cd0352040a938cbe916de038c76a5173999a152a064c89d012a032486bc8dd17e51e9646e814e819350b406480950f4a23745d28bd30f42022a51eca3d0a9141068208d168f4b02548b9809525ae1eac064942d0d1a228478494050f4a49cc28388dd21ae310460e8c0d24ce49c286bc281225a2a147758bf1146a1d0460c84df18111e963d28281280a51f49978c3b187a300c86b8c20a65f328c51a8d3318124eec93852d7819250b496b531f97ee28d45f852d7a74e511c1408a351559499e4128c52a2b3209461e47a595b62d8c6298c41183a303461588250f4922462df881c81930254064926722b2224498f809524ce50b4064915911424b5c535840720b7416c5e9531f819202541fa926722b229ac96b8891912218d2933c095019245cea1688a1102a43560089038a09709fc83d50398d9619e431a4daf80324f62064c8a1012a50b4064947d140b23742ad40c9812a032481c87a10f3e50b41fa904b24ce41d412291cf025e412c1fa88dd0cda50c49979333074d14e66d78e9881930254a2088a1012a40e43d0879f22b250b434680c9140a2ffc603872b0a7128165028fff91ba2f4a74dc5d70b5e181a502d47d140a3ffc74d90d728753ffe3ee943a940b2f8c625872b21a90326a3e942701922adc57f8b3f17aa2ffc603872b118640f42398c7d20f628dc7ff40c9a84e51f41fa80c9140a2f6474dcc251182230c880935308f24ea2502c3f50a2228145f093e91d35281628894150212281486bc72b1aca28dc69c896d139a45cc3e44a05959e2c5c5ab8c170c1246dc3278a01140a343469c8ccd21ae459c457931f11855056a0a943b91ba2fd2064d47d0fb21fd43ee87f30eb22f845678b1716ae2e6460b8c25047a4f3428891b7239e04243278a05141232648ab8d17118621fc39680c92145509ea3e83f5184e312c9f893bb1d371cac7658e9aa82b352423986c4a4cf0fd4a13511186220c4c1d55039a07244423d2c60909be1e949338a370fe21fbca0a5111a882025281cd1112072025274dcd4902123a6a888c095285a23749e050d597362f3488890d49f17005c7c54e21843a3882140c28117c5484e07e840d0d02484aa17c2150089465e8cb8b90a7874d1c9e1542d91b20252a13d04b1da5505668694151c8d4db600f81329d374db474d4a95952a2f5aa0ad4150c5114e65c68c0717fa2f545df86090a723b6aa0dc82f184950560d08a16a7a70f5c5db53cf84820c7252fc0e514bd3fe67fc8c28a76f09143ac538b97d62e947348b6ea70b090c916530d92da2fd45fb91dd17e14bfe18b81ab00f546362d3918c85d70c3c1754e4f97be2f8c5ea8bd91c9e2f8295ec1f70e414aae39684e48fab1f5410d5299a61a2f7c5f1882117c14a262018d4c9e0f1cac783523d966e4762914c1d503be05aa89cc017003244e45105207880651aa8c2c403074d44469f8923d179944361ad84aea15f4edc6295029a13a111c9554a9d87ca2a7215ccb5305722cfa7c5c019003628827b1c1230085297e06e8a5e812b227404a4f578c86230279dc7110ac53ba65d183e716d93a367ab8d949d0b25b46554e6f862e0c4c15e4d5d918a357c6ae4e3f8e4638fa6c7c0fb231d28c6342840901f207dc4ff449fa57a4b5a1bec3890e89082e96a8b552716142204ac095093e082c61e8c39104a2304105849f012a1ebc3d68edd1d0a0df46108c41187230f44128b4f158e14dc3468d8f175e39bc5bc83e7111229bc53a8d391d723a341f3888914de34e48b28a751d72343437a8b4f158e304c5188fb51bfe45bc35f8867190e27bc9034e6f988220946108887081e1a1402981fb02da05ac0658b4f158e1a345378a751a723ae47378e8d8c364bfc8884e6f975e29bc69c916514ea3ae437a86e9020a28c4368916f0e4217b44334d8f8416127c04a87af0f5a3a141be8c39187a20946c78677114a3a34737918f28aa4ffc27580f71441363e61e8edd188230844438a6f1a721bd44528bdd2202459c518437d8cd61bec61c8c3d104a230c239837d0cb2147c1fb8af116a200ca1bec8a528a9082e24f809504163b741be8c4511424612281c5f3215d0df64438c49188a1fb45658b1316a6)))) (q (q (q (ReplayFast.packedGroup 6 0x1a1408f81df03de025c4ff852101f215a42b385b72b974c2c886807aab9309c41ab82c4ab8f14942fb8564ab8b221c62a55c3ab820b1425783c905095706050809d06ae0b146be84aeab7f103c02989ff0ad2159c0fa85b726f34c2c9bc807a8a6b0a14050809d0a6956f6021813b2b7708d413582c28a6b14d400f813a8577047c0f782baab733ccc13992489f830f9c1b88fc0870b35bc7258223109e34e43928ef51c4e46341c2844f13d624347e19086ab6f1e243a955b5867221ea968c0ff081a1a04968816cab67048c9ad878292bb196c09395108643080419082fb12b956c65f28ec5176d07060e081bf077956be39889eaab5b1e2caa85583ab06306a441cbbd17e22dbc1b988829b5f006c6d755ab8f1642b2ad4ca5310d1569e3f487eb1219296600d801700322962ad2cb8b07d22dbaad1c5f310bd478e3f991e29b6f36dc1dd488397da2fd46478725110526064c0864eab43203c43d559f983a30647398c12ab3b1e143bc4cfb99f6221aa88c0172a214f960bd8203086946868b393e5234151965f68bf317d618245de8bf117a60dcca32559ba48e0854142559997860f6c5d55597979a0f6c5da4e959d2a222aacac7252b0b0f6cac24a1d921a38244758a1d022a4122a6cc17b086922f612188bd29b1564e18582e8ab23090c20483a4ab1f0874a52558d84e64ddaaadc1252ab548e601f803b24722c1aac5c7e1069a218250ec90b11c6045450e5589807e00ec8f88b06ab0f137c6e85581ab022fd2ac2c36b25bd560e60584df187d56065f4917f17e155fe1b98738aafb2b34120807a845b255c116557b8f0e178aabcc03b1dfd55de3ca9020aaeb31dc8835573981e30645fe8d65182955c61fe805306b155be59790f9165555b65cf87ed173555ae5f887ed17f502d63f680b4a59701ac96555699882364c624549b98562e0c5dc8bd107ce526aab3cec517a54a16a53928516d1559612082be94a3103c5284ca78f8e329ca0b556389923c92ab0cc4f0e4a3102aafc52109951f363e68c24aabb2ecc5da89cd17713f9e1228fe6aab70fcc1e644c78a0e14f4263555986ba08fc163555784761d52aaac0fd075902d605a8886aaa70d74163831910f553de98594f6aaa310249634ced99da152a9e4d3c914dd553e6208bb9233e2e7aaa6c5df14c21d4ca5d94fc863b0d6c25782a70639552e7bc8cc680231d2c008554989ce1502aa3c45706aa12ba768c1ef1da14f2e9e58bf0aa8b09c49bb553faa7e2feaaa1c5210ac13176078863a893f1a048fa80fd081a127c340840d18ba004444c55418cfa3582a9fcbd31d8a2e92810c84b204154f629885e2aa7732b47d7824700f213f2a9cc27307fe54de9248f32aa6b177c26485e2aa671e5413983ff02e21dfc5388f32a6574cac548470f8e1e2262a98c7d90ea65012a97cbe31ee22f32a96c40d150537a66f48018aa5717942f48778aa531a1c771433986720cd43bd433f86760cfc3bd552797e22d845f45525987a2dfc5cd802f181149169228c18aa4714bc939552189be08a45c64e139c26303a3a3ceeb0e8e0e244a8550d9c965432a8fcc091046301aa8ec54d0e41546e3bb887aaa3314ac26555178bc635f4538877aaa2b0d144285513808a011c3bf551180360064a77550f97e22fd43ed8bf6aa1b402c603550b975e0dac5e343438efe1de41a18850a6af4d5c56252459046305a2f1c77f248a1de22efc5e30bbe1de2a84c77b0bce1dfaa83d4fb1705541639587c8aa0730ac60e8c41181a2ee45cf8b830c1200baa80c0211f5d53fe5ee8bdf17c628d45f354fda9f21d4c2da807a94cf299c5e14ca39946308a761c36b1d8553ee5bd8b7f146a2de298fd31f17e54ef69de8beca9f31d5c18c8752a917522c5e454f7848a0eaa771c41514ad19265768ee28193032446d88a50c9149ee5d88bb924f62ebaa7ac0e3073132265678b1716ae3222a79cac7161e2d3c64454f18b7e2062a77c04700861982126c24d1ea153b65dc8bd106d62ee45e88b8329d70f6473454e98252100489a8fac86b30d64a73c26f058953966248c410e4632ea064c8a501921ba44509122a9c704c492c5271a4e22fc2a70c0e3029536662068d98a9bf10546cc54898f42102ca4454d7998635f46a44e0f87fe383a263c4c70cc137060948dc08a0b16f428251359afa0f3a894d1291161104e2099134a7974f2c5fd54bf97ea3a645428a3915c552f61bb88ea9a6734cc60a4f3f901a3cfaa5dc07700ea2062a5cc075048a2b32a26c7a1289952a68df91c3074e091407c807aa94b1d640088754996732cc28c53838a264e0a027c9011c12013c11282a2a93b045459c5497899a151aa4ac68919b31eac66c54938a0e1582651cca31841522ea458bd0a9231a0c53d548f8f464b1aa44c243285a520e16382c3066a0a12324c649019151fe0e28f3095c72e2c5718bbca8f71ba478b4a4b802e006c00c8a4a9043208460b547186b60904923546f81ca189aa36c7f1045632e28d0d16723414aee23192baa61f182c987433388be0cca853cf81214d3e1e01f8f869e6b3e0479a53c387de4f0a91ecaaf24794f1e0ec93c6a7af07649eb532d836e4cb29cdd13527354b1612d92c4810f0dfc043425d8e5e097289cc01b227112ae04d84aaa79b186c9e6538180424e02419c72b1065370e1f98dc2a6b3) (ReplayFast.packedGroup 6 0x45c44964a278f22289a496c01b0032005c5108a0b137e00dc01191391c3e22bc496900aaa73005c00c801b008e2304a8dc81f1589544ea73888713f5536e376861129ce27ec00c801b002e011c50589bf006e31fc4438a6f14da348c42e8d5511823b5c23981cb103e0cc4a6d877d18d23fd43c590b114413d9652594e713f6288c7b28b4d29df31dc0594f659496288c28894e713f6006c00c8017008231fc04a888714ea29b464c8c791a4653bc6d78361058a100c1fb840f213a3fd45128f6502263bdc45f8636a9df40f42888a0b137e00dc4128d810c6e4e0c46186f7105211cca6d8a649cd3006c00c8017008231fc16282c107aa100c1fb840f043a42747fa8a2506d639a2a73c8dd247d3bee77d876ca8a31bb46c0540f802e006400d9512a7bb03ec0fb81649623180458853b598fe3db44608a23103e1df29d7c6770db6418a858c115076e42c29c8c6132b5d4d9e00d8017278648fa7ecc63b0b763c2a64ec66b0a4e197a414c115193a1db43b588291fb106e60dc86e69ee719ec82e470d8db23dca091c67300a6102409381230e1a011a959c52d0cb64a8e09381231bd2010a950c65703c2178a882c5271cda44142ee8342a18b3e74524d2b30efd1fee44488c114ea1ba464c90c48f83407c817812726811ce662f852d04e61e2ca84958d2546544c79692a129c514661ff8a56895b34e4686860b244222b43128305033e16a470488f100d224ac4e58a490f821ce40738387095a14644f54739801602f439c84e48f83343430586250b5227a426f84d10ff612b407380bd017627ac3e0930e895b343431285a9208612b44714011802240e28a4d09922914cae33c918ea5b74ac4791505fa0be2802969d2db24b14ac64518bf481972a44065932aa49722942ad4f4d80423e7a540cf4d1502303a7b8cf7128be0f02923d21d0c5244d660684df18813d365408f4ca1e72fec35b8beaa17f3c6c7b8445f88be10fa7acc7030cda196a4fec9fd029507ae09281eb01f2058a77fc4011f763eb40948dd70bca124489a450f84b6143c413876c9d8322b4458859f032a4b82730c6e921e5335e43892b49907227c82d4c5d8d66450a5a2d49900f521ce3338cd7196121c604f81e1194a419a3d5c63b26ce032c00f86039962346c32e45af8d023172048c7ef0121159e8468cba8aab091403d45538042153e10a8f9e8a6b142c2878c6a8a630f6c1b590828a33466c39887fa895b3b941b787fb092b1ccc4f5446d8f2a54e218ec54f09fa14c4318911c8633177c2c9430b91e6274c3048ffb0c963bfc00585188577362c62f848914e1092e29084ed0ac903b6029840f2b92047c1b09393248e31fc0f780ed00ea0c64185831704820c7491481df0cfe058c08292b104961ddc2a99552849715944378f4081db014c08f8361081e4e4c923826d08da01ec12580ed285e1484276856510e656da076c40f01da0aea236c07700f2180c12584f7102e546c2b2411f8d0a047a142c7a32aa109a620780532b360b1208fc11f00a6376a08fc8d70aaa047c29a812702461a145a28129081e014c134835706820af4438823500f6010c27485871d8109a64518494823f155434284ad023e14d43d1820b024e048c3d4840f00a6205414280430ace08d4a0793dd08da09a492c884d217d0a163428b450a6a04a4105811f095a1eac04a87a300a6008428f85af0ac613a4985807b047e21c49d78284968b103c07c86df83ea27fa2d7d40f099616bc2eb85948aab14d409381230d0a103c02985550ace147c2b193910dbd29166288c471906313236fc685081e1b7c4ff81f526f11b7e20780f9029a572a2b3c043046a09a492c85230ac617dc73045558a6a049c0948123023e103c0298555029a07d42b3925926f213a4021823504d1159e05092d3004213a4142887100f5155629a820b095a1e8c9ee81270d0a103c02989ff01f2572c27494af046a09a492c87010acd14d608f84ad0f5602543d487a30d0a103c0298555024a048436f8b4501a603e40a685351eb229142668d331dba2a046e84f598bf6180492c84872b952916029840f0d0a12b42aa81210dbe2d1407c814d0a6a1eac3d487a3023e04242b18507249914d623285351eb252bc11f82b700f612bc27493470a3a29125a2c685081e07ec4ff46df8d0a1b7a2aac6850aaa1b7e07e863b16aa16ec90345558d0a103c029855503f638722aac4ad0f561e8c3d4811f0d0a0424207805303be07bc4ff80f92b9601e45a285070aaa492c36f924d9a663b748f88ca2a49707843904b4583be572c5a294af09d24e442b14b4583be572c0f087a30042159a540c60b0c12307a2b3c6010ac62a043904535846a11949da44ad823e1a142078053095a027c093812503de51445a285350042493229ac4ad0d0a103c0f789ff00a6047c07c809f024e43740929483047e180403d44ad823e1a1420780530ace27fcadf853524b2148c28e95bd003a048414284ad058914d634295bf023e103c0298357248e0b1411a826f0a6a048c28f865729dd159e08f8685081e014c07e80ef01f2053438694af2b86159c28e851f24b204ec1ab94e68e1b008411a942d0e1a0064ade85232495570ea5784e9261601ec1ad95c2823f1a1420780530f2e572408f92590a4a56fc2b480ef0bba362c6c2813a823f1e5c2078053271a)) (q (ReplayFast.packedGroup 6 0x3aac337865b02121d8463a41238a3e048a525d1f525aa16ec961476186e631e493f876104be3f0c4a74821944e2ef44448a6d18f2208498488c51aaa228c3748bed17a619bc84f8fa090432fcc4448a7519322ef49f388a317ea20847064a2797f62fcc5de8b3b15662dbc982940314b229bc53a8a6d17de34e44d28c9918f2292c5f88cef1532298c9f388a317ea289c1da8e0c94c72fcc6bd8bbd16762bec55993090d8a231445186f317a6242c6348373217e27d4704897104be112c0b994c694b322844528d3094972ef45258bf51146226c5e993e717f60dcc683888917ee057484b87ff171626bc5d24a4b977a20bc4448a75193238344618821876a2224537882f0e5620845f6891d0ff6182c3318bea87833b6c64d83c0944f1cac4468a6f14ea29b44f58fb7193231e430c8e0d1c5e47dc6904a25844600240518393033e3e3a511c6110c162fb43328bea9443270453f4a13ab1a1ce41398c5f14e2077c1e74a1187fe1e84adc4a0b807600f459c8af293f7230419888c4937f05dca6348218c2241022a8c6ed0aa1142e5608bc289571bb403892da89331e7c53e84f9231215ac38c90f4808f208460c40378b7a18d2011c4df16e1006e1fa83a680332f2c8bf8bc6802f539c4fd850b14c6221c5378d6f0046420424c84ab14b2378c7c580371446006400d8017008e4d5c3c2944e93731afc3f488ac8957228c50844999372142c531849908e628444518017213a006400d84ab0842539c4fd888714de34e46b780371446008c8408047141626fc52c885122a21e143c78a211496389c77a8e4b0e4a38a40d1822723b12846a7380232102006c00c8017142626e4239844508ea42742558a649373006c00b8019006e288c023951b11851c561cb8393033e0c148f2450b91ae48fa24cc0170036006401b8a23008e2b12087c04b224900de91f8017003600648f080232102539c4fd801b0032005c4438a6d18f2043c53480371426289c1e0936714c90f061ef825b217500de24c80371eda0f0201bc50b0032006c00b810f14d2539c4fd80232102221c5368c7914ea32645378d0d141626fc01b88bf039e455c38a89b907be096c7338829153621fc39688f3077e23ac50f80b9243a1be24dcc01b0032005c92c8c7f14211c56a7389fb004642044438a751932455c239850b1392006400d8017021e29a46a38a6f1a1a26fc01b925918fe47fc12c847b0ed2299443e872d09561c54475909d144a44fc06e9011226e18a435f804b09c9142e00c801b002e043c53494e713f6008c840888714ea32646a38a6f1a72282c4df803724b231fc285909d07ca3ed4513842109322b5446081cf1372096423d83230ed2299414d887d0e2a0894512890d0d7e37824dcc9b91d5611fc12d8a9a95ab539c4fd88870032006c00b810f14d2142c5138499141600dc92c8c7f107220ec755847d142328445324a27a9ce27ec5378d39213a3ed4011908107ca26946ba801b0032005c5058037142640a422290971aba230a285d4e713f6221c53a8c990a16230c4128dae8a17008c840801b0032005c505803708e612ac7fa825b08f611f454d8eaa89331b141e0c8a314b1043ea7389fb004642044438a6d18f229d464c801b0032005c50589bf006e12641ef825b1536289c43f836b06e60ddc1ba8e67213a284c41d93e1144a142c4758eab08fa043c1e0450b8036005c00c8499144e539c4fd80232102096c4438a75193221fc3b5804724b2142c2898a4b19924ce2513ca2709312a6e6d188390b9e1db2513c0232102539c4fd888714ea326476d8a590036005c00c815d08ea475224cc01b002e006453284990c36539c4fd80232102221c53789a51aea34e450589bf24b231fc9e1909d07ca289c43f8a11142640a4222909727f23eac74791b3198e064c7e64a279f12284c508c48107a524b6440887d1cce22fc0ae4499a9ce005c00c801b125a4ce43088a1113f6221c53a8c990932228452c492d8032006c00b866315a912663ae80190036005c02392591eda38bc37486432672332424c482994da31e412d83df14ea32643b4887f077e0eec0e5872d0eda455c6918d471d5a044c08a90e311c63bb489b471f8d46167c45646eb8c221bb47be864b097615ea011d23f1b5e008c99c801b0032005c54d8d412a21010630287a90ad100ce37586111be6144475486ef1051008e00c801b002e478402085370032006c00b804718fe22a438f80330f2e1df440f88c10dee1bd401188df10a1008e00d8019002e2884a7389fb110e29d475c8047141600dc63f8a27004644e4739885f10c2168c2f9916f18e500ce46f80328e3f010449687a329ce27ec4438a751d7229bc6ba80190036005c0238a59276a1bb4508917d14d239a41a483610e3e008a496c92d144622845a686ed1b0236be46f8dae925b01043d1940e8083006400d8017008e31fc5258f6529b6544c5378a751d72235c53195390dee1bd49aa8d751a7234346b780190036005c0238a0b008226fc01b8c7f144224b43c883612726289c734840314b20e1484e492d850e496400d8019002e44e4457892d14ca4cdc1099028925b539c4fd9139115e006c00c80171442008c73981a3141600dc70f8c691216281c4bc892d0d86019c2f8912e925b539c4fd9139115e006c00c80171442008c73981a30c12) (ReplayFast.packedGroup 6 0xa9257ccd231aaa2be43274c5b94da348c5378ad316b630f46198bcd1636208461342a5902a228cadc88a10fa231643bd824f054a12bc2398887168b29b463c8c5b18e9026e2018f6726162d1204cc09b0132005a63acb07168e2afc6158bd9184e31ce0618c1e98b7355457c8bc524fe2f6a62ccc35179e2f946148b4d8dda2c72594ca6f1a7222b496c8c2a95ab100c1d3920700d616f431e4ac583f61a145284a7984e61e444d34a2798361adc61a4847908e211400b4a239e0219824e2c6ed186d232e85188cb18d1246e12d8da490433c9c30886ed1aaa3b5c4fd90b118d11ef62928f408beb2dd45c88bff181e00bc6104597988a2f34a4f8b9a897b2f641b98bc284af0fcc7d641618c6a18e427a80ff00f504b625e812d17ee095c5f4816117a6228c44f88a517ea2fec5f785f51d32165c35990f317e219dc59445f5897a38122cbcbfb1d321acc87983778cee418a0b0c4bd02c2222a12bc12d17ee12f45de8b3b15f62acc4448a6f14ea058469c8eb917a6228c44f88a517ea400ca468bfb17de1f7487088610de21bcc70f88ad115e0bf497a41619e3604b45fb8b3b15f62acc90a8bf5113622845fd80c317dd04b625e8bbd025a05845f788a1114a2fd45e993e706e61b145f98ac5217e093c2ad881f25264a0c5f8416182c22fb412b8bfb1136227c9f3837717d24c246e6902e86ef095c5fd889f27ce226c9848bbd04ae2fec44f8bd306ee207c6384377897a222c5de825717f6227c5e9837327ce226c5fa816117da215425e8b3b15f629d45368ccd18f2156c9018f231b7a357c85f8fa1106e1ba4283824f0212196c337877b16de1e440878b8a84af215425e8bbd16762bec454859717ea228c5e993e706e60ddc5f48821158a1d7441f90bf049e1dec3c88b8b04ae480c52643778b2e2fd40b08bed06ee469c5f94377977a165c5fa88a317a60dcc9f3812d097a05745c5837717e21c8c8e843778b2e2fd445193e717a61ffc1bb89af212e2e922cbc4bd0b2e38142fa45978f7222a4346816117da12f435990f30cc618d426687bd17d2418c27a84eb17e2165c3f1891b17e633dc92b491b99b63b843c7911525411ef63dc88a90d1a05845f686b321e6229c3318635099a12f441087bd17e21c943f187fb992622223dec16117da44740698663177a1e146df87bd25421c0c32e80172a2e37a4828833f26b603dc0668ba5087e0dac220954a8f7b1e140b08bed0cc6417488e80d30cb61efc08494af16de4ad46b581d317164a6c11b8fe28beb3bd445888ad17e21fa43ec87b911521a34096816117da2ef459d8ab3114e10843de8be91b361e6c5f58753099a0ddc53785f51a1a1ba4315819f18de4b849758bf28f7f36fc95986588f7b1f6425e88a910421e143a984cd0fd21fac096816117da2ef459d8afb1566222c5378a6d1a1a31e43128beb160a198c2fa86e90de21bcc32d81090f7a230c23d8c69190e063c227807b29722e923dec81f117e488c3bd45f594de27a43de412d82c22fb45138bd3114a2fbc3058beb0cc605845f684bd10fa289c5e988a317ea227c5fd88a517de185c30c87fb17d22084511812d0cb61ba432e85070c16220442a8bbd16762bec5598889118229bc53a8a6d14f2207c41a88371ade34e46668c790ef6480c12792091d5626b44e289ed1f862b545f885f5115a1f643df8fe3043a246a2fac6bb0bea552256ace4b1c4e3bd4111830103461142511cb3b15f61e443c2888917162fc453787e31ade34e445687431c521af44fc412d897a289c5e9889f114a2fbc0b088a317ea1fec5f4882117da2ef459d8afb156636fc9508659021222044448a6d18f2480c82483bf049e1dec40f9341118204b4378935b1d5607fc7e147fb8c162fac5f68a230ff62fcc8bd8cdb0f1e54ac95047fb905e1fea562c4bd19c9289e440816117da12f45de8b3b15f62acc78d837714ea29b46668c791e5e2c746af90bf1f42480c40f853b0dd2093c08480c51f063aac330865b027a141c5628be9144e1dec3c88b8b04a6012c47584b70a8d289e513889b26112b16511902f17de22849844377897a222a0b0c4bd177a05845f788a517a60ddc6718a7d98f22c743228fa086ef2ef40b08bef114a2f4c1b993e711422fd453e84bd0d8a27ac5f9872517e21e144458a6d18f23cbc40f8db682c3184453e89e9097a2ef459d8afb15661bb4562842111462fd46aa8f271582448c4fd881f106a3aac1bb89eb1f6e0584399959d11d6141c08a91f286ef0dd41bb88eb0aee3df2562c6ed1e4529f625e8d1494cb34a47d040418d0a014c0204a639b4e07f252cc21504f912f65de946118b24c1425e876181fa3adc11f9322897b2ef4a308c59260a0f545f5876117f612f445088a527ce221c5fa8a6f08462fc490a93092aa21e445fb44bd97d61d845fd8bef097a182c8798be9110e35cc53784df1a7229623b0cbbd28c23164982889b113e22745fa8bd317de298c1b9860b157112f65f78bbd097a2fec44f93e7113e2f4c44d8d5517da2c743748c6f261112f662c8bbd28c24c141428bf117de2cec57d8ab3097a2fd44518bd327ce221c0618bf71aaa29943b044bd87aa12f2534c60b223d29963e08bec94c71cac3928bf32b5a2fc252cd22117e2110462d476197a62fcc59d8afb156635ec46188c51aaa20ec37486f317da))) (q (q (ReplayFast.packedGroup 6 0x2144a0281871cd60f54205841107fe49eca45836b265640e468580d3099a328c4a388a52acd39ae42886791131251ea028f09189e3104629941f189238d47358643128d342e36586790df6537c68590eea47f1ba42839066830f214433c8186a0ef41dc3a4509f908e1df2280d23f1779061e0c3881f24220ffc208924a85631ba4a46418790a248443ca8501265e0ac400b877b0ef209b42908097030e1b2c37f909e856314943be82b10bf615a2280c85126724cbc2805339a3464cc437d86cb21dd1406428879523464cc499590390d96431c8a986b10a0254ac37f953ca6631a0420a9210a65f09c40b845e98bd23612428c8d910a1281640f855a90a322944288a0525f72374801485181921e54a998d8b013e027442852f5978630947e98bd8a5b74b6c5eb4019979a00645df52eb87fe484296dcbc1248a31c296cc52d0ef147065d2836b23810a0e1a08282a3832e2c8e08bf4a5871e849bf4a2194421a7a959cb6f174a0f8c5c54d1197d62dbc5d28d1117dd48de5da9237175d49661048e10a47f4cbc5d24f538f42537ca44840b1ea533461368cd0a2f32d9c26f9178a06f137c60245f58bea2eaa068c0d1012d220e4418bd2825740dc5d740438256010a87ecc230dda30ba545ca8b185917a633887930a4e43f42f48d5ca46f2e9c8bf8ba893cb172c168897713ca023c37987b2964b3b9c0948cbf16493cfe3cd8f3ea44b129443d522389e61d628f2c89f173d0c265c28f7907aa3dd41f388df1736022c5c491e516ce3eb41848b90a40f1f643294309914a228c5c9807117310486257920700ea0c2421f88a5197e4c4c090818aa40f4c541e551e58902022c5c451e1871e18a2011c02316e529265248778a3ab10249c7499782260f7472489971f4146f682a954d093a1ac28c3c40b048656ac1638315230d46763368898a30f090c8c3517d8042509a8a8c75309e201ea89cc31106c544be07c83f3074d445607980968a9b15349d550f5881a1a1c69650b18aaa0e9284fc63514c21ac24c0c5e503c2005a4a9c98112a5427613987912a6d425e1f89249267942061fe935c8cfb19f495340eb8292052c05c80eaa09754243bf8f9f284a5402421c021003a50bc3b987549083210442180168aeb15d4456502f904e4dac42f50298e461ca41324ff59aaa309a26bc2ad09ae321a22dc84908b53f361fb8d8c9f571a0420680fd02d13e3e297952b20cd3e2e04f80a109253d966048c0d180628d46024f539ea6015a7a8c6791a8618e482e80f581ea025a78dc36b29d53bb61fa942d04863bb48e78d9f0cda04d2789cf1d10a53bb61fa91cf013a077c8254ed18c164874312917101c2035c9124eb7907611dc4614e6991424a943eb42cf8e5a0b3a727ce4f17c9399e29084eb0ac138b600b827725e6212c1a34e058e0648da6f0c2771ea21dea6d7c52d1b4b19643808d5c9b2f01e416d91bf087d357632e92a10cb1350e95693309a63005c694c7030cb6074c39045e18bc21652664c7550ea6091427d807a993703fc36e863896533d442ac88510bce196245ac82316f9163e3c48505aa56178a157c78b258d011646e8045013222d463f8ea10fb2228415742b59f022b1a157c45526161664220811f06fe0a1c1578029056a14144438a6f14ea35bc69c89a51d7222bc5b18b2318a630346208c37226a2f9c6fd900b0c1652cc43f87270e5252d417a82fb085e10d4430886902ea05dc19885ef18d5141662a8c350c163322157c441023e0aba242cd970c550abe15782b50c1630d43298c36855f0abc694865318350ad660d865318390aae90e86b71c590116201918501de011497d8096808b01148c280d30132047c45a8c7f1d421f642968d431146228410e88dd1502326c1558d5c855f34a4155ccc9110e37445378d0d243a34c2022c403008a212415583a4808b461407780d30132047c45a8c7f1d42141420187d90fa21de43c1879504e209b415a8045055e005c914858f08e612143378a811a522ca46aecb4316062aec60c8c1b18222f5c061888696532a046948cc9110e374459486b71a633c4c6164d2998aa307489a8dd09a4309b410d4ce59092338e425801685571de415587829993314461f8a271de6302a650c485002d326e62a8c0d188230744438ca12015324e3768c2a98ff01dc03a846301f24e6440e42af84e20abc768801698e748a46be4c5b98522b0461a4c598ef654244284b45979a0f845bf409991ae026256ac82318a120866168c3115c230ca04cc09b0b7a16fca088eb308060264136823504360a943e98814854b1e441b082be8133026422a8441013616f475985b50806025caaf84cb15aa14ac9ad80fd0742015c15b8821054a1e448ce42a58fb2205445082a49043100c3ca945a856f4d1c99e42a598b2221c5378a6d1a72348c4578adb16c62c8c6298c4117a230dc6159413237a208204cc09b0b7a3acc2da8403074e0e9487380f7043a08d404b84cb054a141c295935b0eea1dc43c88795056e205445188a10fa62d1400b81f3095e11cc2448098968b0d1c93b8473013331644438a6d168a357c01e8c5b0132355496c8af9185a21f49ca4099968e2afc6158c7317b1025e04b8098854b026c2de85bf0c6a19e404d85bd1d66100c87385b52abe0e9c07b83a5046a132c9ad80572b9214ac00b88df03e6) (ReplayFast.packedGroup 6 0x184437781110c99580e3598720a6d31c049b451638e06458ab00c76b065e1d9aaffc3f321cd57f60788168876b0ed44f555fb8fd63db436290651c5d242635e890896132c249ed46d58c16137c36a455f88e6157c76b55f9833a052a3bece3b25b204143be827b14451ef642287bcabef207c56055f581d2395a9c9c057272512b635b84ac9613237c5844dc9825e3724453449586ea1252af8c3fd2be1141632e8659024e1412951c52d0a5e4a8aaf9c84710f557c60948d2ea43f1bdc90f53cba796237ca025347890e122400b433ba68e095a10cc45506660fbc2408d8d0796076421f833b0432564c6c341d9abe2076400e55f1819e07640c555ef8cc614bc32c55ed9c1202441158748a43316ec27f4da39b4620e490c55eba4920f2a316c4df10fa396c6fd82290456088c7e489011c1216ac2d2862d0a96038c02655e98f16025269dc8871a763ed2af3c66f18c157961ed836b2405578e41c8cf0931f0dac1ed844f131e381aaf0c19f243946a639e91a8abbf237c5e955dd83962312aedd5db17c142de66690b6abb722845ed52d1aa5a04ea874d2ad0c7d129e3aa8cc9048a08f49ca446f87ea2a349988681268243a402c831725a23a0c03d84a7119e11ba661c3f504f2330aaecd039255a229c11c82dd0435330e1e58cc32baf077c09a55d5995e0f4aa04c5272811574e283876caba321cc31d476390fe1d8c1df55cf8446188477240afa31a02baae6c7f1044e402aae1cee7192a09bc78055bf97ae498442946718ce2358402a8e6d0a4e1c4493955bd8e06049c64e55b98d8256be0708df09fc3222c5378d390d7e3f8468c52ef99de4bbaad6c6e90cae39c2acdc78b05763b32256cd0d095a4872aa8c37101ba0e5a310c87d1102188226bd02b0e861d0411184d6aa973a846645549950a39946388b6524fd550e11b8d20935737d44d59176aa7313b4aaf5537813242b2a99c5270cd63692a8dc24509ee2c62826d04d0db603ec82e88132a27350caab80f08fa708dc13687550fa6086aa88c1e12685540602194ed82fa0342a75c3f72b7153a633d863920ba03c2a73c6070bb21c0432c54db9e0e1a4445654d58a0e3d7a2f0c6630a5a41747cc86590db21782a4fc66325861c0438180170e1618d431c84fb01ea0334976807b29130b5c21f52c38cc6196432d852f019e52bc9408639002e1b6495682d725da10fa4fec9fd0c4d31f64118c7c994f1ee4653502f8e4640ba2a8c72b0aa142fe4428444830b0ebc85f40f780424b0a04bc0f7012d06060c0809682fb05f404b412f830a025a082c12f012d03c6078809681df03bc04b40cd819a025a05bc0b7012d007e00f81048317007c0c5401d803a062a099c01d026504d600e8134a8eb2e7c9948c0ca8c32e4c35b8b8ea8b72e0c5cf8d6b1819513e8798beea89b3c7491053c38a4619cc32f53638c161ad426d8d729dff182c35a85a11ae5318e0298c6281e722843ff80f30cf906be5f78ac117d903ce0d787a107f6201446e919d07aa2284a6f80f3114634423a5d4ed18390fee0d787a101e63a841fd874b29be199c3d5851910e61b7466b911c8e9722843ff867d91ba2fb417686ed17dd0fee3d0867c835f0fec9cc87ff1d4222849e183fb1146237407988090e964e54a2681ae8e97511417686ed175a022c5ed41af803a19e436e911d0e963bfc8339363035e176444a544d8ffe237499ac6e905d91d2e3338af50e9622621fdc80501e61ffc1fd8e7f9146511a1fdc0f324d24f0c73f933511421f641fd4fa59f4a18aaa13c8a317b50fee91a949107f62dbc5f780e31e254cd607987ff1146515a73fc9350ffe01649e188a11d421f64a138fef10a62a145438d5314723ae473f808b099e4cd44518b88a66b2094a264e7f96f6100434381f71cfe05ac99a8c22a89b0ebc88b88610696435ca17cd7b0116230c46081cf08fe26f4047803f29a9509e3ec88a101c63c4c7f7541181a648729e1c8dd2785503e35b8e4ca7871ffc9b3d36711464f9a9dacbef0c162faa9d5c0d3021205a29ccc79f0cf94e5636e8f50a71f2dbc5c583dd17794dfe11e821aa6d718945f54eed8dda2fb244ac8950e4103ce45180f294bb35545f640f3900a228475088070ffe1f649b59397235623749b5919d01e6314c6158c4928a230da079d44d26d62264343919d285a297477691cf01e604241d38441115e2a146a98bef1dae2fb29b5c40707ea29729b3d00911854d768108faa95e32bc45a880969cf339e488b4dd39ba62aea9adca751d72217c88088c11542230a0c1c183012d4d5ea169115074d4b5e60c8a951a0e3052962c60910b9484e2769542a22707ec34287209f57005c4248dd89c4b21f4456861d0e8119d61ef8a7514da20a464c8c791a464b14712811710fa21fc8898ce10a763aaa2d7c0992b5504ee07e840d00b24b4409d8675242613ec87392d7075104ee7d5840d0d023a0c0e985af25aa04ea9a0c0fd28e94ce63408898a66b042476b45e98f2617a233ac40d0cea47d438d8e82a65f228c625532b804214b48624d0b880219d47dc8c6126562bc4685532b8cea31842978fb903c653a2877d5172a1254ac877523fa68a12243bf850521df0f2499a4e6b88c612ba685d35b0cae3cb24a3c1e32a2d104612283a4830f2364428889d102a43540c343ff9eda48fc7174187913a)) (q (ReplayFast.packedGroup 6 0xf5e5f68bf715f62acc59d86f50dee233c5fd88a517a6127c5429101121646845f586791b3e0f5c2ad449f8dd222944678bf71dd6127c6cf83f5227a19e4341871717d64bfc35888a12a9a560224fcd531cca22945e98bbd093e2fac304858f11321a1c5b78e150226141c74b927e8b1f0f542068ef916dd127e5de88a517a619e424f91a316de4e3c77c44ff867e49e443d44678dc2119c27f45579ad636d499444ff8dc209141d586e1048a1b9440986330eb10da680f8673024e163c32c4347914a3ffa160c24105810b6616c87d682d305543368169068e1c2c36c86dd1962419c4c191930c750d1e0b488dd02aa450c88e8347098a13fc03b8ed9295e32c44398f590dd24cec1b4957729190da68a18347098a44740aa816909fe01dc76c94af10e63d6499d85991592454c46e8ba511ba4acc65886e91eb2447406988cf0aae172488e80d32286133421088a306d1155e46e88cf195e0f4c2458a71067a2fec7ff87d727b63b121a3c15502d2447446788dd0cda49cc32e84910e021c0c0da8017256a0d1c6ae9458868f1c4c86380d325661ec486685571096545421f8bfb280a0d1c7ff449181623b64a50448f98a6482c6274369a80a123c1b493b0891f2e6c71a8b9886d30da480288c086d30bbc5198c91131a2a1c456941703460da49ad8bb486d308a41cb836b1e290d1e7628aec82d319b464d815500ae05a4939865d0e021c0c3859365002e447495a83f51b3e0d1c3d8827b25fa32f43c1434784de493c19b82bd047e08d403d84ef020905a646788dd28b219b40b488991b5e14bc1a39143223a13fc1cf80970b6e378469843478cda36bc6cf88cf193623740aa86b30d961c2c36c92ad196213fc08481d90c76025c95b84911b2e3ffc5de8bfb2a9249720b4c8cf0cda326c0aa8057112605a49b2863b207218d465892ad03b20da48b1848f0f6257bc2968775002e0d1c04b848b2bb1123ea4c8e6f04de09aca194369a07219b464d8cb103b2233c46e92b7092251641a3d2ad119e14b43ba80971b2e57620b4c8cf11ba05548ca84c500f21b642db85bd223a435404b81690dd21c0438186570a66005ca6b87950ee21dd41b4848f05c236a41a3448f891e38b445341698cda326c46e8cb12666453a0aac66d02aa10346cc816923ea4b5407e871b0e161b649cd919520cd05a60aa8d990cda23740b487371dc6016457e8c73200e156a639c40d025235247738f8b18e52bf687a866d1dc6233c20684cf15fa04a46dc4afd8192228c5fd8ae3a89e2ab6a5f8bf282d3233c46e8bfb02aa233c0b4840d11ba133c5f88beb114a513c3f688a5115a2a1477589f717d24ed426f900b1c4218aa4cac6b718cd05a60b488cf0d590a2e6e095c282d305546cc879500b2342c33688cf1ffe103446e84cf17e22fa45c58bbd17f62fac3f684df132a3bac4fb8e6505161d047d0887d02d126565fd8a85115a31c4a2783d79142400a145cbeb09be3bac4fb8e6520161d04145887d24fe05a60848d7102d2513c72e4155919e05440aa88dd07ae1c4e3ca945887af05441eb85c99ffe511c0458aec87af05540a887b11a1619b42678bfb177a2fc45f48b8b174a1fb41eb88a316762acc57d8b8b174a400c5fa822906d60b2475785c92291055646e88cf17f619b40a888dd119e226489e84cf29be05545f883d5177a2fa45d2956b06d62cec5598afb1716228c114900317ea452472582c90b93113c6b78a53204a523442f90e108f63b3a0aac3d5099e3ffc78693e7288e055489687ed155905565428d39130e409457e4151899e19b4771899511ba44f42e48da51b5e14bca34815102aa1c2c956865b024e3d8c00b823b04ee50dc5028ec682ab233c33688991b5e369429783d511ba3c2c0aa80d301f603c43818d432aae08ec3ec94372a7d05464ca866d1132133c771913d0b9236bc6d2852f28d2054446788dd00b254ec6568a73047608541b48ec715c634a4a8b8e2d114e0554389865702ca2d242ae81b5087d0556336865b02aa2252571ccad04761c2c642865b24a61d4c65e8e2d29e1054633686fb1ae205540a88895231e127464294f88b93233c46e957b114a2fec4518bf317de2fd45718bbd2246470451b868f0b9126563368ee300b223744498db9021204a44ca55d3861e10fa4cac787174a1cdc8048fc717162ef412d83d706d60efc17689950dd23264ae992729b7336e432d557b820e3ffaab9c6bd121932f61a28cbca8d337ac30353d1aae6305a7d1d04b1f46028404e82772a7a55ec2628fae9f473e8c8254ed18d6e3b429adcba311461fb442a8737165e2a9c819812b18ba4764529911a95db2ebc5da87ed2c1244b446e8bb52c1258145d787ed115e112c576912d13ea49ec5c28b2f15de2a9c5db935b28d250245d680c311124f44811913ea8d32e1402c8ba728d222249e88e63227d51a630d87ed165e2bbc5538a6f14ea030c6b78eb9199a2eb484394690b4e17c4283874910d20a5c2a2535b976e2ed45d787ed115e112c57689f5165e2bbc5538ba90d7e214c6438bad110e4d6c4509032ac0b2ebc3f68b2f15de2a9c3368bb7110e29bc331866b0cde35bc6868ba9174e2da46fd91a12c0a456ab04ca8511ee2e1493d9269176e22249e89175227e581e0948e63203e0162b02c0d7233531766b78d390e8222b42668c5c8ddf) (q (ReplayFast.packedGroup 6 0x418485089eaa0c31ccc3f5906098d72c7c56b8c6aa1ab247462343618f3a0d841fb82c6a0c326947db87c320c1428634b8fc3040651aa830cf910869417e8cd89eaa03f41c43fa8c3c9fa30c0c99f8210928f54ac4a34f7391ba236454b86791aea34e45fb8df50fda1f645f88f7307aa295c0454f7386fe330410e87550f42041a747c08902f5325e8878c2e95bf2284a0b4a9791ba2a5c69c844711b22fdc4e69120952f3fbc49a8d39088e48822d6cb3b0b5a23745af45ad9aea111c1b685ad01a6017c02d807f0102017403e8c9729e60e641118adf152e269469c8df51162389c584873b13d622845a586971f8625cca6345ad9aea017c02d807f0102017403e8c9729e62a7459580ab015a0db47478b4b0b5a0f6c1f38b3316762c9c2b88b470c2227ac391872516a62d5c53c8b5b11731fb477645ad9a723a3c5a58d7500be016c03f808100ba01f464b94f311722d0c1b68cc11ee627ac30885ad168d3dce39d8df49d1f325c69c8df511422c226c7c0d32b1e0e6264bcd39088e3a3c45886b31bea1f6445c8b431696221464b83e507ce2cac59395e90cf63dcc6c79513231d16b62d6911c9d1f22e45a19109192e3a3c59d4c9791722d0c64b84cd09f2222453a8ccd15d13a3e5ad808100fe01f402f805b00ba0f941ed83e716562ccc593867b2b363ef44128ac10b922d1a45ccd391d1e22e44bacf8516bd22e635b8b4b1aea111c1b68933164e25d4304861f168e0e5445c83db166525d64ba8b2b06da111c35b8d391bea1f644428b4b1aea34344f5901f01ba0e6410e873b169e57a47e8875aa03f0db44f58d391bea01fc03e805b134a407c4a1897302f641bca35501f86da27ac5958adf152e01746ba844712b2084477e83db16762ccc82f88eb0e5e3b9480f505f8e4e1cb480fcb4f2b362d4a108c73b042125d669c86b71bea221403f807d00b626946ba844706da0f94222839522ee4fe406e861f02f627ac4a2897520dd404e1f184472076382c87d906112962234041803b07c629dc6b481e9029112de25b9012a00f1af470346e780f201d43734fe5990e167c2d491fd0c5501ce77380731f593c5e35991ee8c5f18cc317849e9e2b3b8466d81e102653bb64438cf599ea21a2763c75329f220626b3c789012932a63948af986f2253a556d2fd1fca0f32545c19b033e052a338c7e92bf515be39381771f2240ac2b78c68868f2a2ca96867111ba1e4c78b8346951723740d89458945b1fdc51687ce940b328c54590fd0dda28d461b4895946a1fb49ce88ac90871a7c3f688ad150a27dc46088c513f620ac0e38c6913c2210c2cd84d90af5210e633862b017640aa0f6d2fb118106c646e815983623c5446781ed03620564654841700aa4bec42180c9174a2fec1d78bf717ea2fbc5f586b71d322a1451c8b3b17162fcc419942e83db06c40f6957b114a2fb45fb8bef00e22fd20f6cf1503631e7c78b81b125f607b44528f2f1ffd07b60d8879f119e3c5c0ac805503da210c502889517f63b1c6194a0597f62b8c60c489597f61adc5568bf690871e7c88241ed83da3bb45f741ed836252320dccc310d6e305a0d8c79f1e2e4d9c45181b1047a1d546f08ea11f5651dc0f688430f3e08f43ab80211ffe52442a6947b112906c63cf88cf1e2e228c9f3815900aa1a0c79493672922228486285070a42149c2928a81036228141d581b9048a01ec0be801710960cfc73487d917da2feca2793e7115a2be453f4a05873e445475087548373034409c809d04fa281494741b1873a06e43ab87550a9a3a840d88d6711293ca630084f70ad5271e4e38c0e9e2f1a0c6cf4159a82a0562421d0c50efe3e743e8884282b3233c0ac8f15914655ea771c4cd26d53b661b180791cd13b3e07e849e94e30cd42574689888e44a2209d22114e248721a1c0a1013a1c220acc3430c3605643448413099e0d0c30d8159246a4f64763952d17de2294abd4ec781922b8a344c689186e0324452952d19b2511a1a1c8dd17d61a243cf92a682b3133ca1d94410d6e01c40ac9235099e1a2466c841315590566344879f221634b45f68527220a0d0c0ac952b27853a5e2058a569d1304440868c6a959318942668ac89ce313342838e6fa0be441a72ecbff1856303c7798c208803100499c4e318c1624726f6cd231dad376e0698e309b732f8c4528c329b6b378400b4d999866208c6184d3181e20592685d2671891339e5e68bcb1cfa2f2263bc66d24e61974381936c98e71e1c9954afd89be2c82564c7870ea529c60698441003528ce41191dc91ff11348b0908c87a30fe41e88c271bae3eec2f293471f590f4647f8c09099e31445ad8b1b07f219ec4c681091bb601244438a75199a23044fd88c5214211cc0e583d1224a09cc9dd498d981231447958c45131a141c794498d84e639c247fc8ff1866133c62883f91736016444381fb0cf63d1c536816b02da4e9c5da8d230212034c240812107ca19342208881198d23fe2678c5107f218444c68059110e07ec33d88ff14d926362678c51181218443898c4512773b3438dc4731aa91c4e63b8df28dcb4d1c00b910d04de39ba370c7971bd9172609491631f7646c438080168b1f3a647448e7c893f0ea41228ce7074d0f5e074800912750d1e5f6834717de1bb479188d9114652321a3c34711b20f5a1a3cf17068d) (ReplayFast.packedGroup 6 0x34e46fa8447017e111439b8ade888b30cc3ec821d187a57a43aa43d7a17a0db42d680bf005634e422388b11bea16ac7e889eb060624444bb89a51aea0e5430f908706c21a5c0038b032026531a165c0bf1a7237d41818447116216ac01582110b5a26946ba836d153a42fc1f293f9072a42f47bd84450c3e0b2a1b0c0bf1a7237d41818447116216ac01585ad214255ca17cc16302ce1a1402c42cb8d2e421a05fcd7506da111c1cc80291dfa08442d689a51a7237d445885ab03420f5c39b80bf05f223c47bd894512560b2c1f389eb0f8610bc21a81c7017625cc0bd42cb8b5a084469c8447116237d42d58d7506da0e6401483d70e6e068417c8f7b017e3dcc4d282cb179e27ac23a836085970db47b980bf0b5a084469c8447116237d42d58d75073200a41eb873703420be47bd90d50eba1f641658efd07aa2fe445d8b8101c60f8c60d8b9d24763ad49c948bb827a0ebc69c8447116237d42d58d7506da0e6401481a10b5a0be4643899d04220f5c39b8f7b017e3bf41f684459a7237d47b989a506da27ac22283618f8645da17ccd7506da111c1cc8d39116206846fa8efd1ee6269417c90a5086a071c05d83610d6e53d40bd8943133e22ec23a898c917735d41b68447073234e445881a1134a37d417c8435017642940e383610d6e05ec4a094f50fd60b2c77e85ad06fe0f941ed83091176186c45488df289e2fd457d8e0314f2428c5f6903d17e522ee1ed8a2686c335d41b684470732269469c8df505f210d40b783d70fb20b2c0698efd06fe0d841f283db07ce0c2445d8a2791be2ef245dd0ab0f3a1d543a9823709e603449d688ba86c335d41b684470732269469c8df505f210d405d90a51162068477e8f73183611d41b080e9124e26744c6c44507d90d861658d391bea1f641eb8f730fd631346cd836d134a42945fc8475179e11dc6ba844707320be421a80bb02de071c05f80d31dfa0f542d6813d07c6015c5ce83610f3a29e411b875306b2311c27989eb0e5e1cb463580d10b8624960218016817f35d41b68447073234e445881a11bea0b2c77e8f730b5a269430f80bf124a1fac17c90a5086a071c34b817b128624a407483e721363132492c0bf0c3e06842d5802911e224ac07483e71bdd0f5e6ba836d088e0e6469c88b103421acc6fa85ab0596034c0148efd1ee616b44d28b0907ae187c05f892501d20f9c1ec83e3163e30fc60d8bcf173a41c453c8c47131a10c47ca8839210e1a3488e8c5a931b1a5c84d49259a72111c4588df50b5616b44d2836d124a24ac49f88f105f2429421a84790d2e05ea1ebcd7506da111c1cc8d39116206846fa85ab00523bf47b985ad13d60f5c1f380d5163e30fc8cd93b887af0db44f58d391bea2c243dc8d75088e0e6445881a10b560b2c0148efd04223dcc2d689a506fe0f5c61f8b0f1ef60f94a0c82f9214a0c2453c8435187202ec397872d11da23bc4a2892b12ee43ec4b9d22101d10f5e69c8447116206846fa85ab005216b44d2836d20e23b944788911128a24ac4bb83d7298e1adc74742cb9aea0db4223839900523bf41088f730b5a269469c8c51163637d445883e70b5606841658b09187a407c3dc88f112223824495897707ae187c06e905e859708442238d751dfa3dcc62883e716fe0f6c5e68bf706da0e6469c88b103421acc210837f274e034c01483d512e630640fd85710c3e309c165868513fd0b2e2238d391ee60844882842106fe4e9c6fa87d92bd21d4c6288c0928c60b2c4c68713021231148d8827311423162165cd39088e22c43598df50b56084458d85ad134a0db437486f50d6205bc450843128d60b2c62549738cf618e2108cf730b5a26946ba8d39088e0db46fa88b1139a45942d58a270c3625cc34686bd04223bf41cc802901a6321c4788911125625dc1eb83e7163e418461491b721463552108c973134a34e42238855139a45944588df50b5616b435e802b122225dc87e869712b60db44f58087042125ce513861b1a72111c4588df50b5645942d68d7515ae4484015897307ca534a4b9cad7224234e46fa87ed088e22c48b289cd134a25ca56bc42106fe22a469c8f7310aa30d445086ae944f34e42d68f73229e2b5c42a8c1b234225bc49f8fb5144e111c4588df5134a35d41b68087225a443c1cc514f944e34e442a8df50fda459422389cd11622694890808712e744b40cb946b21fa080c90d8972a25b00ac69c8df50fda111c45885ab22ca27342d689a506da23c44888fd1128a256c4bb89eb045e43f4063820329953a3e69c8fb5088e22c46fa89a506da187c06e89eb02f6071c74751219a72111c4588df50b5645944e685ad134a35d41b68efd07320f9c01481a111e224444a2892b12ee0f5c887c61f01ba27ac74790fb88ee11e483794d89d1f45dc9fc8e8f20dd289e69c84471ee621544588df50b5645944e685ad134a35d41b6868d24421af45138abb160623c4488890d125625dc04390a11dfa0e641f383d6a14334e422388b10d7a37d42d585ad134a0db485090faa21712fc8bb51059866488460c50fd888e0db4218946b065212fa87dcfd113d54186359911d144d404e69c8df50c361fac2238e2711621acc2d585ad1aea0db466e8cc1072a42f484380d32b4e3edc31c89590cf64184003803915ce404c11750618b5616b44d2844706da))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x24de1f282291bc6362480d440780ba020402f807f00b601f438d8c891f0a2d7c0a18b2f07ca218c5b1893716b61e147f187571f0a2d7c0a18b2f07ca334c26687d91f0a2d7c0a18b2f07ca218c5b18ccd127a2cfc27c8b43111229bc2d68b371d021adc203493d814e02b42a54937815602b43ee896a90c7050c5978f8516be0f9402e808100be01fc02d807d0e36322405580a7015a24f44eb8b5b126e1e2459f888914ea3ae46a38ccd0542093c2a48ae90a0e13343ac87d91562218a49ec93d16b6275e1f2805d0102017c03f805b00fa1754a7982290e7d24de040807f00fa017c02d805d29e643e46c48eae880f22945a5414393ae2d7c0a183a9080e2cea0a1c9d716be1c6c0a1893711b22d6a49bc85525f6445a0a1ca27164e034c05380a914aa24dc0a5814307aa0f7408483a516662cec24d8d26944f1c6c4eb8b5f00ba020402f807f00b601f464480ab015a103454180fd11b22cfc5a18b5b25f6219c52a8eeb22fe2d3c3c391ae93af017402f807d00fe020402d89d729e61c6c56f8b63144e322462d8441074a034c65c8b3a93af2b7c5b18a2701a60174040805f00fe016c03e871b1912029c0548ceb235e0f5444589d714ee2d6c6b48acd029603e45934ceb815602b43c28b5b0fba3bb265cc0a701520f54202888b1ada2c9a56fcceb144e034c05380a9110e29dc6b4814b164e2b7c65c83a499d70f5456f83a4944f289c5b191c91675289e6758b2707d21c6c4458a6f1a720174040805f00fe016c03e8c890756110448a89cd0fb2289c5844ceb967610141d44c5b9ed2221a513cfe316b527565848e808e371c6c59d88dd16be029c056888714ea29b475c8ccd1a4627542838549167e149c5a389191b1d277605580ad103e20fc4338b5a93ab3f543bc89d516b5276e20281fb1d0522e605580ad1171275e05580ad0e7e222410e8a750eaa3ae479c49a9a68e0f2a4b5ccf5111124f61f28889127a29d41278eb913aa1dea49ec0ab014e0f948cc478d9676236c5af45b18ffe43ac41f88a10fae16c49528fd48e7f2224675901a8e37226c5b1873f00ba017c03e807f0102016c38d94f3050e029c0568f8516be0fa41ef83e516762c9c5998b2f25761e34342867b110e2cfc5a18a7509be45ca3c6c78d0fda1e4e46f8b5a8f1b32fc05580ad0f1a2a1454389d71d7221a45ad878f1dfa200402c8a2713511e3645788ad088257fc5a186b71b1d1cfe6c38b5f0f1a2d6c02e805f00fa01fc040805b0e3653cc143873f2ade259c52a893d0f262d8a39fcd8716be1e345ad805d00be01f403f808100b61c6ca7980ab014e02b439f824f0542259c52a87930f8b1f145b1479391a22cea39fcd8716be1e4c59f878d16b6029c056873f12d6259c4ed8a550a92141c62d49d5903e445a39fcd8716be017402f807d00fe020402d871b29e60a1c39f901a927b02ac05687c48e7f1e4c10e878d16b61cfc44983a88e7f2cfc10e8e8f0156029c05480ad01a624f4574854909be1cfc2838b430f0604ec40f8b2710c633cc0a5493d81a6029c05489d513ba343449e814b164e03f45a184df1bdd3a3e7158f211675361e02e805f00fa01fc040805b0e3653cc14380ab014e222453a8d47199a55bc150901b049e087477e8b5b1d1e361c1d54fd182624d0a77ec0a7015a20fc3c790b50f053a3e05580ad1676119445c8b629c0714b43c186592a2219726f7c6290c16363e4508b4a9b0f0e9406980a70152223453b8d6902962c9c65cc40516752b7e2328b3a8e371c6c3c28b5b0f0e2d7c05580a715be2cbc1f2888d14ea3ae46a382a1049e316e558911695bf1e1c3c48b3f0f0a316c3c38b5f07d22b7c5934c5b96b62d7c05580a7015a223453a8eb91a8e333480d854b043a133479c875895bf1c6c3c38b5f07aa0f7c59d8b33272e32fc54e877304f209ec513801707520e9c122845526162b5e17385830fad2a763c19343079d289e3b9827904f603bc00b858d0fae228c8138aa900f24fb238dc7750a0e1e2459f87850f0e2d7c4508a2716960f541f483df07ca2c9c5998b2f1dce0f2c38d8b46944f2d6c5af80ab014e02b44468a751d72351c6668869203615143ec900e933f230c46081cf133e289c6348b4b15822d1a513cb0b15822c1a4cfc6f50de2307a4c6d16f069d25ce4578cb91c4a112c2248ca92969250e05f83e51a291f0e05f8dca8d2f110432946138806361a250c07b255a358a218c7530eaa13ec11b8241272a01ea1ebc8a1030d0d8633594088597205c40794dc818f128472940bf9a720b2c14380bf1f6a031a165c9431a72111c22288b11aea0dfc7bc82cb07ad02fe4a18d39088e3dcc22288b11bea1f6405f89a51aea0db414380c7032e42f435e843128d60f541f3946717de11cc1018b6f17d62bec33d8fad17da184c3e18bf0818f34e42228df5088e22c42d580bf060600ac2d689a506da23c47e8894513d61a5c23c8afb06c2031c00493e48d2f34e422388b1017e26948bb93f904061a5c06349439ee611145fc48bb995e1dea0bdc67b0cde533a063c0bf1a7237d41818447116216ac2d6802b122225dc486895911e225144d2836d045e389ca6380c702f602240e3910a888b237c22247c39b1e463a309c3030056269469c8e270e76531c4f589770c2a184c47744458422021c58d836118663dcc210837f274e) (ReplayFast.packedGroup 6 0x211c993413f960623a458f958911d22c7c3c98b13027e0f7c1f483e515e62b9c5778afb02520cec77380a10a5e09e4511413f91d22c7c4448287160600f401c8a6f14ea29dc6a38d69053e08744ee8af3027e2bbc8a0873f15ce2bec8988af70f262c4c222808b0baa2c8a39fc0390076259209fc04513ba2bcc01c803d14ea351c14f821d05420bec53b8d6914de34e458187931626020c01d8a8f15f60fbc39f8b23027e2c2c5928ae7028e052407080d3075a4c2c2cc8a0d91e2432a09fc8e9163e2c0c30586b72442110409f83ac93bb00e401e8a751a8e0a7c53b8d6914da31e401d927f16722bbc10e8af715f6115401c803b0756415c3e249c5911a31ec50549758f2e149c3398504927b038c56c49378e02325247ec3fd1b811e4e2d6878d14ea32643c9486391be2c6a3edc40319fe1e74121846315991f16069814715cd1e4e01e803f21911e364748887163d1c6e474907c8bbb282c577438d871a22c22d6cb1b11be2bea2a2c88d1ca23faa2a1c7890a4e36142b085dd1ab912961ba94bc884f12d43c089e109ca1f8c2bd43b7808a1bc4379888914de34e44299221060a1adc4f48c69084e3ed41db4427808a250430589e91a1a3f921dbc045060a182c6b98df10b52067c64391d9076e1bcc3788c68876f1a7c21388c4857301146918ffb022a4b1446289fb076e4642152cc55185630740548db2828709cc84b40ad97ae2f9c9108bda8157549c5fd40a9938a30aa053c4a5058a0b1c13692ce8103513c03fd25b115901f692581ae80bf1d5c2628cac80bb1afc7bf405b808a009c8a68050808b25d447e804500ba017c03e807f0102016c05394f3111229d475c80ab015a21a43ed87ed0f25029e022808100fe01f402f805b00ba44245ad80a70f1a3ef2053c0a7008a050c59582b9111229d4666878b141a2ba2053c14316560ae4ad58b2f008a029c0548eb516860a945938df701c635b2152c8631666050c59582b92b562cbc1b582a5049e011449e8a6d18f20efc0848ac516750da6293836885731f648848b5b015602b477642a5808a050c59580ab010201fc03e805f00b602b402e871b16760a943c8878b16b653cc4448a751d72235c3e242a5857224dc5a38543164e19bc59d871b02862cac6d7893d14de0a945a7937715be207ca9b8b63165e16b459b88a31186230423991090dd24b0c11b8b28854b24f453a8ccd0e360ae45a38543164e19bc2828507126e2a0c59f80a7015a1514266877b054a34245b142a594ea3ae45378d6f02862cac59d8543164e103c38d808100fe01f402f805b00ba207c4ee8e7919122d6c725821d054924de38d8a83167e01140a18b2b014e02b45a1893711162d3c53a90b726a9150e38d8a83167e01140a18b2b014e02a4056854316862ac4445454395062cfc15c8b47008a029c05480ad0cc624f453a8a77199a35a40a5814901a6042432e865b0a0e150c266870b0c7d2ac649b8a7514ee2d3c6668d6926aa052c28380e30a864df4597471b80fa01fc02e808100b6017c38d8fbc85732a0c59f8641008a050c59580a7015a222c53a8ccd05721524283877f0f222d6c5588e7895bf19ec826446788ce18f427d846907552a0e8848b5b1506207c73c4a8382862cac38d8b530f2e1dea38dcb3b008a02ac05688df16b6222453a8eb90e35289e22a918493af03ec6a149a983f60fdc34287a3158a014c4ff9471024a3ca403d81b5036e570400b85fb1ed6444a4b5c3f104e64cf43cb9248927b01144454937808a029c05684df19da223247ed10916b522e61f8948e808b218c59983db07c22cbc5938b3b11be050c5958b5b010201fc03e805f00b6017473c8823104a2d5c5a988d7008a2d8cad588b929e5218e8848b5b110e29d475c8ccd222e207c0a18b2b014e02b44128b5304e61e0c6c585070f2e42ca3c9cb6311362d5a0a1cf8516be2cec4438a751d721e4c03e807f00ba020402d805f02863ef405580ad0e351e3641290b9222d1cfe23293ea8e372094433440781c6377a14ec4eb0c690a662968c7682870174040805f00fe016c03e871b191202ac0568143043a0a64a798725053a2d6c3ed87431ade56a214ec29d263a2d8a14ec05d00be01f403f808100b60a64a798f8516be050c10e871b1c82322214cc143043a1c6c05580a7015a0a6459f873f16be1e1c3c68b5b25f6101c14e824f0efe141c51e91168f1b1e3439fc143043a0174040805f00fe016c03e871b191202ac053873f16b6208c88b8a5512ce406c14e921507aa0f7c127847307962cca39fc143043a1cfc3c2814307aa0f941ef83e9165e2ccc59d8b27048a08f465f8b19108e37ac4068779244a1d4c1d384c501dd0a6614c8143221208745ad87890156029c3bf8779049e207c14e840791fa445a14cc143043a0a1c2928299270e06c45af888714ea351c05580a720360a741ea83df049e2ccc4d48b3a85331e349c38b430a4e2d1c30481431e7e1484283821d0156029c2038b2f048a08f403d9115126e222c53a8a6d1a8e348c14c864f049e0424431493787aa0e9c2318b3a90c7148494994ed108d101e2938b470c12141c0a1821d0156029c1f28fb114ea29b46a38d230532193c12781092526207c461847307720f4c599414380ba020402f807f00b601f438d8c8902862cbc7c28b5f10c62d8c49b8407169d)) (q (ReplayFast.packedGroup 6 0x348c962921f1c3e23cc63489f10a06321a09fc11f172a2e5c51a808591be2e6a01fc045000e2e3c5518b9328c239cc256403d823e00ec01c8b8f080a22141d283a7047a091406980f901de2c6479f8b9b110e29bc53a8d0d193200f44aa803f172e021404a8b93243a4792042c4ed0ea653f47508b9921ee39f201fc4ed0f1214846f5856102be159201ecf3f173613b45c38c711fa620945cc8b97100e56da01dc03900764c2c08f8465173e11044428ea509ee22bc45887d90d665184adb8d6703f6180434290cf0e42158437d95628077047c2328b9f08822e544438a6f1a7222bc46f956c807319fc07e803d0a11001e4748b1f15f6001c01c803b007e2bcc1ef83e115d6047c573403f807600e400388e9163e1e4c589803f15ce0fa44b58aea807f00ec09f800715f619fc07e95ff007b4c2c27a86d90c7d00ee01c83d5000e2bec4748b1f0f262c4c57783e507b62bac579879704e64d2a01cc007027e1e4c589867726e600e458785dd16462bec3f6886280731c6c53a8d47007e2bac8a08aef14de34e400385dd164604fc01c8ae716022d5201cc03f15d62c3c38d8a751a8e00e401e829f044e087409f914115de001c33b8afb0f262c4c09e805500762c1c2938cdb1dc22c44381930b27da4ad41d5403b808a1c6c53b8d6914de35bc4748b1f0bba2c8c09f861b007200ec54785450292051c43e861103323a048c69086807f001c09f86770e3629dc6b48a6d1a462bec3c98b13007200ec01f87970bc22bbc08f840315ce326c0428b070ca205240a386e903ce034c3869378810b04fc00386770f262c4c041c5271b49001e3c688e9163e1e4c589844515f604fc0a68aef01322bac0418b1b0bba2c8c5378d6f000e0f541f483df15ce2bcc9a08f67043a205c4008b0f1c962c5a003c04514ee35a45368c7914ea351c5378d391ade2bfc3c98b13088a2bec09f814d15de026457580830fb217745918085007a00e4003803b151e0a7c150821d05f60d444bd8957046216b457983bf10fe38a464388ad034622ba2d6c13f029a2bbc57d803900760fbc9a087c5075105362ee8b2315f61e4c589814d15d616b456f88e9163e222c2d6c08316362bec0a68aeb0f262c4c4748b1f07b64d34579414d91d22c7c1f2888d029a2b9c4748b1f07ca020c58d84450bba2c8c57d813f0f262c4c01e803914de29d453680bf1a8e31e457b82a12282282c1a48b05102e12041fc92ed03ea12ba0a6c8e9163e2bfc0418b1b0f262c4c01e803f1ca64ca453a821d0452333458785d521a1020e57f85ad15de1aa45758083029a2b9a354c8e9163e17745918afb0f262c4c2f083db15e6084c4438af7042229ba2f0c8e9163e17745918afb0f262ba4589414d91d22c7c2ee8b2315f60f944a1888915ee29b463c8a0b029a4c4a2d6caff088a2bec09f879316260264575805901062b9c33d89da810701144748b1f007a00e4041803b151e00fc1f48d6b1ca64ca453a8a771a8e33346b482a10a92052417d85f103322832222caff11d22c7c2ee8b23027e1e4c5898039007600fc2d68445160e221c5378a7514da29dc69c8d75199a348c6b485470a92193c26685f11102184458586cb0bc219ec57386a915de18f40698d6b028e2bac1ea8eb311422c3c2118b168d5301142ee8b2311d22c7c01c808300762a3c8b283e7122e28340a445e18d5204fa222c8e9163e2bfc09f8663088a23e439f444595fe16b42f083d5027e23a458f85dd1646111457786b3255a27147398b0e938b091431787588bc304fc4748b1f0bba2c8c331844515de222453a8ccd0e7e1acc74585e1161d1cfe09f8039007e525c31a45e1827e326c57d8793162600fcad58d4315d6091423087590a1213348688ae6888b23a458f8a27027e198c3c98b1310aa2a0c5878445103e1cfc44488c114da1ba463c865b0cb2282c296877722c61784082473f91d22c7c1f28ab115d517863c98b130e7e49b43aa8af70f16022a222ca83161e289c3c98b1310aa04fc4e286fb0e06005c22295450bc2022c4518af6938b23a458f813f0cc61e4c589865b0cb214b42229163024e529c4e24445827e2a0c58787931626289c42a8afb002e5514575808b088a2bdc10e94370906527a541c8e9163e17745918afb0f262c4c5418aeb15622ba64448adf94de29b405f8c7915ee084c5054ab1827e198c57d88e9163e0f6c1f38af30b922b9a541c2290889289e09f87931626284e38095ee8e7f087411b823d15d62bbc222c8e9163e0f9422245dd91ae2bea2eac4cd245511164748b1f007a00e466a414d827e23a458f8039007600fc0948b07110e29d45368ccd1a46151c2a48651123213342f686e9161619ec3658721029a18fa09fcafb027e2bac3c98b130baa2c3c3c584448bab2c0c4748b1f0bba2b9c09f8aeb0f262c4c01e80390076221cac48a7514da29dc6668c791ad2175457f935f15e60f8493f8a0b028e2bdc57780d3144d111609f8aeb16061e4c589873f14da31e46918445247227761fb8a128e7f23a458f85dd15ce04fc5758df711162bbc1ea92c68bbb1e3457d8b0314ea33343c98b13027e2bac5368d23247225d457f85d5161e31e42078a130889175601c803f2061111601d803d15e649fc57b813f15d6111468285dc888b04fc57588e9163e00f401d927f07b62bdc6828aee8677) (ReplayFast.packedGroup 6 0x101446f80c508aa10840fd820b0076047ca548d33111229bc53a8d391d72326425e91130bda0d941dc88c31a160edc683889518710ede0038ad3173630cc6228c3d23fe0eda1dcc3b9117e165c61e44bd8dd20d964518e00818b00fc46b86730c82053401d811f027a12f49858365111229b463c871109d253fc0628f051f410d9601f820b11ae12f4985840528461ba488986e706c912f601f81fb0ce6180425e87210dd2508a25ec03b029a00fc46b8601097a22143398641023e04f435985bb1c0e110438584e90f5e524c06244bd98a62f9c7e58c48893b07bc093816688234f8ca028e8086cb4c4403d4343807e19cc320814d0076047c202813d110a141c293851f012a0ae4a1688a501890ae60778f6302cd03160228007111229bc5368c79018a0dcc6388b1d08ea030490185d300123e0a062cbdf17ba246c5c440c1808a001c4d2837318e22c7423a8fa1235a480c2e98f83011e0314060897713d63cc421b82f7209d0a96339865882e703bc1d340a9808a22c48f191d880932c2448a403f829a00ec08f81fb0d0a012446b82b900f2180446f80a922261ba41a18365007e1014445817308aa36a425740a991be235c15c86010b32012434281fb029a00ec08f840506fe221435986d90b76222c53781731a7227a421080a90ac2141c20882a4837301146a8849c815310844458a6f13d234e429b8411015230ac46081b90f12342a208c0451502381c45684111576271c60892e1032a1a7a208c045000e381c2088abf183e309c9708e1f032a0edc4c542b98d0a4c2c284804903f6053401d811f0a6e237c202888b14de34e40b994a90372303c60f8c2718563ea461041b9800e01144458a6d14ea3ae45378d391a1a2a0479381b91aa24b1415c8b93186e30cc6168fe10fca387c3f6890b13da38242f991688573001c6a88f271a461bb476b82b902123104a0881668373307460c8c11182601c474588a3037105ce5368a6f1a72343463a81730212059c06984bd152a355460844bd98f2354496284bd17b648745f344bd800e01147938373163a46b437680a91216468461941739a4631e47d08ed717b5012634281fb0092150c46b88df1e8e053401d811f0a6e222c5368c79114a05cc7938465897a480a0b9c007008a222c5368a751d7229bc69c8d0d08ca2f9c5ec8aaf17122f5c5f18e1f258a3f844798c6913e217cc3f2817288cb01140038c79134a1a3420283731f4246b423a90bb18e204246af920f02ce243c0478a7d01f225144bb894f00f60834178904f085f10bc21b819503890ee623988bf1f9e12ba024c4050dfe237c34281fb1c3a01243748f47029a00ec08f8b1d118a0ee422a91e8877311cc4458a751a8e22942578bd917122f5c1a480d907720a82208c045111629bc6868dd31fc212720a6c045000e00ec08f8405170e235c5e8888914da348c0a68e070882142420885030dd21bec46088c513f62f0c533846519c2487c6454503808a104446b8bd1080a00ec0a68e07088214245e0888914de34e44568d0d023e2e1c555837f11be2f342a287f31786119424ed1b925c1119602280071c0e112c5e0888914de34e44568305088229b46918a751a8e2aac5e18a671caa4b147f0921f01a63e5464383ad118631a410e90148823001c0228bc511ae2f4401d814d1c0e11042848bc1111229bc69c88ad1a1a2aac1bf88df179a1fcc06195e125c1053646b8bd1029a2f1435b803f1781053635988df0076235c5e8888914ea3ae408f8b871e8e2f0436086bf029a1bec2a2414d800e011446f8bcd155604f429b8bc3029a1bd437b86e9222617b47cb8c6902e745ac643403b83f61a14281803b0a121c34985403b800e0114281803b07be237c5e6868511ae2f4420281fb1556047c5e0846502e62f142a1930b0a8a2f0c44386f50dee29bc53a8d391d72104488985ed1f2e242c8d088a512a91046359849d1ce610445e3454583f61a142a1930b11ae5024274948a8a871804366872082e7119401d83df1782140c46f88d717a21adc37886ed0de62f0c0b98c6f291505ce00380450a0600ec1ef88df179a1a1446b8bd11556047c29b84e908824c2c22a88b10b3213dc4aa8a85150e29fc2a18a391d72268c5e48eb7104a23cc0478c6922ae446c4f88977190e17cc42f817310ce1f741478e87298d13a634281fb080a0e941d38245047a03bc58c84e90a3e180426585b30e41119601d83df1782237c5e6868511ae2f4409e8537029a15145e2860b08c9151601d83df11be2f3434294091b022f22232cbcd15561192281c03b07be237c5e6868511ae2f44555813d0a6e1ba401f8bc1029a1bec5e2860b08cb1adc2228bc708ca4c2c46084f7104a150c5e44465880a0e941d38245047a2c6407784f70a3e132c2b6858715a215d2222c045000e1adc30587ed0aea22b453f89c11c6a210a0a6c045000e2f045e18a67110e36045368d23258a27ec90f830a807f03f42848461264500f63808703002d00ee08f8405007600f45ca803f173e0e9410e88d511362e6c5708b98807f00f401c803f1b9504fe76b83b31aa900fe09f811f172a2e3c5c3813d1a7200fc0a68e73115a2e6c58491a7114a465cabf8b88829b001c022813d172a00fc69c88a9171e2e1c55185370d821afc1b088df1722465c5cd956d110e22bc53a8a6d1d72))) (q (q (ReplayFast.packedGroup 6 0x322e4518466990f199c64d83f51a862cfc2798a6a990308ecaab830f04350d861b080c898fb28dc5298d931eee40bc156910284ff085413f4c77813a296462c4c7594aa2a1436790e11d32273417e877098db25c42ea4a438fba290c54294da98d703740728af298d32a1474c4c639052223262dc4052aa92e762948f4e8dbf03ec36f4b6390fe0dbc1b88745001e3b225afc3e516bd1b7e20786de8bfb14942fe856896bf08a46894b4f824a318a2fbc05307fa17dc03d924109d60b0c13593ad2bf90b0e1618311058917de27a85f70ad528f61fe89fe927b3fbc4438c3488df0f8c49e440b88de04ea1b3c82b0ba90cd60268a3c858f450c5a78f0a82bf03dc1218e97058e015c0af8e3682b323649cc8158858f090c3d0840b05860b1c19a918706ce38aca4142638ba633a41314b5b83e249f40b2454f8a9e1d525abc7850b611c7638e8fde96ab4a2427d809a8ee7409c3eb87731d612d4e0d095f88aa314442a841d5a52e07540e983cc969f335c4394b4b8bca4ada5a3cf8f04da09c47808017250232c2248c0170916431c24880f5036a0b8421f44918922260caea853296870fd412291c2967f04148e7487190e221ca340c681081a3b3a523c9df0a051ff62b08a470ff92cee956863c966f025c31c4b3381420274a9e4b2f93c21752595c52d1f312ca607e840904860ea23adc4fb0eb50c5632d932d13050b0618a82c0964f09b47a64b2580ea56841888acc893f03f41f98669093d2c8e283959c963f1e7458dc3f1258d15562aa93ec962f03fc9db807a962716b48c14b0f8f3641aa585c67f0c7d2c0e2de875127d90bae3318c2a800b0014147c82526a62302002ce351b8a0bac68381cf0ba633a42cb89e70baa20947839505000a2a145438a3911ee3ae4706888910c20ec4104828f04c5001645788ad03460bdc2ce86910a8600142bc42eb8e56209490a916f06520bac3674ad5904a29d475c916f10c1119e97d84668eeb02841fb93471b611d6e406875a8c2708d4309477183461c6a355cc4d17660f6c5e54631961222b2233cad5189910f662a8e27187d10eea538d1c861b1fac3f4850285d74fd452941db9eea2e749e98bce831b14bc296818d012e03fc318823d08ce1d5c3ac809d0eea3a849bf843b05d50636297852d0ee2076ca8b87870f1606340828f630caa127c31d841d09f61d3ca24418d8a5a1dc40ed80d1087a0c3431e81ad0d560632186c7710a5e14b427d8b030619076e94081da8ee314bc23381df03c6198c32d4631812e18c423381df03c6196a233c0171afa0cf49bf430d80f609141d5934908ce0c3418d8cc9294a1dc473488a6960f3d8c32d4b0381a206ac0be83ab0e9e545a580c23d20ad2bfe2f085d295f719444a24af7a2563ffa4fecb6118710a7e12d804b07ba27dc4b38a39053e0a847bb82fb14e102a61ee8a55150a446c4588c710152066c07089fc94bf283c542869f0d3a2c7452f4af38bba140a577c4df19761d041818a4c95d716b42814a05899e2fcc4128a8117da2fbc5c58be90dda096c2888efa92e73e9c76b44a599461bb45028c32800f001c2524045808a25ca574c04518d52b9e0228f7a8adf001c022856e8c5b001c022862c95bf01149d244ad800e01142564ab5800e01147444671808a19c2558c0452bd92a860038045241d135e022800709ad2a3e003804519152a0e022800725dd19d600380450ce92796003804513c902460228090944b011451248cb808a001c4654535800e011429a4a71800e01147684829800e01144144033808a001c01946eb808a001c375430b800e01141854a67800e01148994a5f808a3b021c2c045000e0e1238ac0450e29043e0038045021d293602294b4943b001c0228a1c944f01148d04a17808a55e2506c0451e89013e022804e9417001c55a49f9808a001c52f49db808a285a4e3c04523b1247e0228007123d25ae02280072249246e022800718f9244602280071499243e02280071901243600380451f21242e003919a91f3001c022920891e7001c0228fda8187011400380c291e3011497048ef808a4b72476c007008a49aa475c007008a3df2474c0071f85238e022901c91ab001c02289f8912b001c5504863808a414a421c04521c51f1602290648f5f001c7e44793800e40aa3c6c007008a428a39fc045000e3e5238dc045210d1b9e00380451f051aa600388ee801f001c0074651800e23b2156c0070559178600388ea8bbb001c47145d5800e011463445d3800e011475545ad808a001c4854597800e01144794575800e0114487408f800e01140474565808a23c22b0c045122101a602280688a8b01144864543808a321a281c0451c1113a60228c6c897b2e5c5ca8a351735104646e8bbc87731f5c2d98e68876f0f3caeb83ca82c34ab433b816086cb4ab488e43438c221bb44cb42a5a9622f920a6c403258d03163cb935c815b116c671403fa38e52ba01dc03f0ce6031446b820b029a00ec152844108aa5024293888914de29b469c8c791b7a02b2152c03f018a56f415286e90e02005c062803f0a4e101408f81fb1182207c3c18f4926ea29c2152c5270549031601f81fb0ce6031437d83430cb1031601f88df11ae00ec08f80c508aa0d94359870b09d2228c442841086cb00fc46f80c503f619cc1b28601097a1c821b2c8d7007e) (ReplayFast.packedGroup 6 0x540d8861b00fa01fc336815501523fbc06488a51ae21bec7ff86592a46228429692fb17e20064542941718e211045de810500364cb443b40199612042446c80150362186c7758e652a1a087474f83d507ea3e8400c40a980fa2fc435b860b11b206c45f48ef317ed01fe5f688d917ee182400a807f07ea01f40d8861b015211cc83d83cd021202ac7f780c910a209e45f888a117d22fd454887ed0e4a376a055ced701e62802054cd551fde228446c92fb118501fe03e80150c3602a40558687081a01fc0649211177a22947ff93e717da06c45f887ed17d22acc5c584df16c246dc88086c10d7e057c22485031e4e16b20afc8c520ee1bdc1138aea81ef02e41de40ab815201f40d888a90c3603dc7f78a810d6e02ac72e40f780fa22949f388a1030e2fb49c78609110502a646c8bf680fb23645fb8015036203dc05487870c3622a446c815f22fa431402f824521ea4e3c03e866d233a31cc040839f073a05c47f7860b0d6e07b44518fff27ce2ef41b990251a1a34e4564885283db22a445381ed0cb60344374816f0d3e270c544893883db4154940933b2a2e0cfc21f41718cda1e1c4508d710df646f203ec0f711b201f47f788a511423ffc97d8f2e80fb03dc03e40a9802a06c430d88d902be03247f780a9099e05545028bc928a22f0a07bc1b1002a186c46c80f721ea133c0aa80c90d063fba07bc01507ea22a430d88d901ee1e1c696870f233a1c5c0f68fef02e22fb20f6c78707ea229445092ff2a9a1ac20b8c01507ea03cc3768a01118a1e9c76b40f791b22fdc30d80c91fde1adc00a83f5036223640af8ed3048a41d45f990090d0619b444c874d1186230429c84730dd22fd483d8659114635b2079c0151a1a34e420940a98c3603247f786b70c1600540d888d902be0dfc5c58b6f17d22ef45f98ab320122fdc025829f015101f646c807d25f6228c9f38a5c815b07c4092816a803f007c7b140818e02548a00ac8d9015a005445287a4802b06c400a88dd17d100567f786b70c1602b40798015036203dc46e808081ef1adc3058baf1de62ed2040c61b115254940408ef3150a2de44fb8dfc815b02b400a88a908da1ab2079c0ad002a06c4454861b0d0e2364267815501e621449758fef1eca328c35b945113f903ce0d888d902aa23740f687a4815b237446c8ba5002a06c45fb80ad02aa03cc452807f80fe3fba079c1b1002a2e9405681550d0e22a430d87a5082a484479180c9094902b630d8bf70a0203cc06488a51ffe3c349f38a97132203dc1dd8c71015a022a07bcbc716d61fb4071956681e706c4454861b1fde020435b8a8513ee49c2056c81f049e05c200ac3471fde1adc1b088d911ba2fdc05680151a261ba45f98bf524e6141c2c74015815a17340d883610cda23640aa867d11ba14043d083471fde1adc07988a30eaa3ffc8348f0d27ce087400a8d39204a2e82056c3610cda23642e6861b0cfa23745fb8a57036203dc3d08155068e3fbc6d78da5054e017c3bb821d142202b49408f5894231adc30d893914f62e845088b6a94f72a144c38501174a0dac9c549399d322fd233ec1b106c219b446c81550b9a19f446e84171a5919f646c85cd068e3fbc35b8af71146380437986f10cfa2a1491088ad1e323e6c182844f15a211ec2d6893915a60c346254939a3c63a64644467d83620d84454861b068e3fbc2e688d902aa2bdc45192fb1c021ba493985071472339c33e88dd15c519f635b860b13ee36245bf8c0917360a7c622436191b217341a38fef0cfa0d8449c467d91ba54a466c43618b9a0d1c0d8861b06c2133c7f7945121ad17362e6878714f61e641a3867c94f717343d08799068e3fbc0d8861b115223740aa92b324d229ec68845cd868e3fbc46e85cd174a236446e866d0a3244f40458fff14f7228c5b78a1181c62fdc5fa87dd1e25173646e913d075e0d1c7f785cd11b22fdc508868397da51445f945cd868e4acc5d28fef0d6e182c3418b6f17da1bb46ff85cd13e51a0e30d88a9084234421a3c8dd068e22947ff88d9020d0d863c38fa2868f23641a342a78f0e4ddc7ce82a700bd0d1e30d88a511ba228406492fb1422156a0d8c61b0d062b9446c81b111ba383c1a38fef06c201f445092fa868f22a434188dd11b2186c1a38bf70d6e29ec8348e99256129ee454861b15ca1e7c34188d9036223741a386b7292a2e943058a7b07aa2a144fb89871b520dac5b7938b01c63e926d4c68315ca236430d81b111ba383c5de4cd9974a2dbc35b8bed1c9a2ef2572c8d91152186c341834711ba2e94454861b0d060d1c6d488dd29863ffc3d28cd916de2fdc1b680e3115251645f892eb0fda14045724da991ba36a46d8c8d903db22947f78bed0dda07b203fc6b70c1601fc54289f71b122fb45f88d618dda11121a3cd61068d36a646c85e911521ab26c7ca391485362601680290c55361e9b886608b9b270446288c113f61a7434f81c70b9a2a3a6b6c06f0ee52b263ec8ac8832702ec0c981789acf228c3184d1d8aee001a0f6c8a303d9344e70088db224533fe67f8eb309ee4c2a67ac44b0e7d33ce8bc8b8c918f231c9394ced8de62a3a428c8a110a133ae3c985d499c723e42814ce18bd205a266bcee10e2239b22acc48726e24d1c424855889c7138c3a24cd58be601a44f84cd383c635f265cd2fb1581)) (q (ReplayFast.packedGroup 6 0x87431c86771802394c0258a6f14ea29dc69c8d471ad23d6c4578e0705fe2d4c38d428b88c24ab498581fb01fa19ec741863f09ea0162022cfef186a0f541c6804518222fbc1458b9307d20f7c5bb8bc501fa19ec767934123ce0c5c0498f2085170e341458fef186a01146088bef01360e4436c80b507aa08d434b83a487230e340228c1117de0f547f78c35158619ec5bb888707c229bc5e28d390136166414588ad115e11043b88301074a11241218bdb185a38fc1098c2e85171dbc619838d008a30445f787ed0fba30b45aa8c30816b351459b404597de1e847f78c35008a2f141f08b77071a2fbc01d8c01110e29bc6b780b5185a137c3f683910e9102d642a8fef186a01145e28bef07c22ddc0fd838d00760f7c5c980b50c360f544548243051630bc759878b2b56017c63f8ea10b7a1de48c095ca851702d40228bc51f962f6a022c61b071a0f547f78c3517de0114616828b07d22e4c121959b074a30bc3ed84411866221c4128a6f14ea343469c8c99139a133c61884cd25110a2e5f7838d07aa2ddc41084a5051624f602c8e62894b186c5408c1f17de02d45ed8ac3094920861c68bef016a2f6c30d8ac31b86307c54084a5927a29bc5368d391a464b1490f88df1866031688085ad144d01165f780b517b60e347f78c35094a0fa43d08b930e6e0dfc7f78c35158621543f68e73110e1afc3608a6f14da35bc69c9167008a38946178ca9267a293424488212016031460044a597de02d45ed838d1fde30d45618b77110e29bc5368d6f1a72348c46f8c330fda44045138e25115e12948058c011b86307c962921f0b5902d61c68a57016a30b46828bee816b0e3452b842106fe3fbc61a8ac3016a2ddc1f08bef178a084c61787a10e46221c5378d6f0f9e34e43f68e731ab622bc3608301138d02d61c68a571fde30d405a8bc514822fbc60088df110e30cc53787ed072235bc80540b5816a2fba52ec543244d02d67f78c35071a295c08f82131802237c61784df016a30ca52bcfef186a2e4c1f483df16ee2fbc1b08bc494833fbc61a83e117de047c5bb499f8e46368c541438d871a2eb2441c1ef169d0e361c68fef186a0f9c5bb83db178a0f945c98bef07aa172460f899f017e2f6c2408f3311be30bc619888318021444508c88714ea32648db88251b02230c68b876d0dee1cbc196826291073fbc61a8bef07b62f141ea83e517260f9c5bb838d133e02fc5ed84811e6630bc46f8c331a7235bc33d89a9110630b43f68743140b0e2c45745c98cf617221c6cfef186a0f9c5bb83db178a2fbc1ea838d14822f6c05f899f94de24f21c6cc111fde30d46e583d51fde30d45f783e517260f6c5e283e716ee307c46f8c331586343469c80bf0fca45948f1838d17b6150c2408f33185e221c53a8eb91932281445787ed185a3604412899f13524b948fc4a0f865a1db2502c441115648cc8e2438d871a39124fed2170ba5278e59883750775270e10182d09363370c01d4939a186168c3b848ff833e271a252c21d0882129462d8c1091071c8c61688758f464a9a100c20104c5214605f8d148ca319444a647a78e5e17823d0c8df18651dde7f7888b18691dbe46f8bee8e3f136439e8007129d12967f78c35110e29bc1c88c01094a3fbc61a888714de34343f68d6f1a72389402e8a6d06fe0c04220821d15860fcc1d680d30c52189c26c873d0d82253c2818565040a26c4505845087231fb47f78c351ade34e47128d0d043a2b0c8b888af09be456c6fd8441060252cc06983910e521c9c5d68a4d11aa0eb406b8bef080a2dda252c03b17dd039e31494b301cd0ef64458a6d10ba3f84575428d86d6222c5368c79235a29bc6ba8d3913d623fc7da83bf077a0a345ba8fe123e61f1406c428d911629dc6b48a6f1aea0dac0718f1b1be2051c14684a48e2f211c949470f867e0ba21e4c3c924911ab63c4852702620414276953509951a1e11b878b24e91a0e41f887a8cfb54dc59493048a731aec29c461788224ae21cfcd350cce1eac31d839f0ead173662a8bd11d3a2e0a2d8c9410325163e7188c1a8a73283c542871e899f090c1f8938501a618a443e8a810ed20a2c1279438894b1b0435f8d751a1a18a41cb83952352081c226921b0a8910560ab843e8827437c6b543478cd60d1a206c5b1107e13fa013c02700560a8a1ffc7f5193e22ba1fdc3e91fe50d860fd83f308aa120446f8120868f149c3c78e391b5e041432e42a794de08440618bac853f2ddc5ed83e11df211d41b98241a3ee2a820f6c36b209106c6047897e830f1e6c27c86770c0a05c42b5824100a905c633b92ad20c5057e07c8acc82b329b463c8a6f2176094c06040f390ea12ba064d0710a0502ae4fd8a8e815328dc1ff407f915201fc05488d928b203240558be8819319e428c815881572fcc46c807f0cf202a445494590a32022c7ff88a511462fd45fb8fef015614dc1ff9428815728e45218e00815323645de80a906d601fc33c808b1ffe22947f788a3015502a65de836b00fe19e41bf88a911b22fdca2c8d1f015214045fa87dd01563fbc8c788a501a6559a055cbf520122fdc5f98ab31c021bb45f6872b0dd21bcc3788a430cb228e44a885070ede185c30c84e881531e841fd843080ff00545f5407d96f23be45e3401b9766038c5be40198bc2278a00ac8dd11b2) (ReplayFast.packedGroup 6 0x2c240d78f09027602a45fa413b826606bc5f9413391b602c2066c0b1119a24d2058c7cb010223740d7931e8103237459e8081004213cc05886811a3e3ebc3cf81508163020427981af0cce2bd431d80b127320e7c82e92ad112629aa040c1af010206b49cc80cd1ea604ec0ee8133013e0784299906683bb199c30140cd835a4e6433381af010203343d5887310e204ca066c1ad03ba08eca1582db273203340d780811a3e0a0c21f831b0eaa05463cc815083bb07743338d4283bb06b40d780812732199c03a8af510e621c409981d981f60d920d6c667035a52bc31c86dd035a52bc5d6807b0d1606bc44f944111ba2d0a0d6c667035e32c432e85e5273214ca066c667035e06b406680cf16ee57420d6c1ad114a076400e81dd19610a662a7904b166609f20d7c8a50102228c46888d925f619e42188299094e4e1c46e8d2d082e05440d744a791a22e4c46e8db0886310c422ec8a5008910c646e88d91146523446888dd0eba1ba4376917b11ba2fb446888d90cf2020414c92d11962419c0b48c9b20aa1e1c6a1818d094e1174ae9429991ba233c6d885e911a2199c3ca93311146020402b88d902d20a645a38431006e0b0440c40378b7e00da326c611165a19325d6c6671fb1020645280810f9506b60d481ad1e152d0e03f8ba48103011446e8bad16862fc446e88d911460204200cbf717ea01c45f6408191a219e43c38d9f270e10048b180811b5e36948778491195e0d941e98c8102092d0e46e807f178a2e94468867907ea2d0c9568f51264203fc6a14bdb8dda448a5a1c07916852f1646e8bf1175b234446e804511462eb49d440a998ba02a25d6c73711ba23645c98cb917d92e4e46c8ce091a3234449ad441002a24d2468c8d1167b2fac00a87cb913e51022bbcfff17c915ce2bb857315e51b9e4b789df05a2476c3e54615879e2cf48e740f790860dc430a40bd817a03da234c3f308d244bc85840099abe0dcc06080090dcd2dde33291268e7b21f439e8dd096c30b4c2174b538a46005a327c7630c9d2d3e1b885e0966308a49834af7952610ba22dc27308b64d1c7664ae5865a2a3a479c10b11e52b8e0cf8df0959311ec6c14ac381720ab254bc7eb08922452540c6b30c6129ee16682a68423084468a4045808a2fba413c5ef104e217a52bc37b0bc1291e53a8c99104a46dc2888d1714831db4397826291f71444419c5ad1b5a25aa410c67b07e63b3a3d0c3ab074e090ca68429d853a2cda388c71110f5185630a89ea8eef1fcc778476f87f22ab22cec473242915667d091f7021613a2267c36b235912960e7838d865a247a022c0450f410a7e419872b1b463b6c3628f6d0433073c5474111a43e23e42ea88c111860ca41534045871a0114088829e808b3fbc61a804510aa04445d68ac318621f7410c8d9914de29d469c896d1d7245944e68e99242a38d422782a7065212942d1885e894b150c44a90c2854f1f243e587310b3a172c5238578853f086456182a7284d08660228776837f120c650411182221e8209ac7f70a85044609a8111178a3fbc61a838d008a22245368c7914de34e4561842108ea0dcc7d081bf1abe480c084840503f6371c0628c10826b0e341bf8bdb114604d20a5c0d305f104d67f78c35008a222453a8eb914de34e442a8ac3186236643ee89cd1d321b3c86181a305fa168c4e341118222052c5ed41119fde30d41c68045053e30bc4448a771ad2215425288c3118a207c6cc81110dee307c10c8c01026a4cf412b8b9316ee012c0e14135890e4d1c9a2845b1c764dc4511411190aa0e347f78c35053e30bc25280451112230c6cc881f2202357c2108a6f1a722b0c0628aa118221904088933d056e026499b809b0ec212242c1813500f24aa43eb44a587de3fbc61a8045158611cc23c933d25fa349c0888889182229bc69c80c50b8646dc00b8131183d0a7e1c68fef186a01145618889146a341c4128a6f11ee30b44608d39039e12945e283ef02962f6c23b829f018a304408888b916aa300463a8c30853f01147f78c35111229d464c86f5053d12967f78c35071a011468388251182073c4448a75193228d46168ac31c3e3f2c5ed8d051726318c12d8a9b123d07060e081e88723100c67f438d91ae30da17fcee119b6447438192b4843319040228fef186a0fbc10c8c2f0296237c5ed8c331112341c53a847719320a7e683882508e611e446083cb0517247c1278a9a84330fbc33583470a4e31bc32e803d0ab24bf20dfcbdb18f23fbc61a829f06e646b20a5c8a3043104461f78f67172601147f78c350516439c8f383a516ee034c10e811127fe155404b8c2d029606fc60084eb0c6a1acc74587a0837f3fbc61a83ef0aad052e7f78c3507de011433b8889180229dc02593291ad2093c7214111843a2ddc0228fef186a2b0c2cc82ff0cee0444600804b1ca629d453b8d471ad23d6c0a38a8b02960bf40df81e90aca253217fc6d9043a2ddc1f78fef186a155c6b18c0085170fbc5c9844108c24c2c22a92ad0b322f6c1458b7705fe034c088863509ea30042cc861b008a3fbc61a8ac31ca6012c5378a771a7235a40a588df1866459c703819d0e35044630d80451fde30d43318677183e3004729804b14ee35a40a581470222381c0ce86c311f607a217fcb770b324ab430d83ef008a3fbc61a8ac30752)))) (q (q (q (ReplayFast.packedGroup 6 0x2fcc3cf8f79174a0f9c5b785072bce2fb4289868500a62fdc5f588870c1229bc53a8d0d1d72003c391875f0e5e2fc43d190190ad213342f686251ba2217ca6485ab12a9003e5fb879f174a0f9c5b7800f0a0e579c1a9400f8f562fcc3cf8ba507ce2dbc28395e7110e29bc6868d6f17da2fac30485130a6e2acc1b8836f07020e0c00786271ba2272c2d384e51ab62b848788bfa914f3424a2c435397da2fac3048ab8809f21f40274175931a0d4a03fc17500fd153e1b7854e881b1e14206470990fe46a233ac5110ce9048624081208cfb182c92343c98f1619f21e2c3c5079100163ee800483d70fcc0f5468d8d1a1c222cac68d114d0076346801c83171a340c545918d1a16520c1c68d0b2101160c180448b17162c02246d38da6011236bc6d7008905fe0bf80448b0b161402246ff8dfe011237ec6fd00891bee37d80448da31b4402246cd8d9a0112365c6cb00891c1638280448b03160402245898b120112144c0210a5a2922027c87f0511009e013804e8a9f000c512446b915211aa267c3db099d10363ff840c894700842a740a78946029a26bcf8109ad04861fc8120951b3d74255467d963619f2533c44919e917de33f85f68aa318442a8464988421922372c3f70dc9298ea3a84a6949f516c2534a4b8cd2292a526c6690f7d0c76262831c948b567c2184a2fa936129a50ed0af094d2716aa784a6894319dc25049978f3a55f24b9c3e91bb925560148c6a884f16a4213407387e601ca49ac001156903b63cb80ec91fb00b453348e1805629323b7d3470edd1b7e33f86de8bfb1e3c2fe48dd8f2e53aa46dc3ef20fd23661f895ba91a323f4ae148cf8f12484a3e9c78b0fa51c3633b870c84971e2412548cd8cee2c42463c67b27b90aee3c582ba914b1ea4ab844838906551a450ccb71afd1b8e3718fc4913b20247b748999ba635fa449d59908d92216774857690e74b8c24c4871a7fa35fa3e5d419073d1ed693284308a9b25542bb43099b7635fa162c4c50a9904b6096816884df0c2442c413b89da406204ac79f1ef22e941f38b6f0f622fb413780530f560f541e58473066e0b1404a813a8587014c34280ad05851eae1ea879f1ef22e943d587b5118611cc79947b7908e00c23dac79f103e00c480147ab910e29bc3d588a317a51eae05f889b17f50b0e139805305851b869668cd30f551ac6358804486b312345e942c38f2e34bc161835925a50b0e13986e1058646d479947b1992a00f413787aa8f5b366c27c867f15ea205a3d5c12907fa0f3a3d2c3e116f5004600890728b9b00442e647a180221e822c7c0110b1d1aae00886aa8f3f004451741db8022076a21ec01108790a9600882a48f330044574417b802205ea3cac01121c91e1e0088e4e8d5f00445224681802256c233cc011249919b600895828ccf00447fc40958022025232ec0111db918be00886ae8c070044a0e45e9802239da2f2c011289515ce00893e28adf0044806441d8022107220fc011083d14660088c4c8837004420d441980221062280c011179d12ae0088c50894f004462a44998022302a236c011185110c60088c1a882f00445db441180222e02205c0110f690fd60088c4687af00443d6439f802230fa190c0110f6d0b7611a93be85a3025c59b92190c750b1e26f8d7285131c9c3948a1c850700449828bf8842f004462a8c4f1882314c60e91351e7907760088a3911ee222452241d586e215ca0d7c0112b8906b62cb8a4e81c3189431380e114cd05a60088bf88267004447041078022392461440cda2aa1f5a040c2890641004646e801080ff1ca42b74015913a0112008d18b002a2fac46c867901023ffc8c58011019a041c03f85191a3e10449f38f0d0a022fb48128f73174901fe00880cd020e020403f846d0f2a4f9c5f681690a4e361440f88c6820f19e48c588a92346550474b8169194503368c588a90cf200440668e9723465162066c0110102033403f846d27ce0f5c09d40cd802219e4040851927ce06b2008cbf700220334022401197ee06bc33c80811ffe00440458ba51936367caa584111fa62fd2066c133035e19e4040918b11521a340838bed019a229a083cb8b0e6e02047ff86ed0c22041c3408b6f28a2265c7e38d9f082106be099918b01023ffc0b481af17ee2fb45f48b8b263e041c2058b6f009607543768611132e10441fa8d55198611cc5488d4901a604244b941d5a3162fc43f68be9156600540229039099a22845fa92fb16423bac63a41af97ee04cc33c83d511321ec40b4805901023ffc8c58bed15662fc43f6810708164e3c6618a91012e07540d684731a9204249eb929d03c206bc0228ed7236e280469c925d115e459c35d8cf4835f1b2c81c91530d6106b6461888508ce0546450813b9aaa0112099c133231622a409d8a8d28b104ee09d80811ffe0fd42088bf702a22fb47e98bf509560556450804482a304ec8c48133231622a466b9458827702043d2407fa31622a403f927a826719e48c58499270e2d0a066c8d90cda05a40aa80cd1936350c03c94e70266552c7f38787058e224c31741338cda326c6a1824522c60fd46cf8d2d272e298c64389c505ba086c390827500790336abd808191ba06bc0408bed114622945ed80448163085cac940a998da0b42040c08102662fc409980cd1146020405888cd2882) (ReplayFast.packedGroup 6 0x12bc1a487d12975078e0de836b0fb211cc0df81e30aee111c6fa936f1356231454292151186357c8808fcb130e146440f85750baa0fd4750894512e2311c0c784bf08da0e643768fec8b1f201435586170b1e12aa2ebc1270ad1163e7e98a108ad319cc528455d8b72181a134c053014225d4291867307ea09a44ff85691ed60d242ae85ed0bae2194358858f14a50aa618581db0f3e0f5415492852b2e07ec409867b18aa3a843558d4306b60c6c2ce84ae98ab01d4a6e48138f3e185c15483db11ae2ee43ec87b510261aac61ac88714de34e44298154909b014c3d185fb0d0a27fc7b58cce8bf3221c5378a751a723ae445791e30bf22182409c7b50c2e0aa41ed879f03b6235c5dc928503f60c2cacb8aa7050e1ee441194bb0bd601ec2cc88871d4e29bc53a86c11a723ae44e686cf0bf3387c17e8a0c8bd7208c0ed879f07aa0d6c18d8ecb095d0aa6185861703b61e7c1ea84ab082e0dac1ec841103f630d44098ea10d56119c154884d07ea315c62a807b29e217e42da87210bd605ec283925085530c2c75084670f3e185c20b83d9082207ec0ed83d50552315603c835b1816230a154c1db1d421aac409830b0f3e185c20b83d9082207ec25580a107aa01eca7885f90b6a16f462a8c570e4219bc0b1c78b095611b403886b1274215740b187570552316262bc6e91c69315633d8634986b1e7c30b841707b2104418581db00ee01d461a834911ae20643e884a698a31e2c29785048fa312ac3ec88a302aa1f442bb8475088e23148af8d550dd20fd4623846c986b1e7c46b807700ea0c2c255881907aa1e7c30b8077082e0f6420881fb1816076c61a815108d931364518576986b1c0461a8849188d30d668383f4981711cc23a84af25da15da30bc61706162f3230bcc351742307c5e892150d56302c30b4c478f1619bc96c937704da2c1a61ac79f11ae14045e88ba1186a221c53780bf177638d445186aa987f19ec61b4c358a0230d444341d983b2350a61bc45708b2350a61acbd1174229bc69c9165017e073c0ed8287186a45bc0ba847f136a25e261ac8bf17a22e8453780bf177629d475c885510c2228c5684c338cde36ba618c03d14262572617c1b102e930b622e8bba9853228c5dd4c1f91ae1e7a60dc7ed0ca530464118860803f2d2400f4c0b94de228c05f8bba8617237c3cf40e7a20e3fec304830b0ba60f6c08a892913a232cc0734c018d960dda5fccc450fba31225f7c37f07ca09ba5f2c7a30cee4a9a108cc4b04222f825edd58d2a2a1ce25e7cc5f0f1650943a94bc59f263b5a5dbd2fd29c60f325d6c24307e250e25c9c78326e238ec8668a22956b32540b88663223a458c82e8659252e14cc2ff872089231bec380803d0e0605c4331911d0c6a41746528ab5294209d42ca926d047a12425c0c847006249bc00b85ff227221ea5a3c785108e00c4ace926f1bb250942958de49687005c42390cc967b0fcca544af995f2282a59bc52d09952cce36686d100f500d61398034965b062c0674b1b825e0792588c8df02d105fe0bf86b0961f0f6420844c9899243b257ac16911be1eb446b84a692a71cac288895295d30e9c1d5824308392ad66eb8d1b1f75298e7e98500944b29242f1813111b5284644f857693b309cc62c49cf84be49fa2ecc4f709da4c2c9ab85548aa74e1c5828785130a17643c287531fc64e1c4e794250aa629224e7c0a1108a29643bd45d9a5da3f8c3c284811666128c058843f025e0604423953d00f656742ec8b2481530ca4054498589e61d4a3f0c78b13091f7e3f087df0a0521de43b84b8939738d4255498da0a2122c13d841f0795248e47c88c2914f0f8c2084885984e30943ee8c2a9063298c5c147ad8a321f7425547ab9856129c6d98c1c8a2f145c4e789d3055a09742cb41878e5620c467841718f5a061c0b8880f161d1c5e49188868e27045415645e786fe0f9c44280bf170516966be87168adf1e3caf5451d84f257aa1c1c88714de34342e391bb1dfe247a1a0c8610b4a219a056c66b007a4a3400b40959dce0d0412b400f974a1e7c7bc83e716de02b43cf8f790f562fcc5d283e716de003c04a83d50c820e0c5f487a900a6010434286050ad643742f3851d1e4a234caa984cd17f615bc38988a70bee4ab495e48a797d643cc73747138e2655d45f5475f83ee1b4439047138d0a17dc36592bc8adf1bb44438a6f0a2702fc22e8bd287071e7c7bc87ab17e62e941f38b6f001e02542b78855110e29d45368ccd1932348c1c1887d1b46580441984e58dee577479543839be63aa428681cd23f620ca04ac5072bce01049de400f974a0f9c5b787ab17e61e7c0078be9012a141c28895e717d902565d283e716de3de43cf8095015b1ec45f64095974a1e7c62b856f07ce1eac5f9800f17d202b418f8bf7110e29d45368c991a4602543898ea9039a291a056cbf716de0e045088bec812b21f44ec400f974a0f9c5b78f790f3e1eac1ea800f012a02b45f68381807a3252056c68500a602b400b8383099a13941c084f917d647c49d58dd089cb190443e88810c220d4c27c801528b10e0e2fd856b0f460e065f98bf11d1a2fda007c79f174a0f9c5b786851ef21eac5f98bf70a0e579c5f6800f07060e0480c88a68707190c6c04381801e13e45f884cd0f562fcc3918ba51cb60e0455c400f8f56)) (q (ReplayFast.packedGroup 6 0x5445d1888714da348c09f845c861711cc0df8a1317562314119c6ed08b905be30b83db02a22e8c60f8bb9110e29bc69c816f1146296a0b7c85308b90546185959702a21ed4116861707b6307c5dc844b0892076c55381e3050e1e7c11986bf1156221c2fc8a75105a20ac75c8a0d02de21a209dc1fb0d0a04ea119c30b2b2e05443da822d0c2e0f6c60f8bb9089611240ed84750b7e2a9c0f18887118a29bc5368e730dd234e43e591e31186387c2a1881f07b2311c44941518616185c0ed83db08ea16fc116844100d6078c3cf88c3163a207c81986e9046605445d542338cf625d45098c470cb2196c2ae852d024e3d8c1ab823325e64ab43eb91531f6516fe30b83db061640d45d8870d0b7e1aaa386c61707b60c2cacb8bb11f9606f22dfc88714ea32649f983b11185029e70e81e103be1c3403d80a7221908b630b83db0f3e237cacb88d7177208b460d87ca8b7307242ea8aa102ee1a6c3c989508abb00f44ae422d8aba076c30b83db045a1e743c59034845b08b42ae861707b6076c03581e3130a3c44078830b206a1f84991455d845a078c33d879f03f6221c53a8eb903b6185c1ed83d518e22e8c46b8bb91182230c2ae86e908e61c8446f85ed2b2e219c82c83490f9630fc257455da55a0d6c9568c7111862e8c2398457095d08b630b83db0aba2ee4185822d0c2e0f6c2ae8bb918e2227c5d1455d8f6a239435b861707b622a4185888714de34e40aa955c87b34b1479385d48787213400f42a98e821d24394830111c101ae3cf81e311be01aa0f1c617250a2c3c20b40f39ade34e4502874880d71e7c46b83c30b7203cc15481e30956105c3e587d90c2e076c3cf83d5094e205432e81fb0cde0f64509855d0fa21334402806b112216fc365910d06b6302c0df88c50aee1a6c9b74805942619bc0fd8e050e4218fc00b86e906ae09c44628e0308e638b407847d190fa1d046338c910d662a1c7028b15115e005c2bb844106ae06fc25743d98f6a182c0aa43c38b7203cc15481e3082e1f2c30b81db0f3e0f5425581fb0cde0f0c3dc88d7094e19743e8843114260f643ec82f100f20d6c18d84af181606fc2bb8b1526de26ac4628a851c3e357c0e4908918da0b4a3e8c4990956129c32e8ef30d661adc37d86590e4214bc2ae46079ade34342f5d1e1201516e63cf81e30c2e03cc23688d7102a11640aa88148b1f20b41a74459969a31321ecc03710390aa60ed81e301e61e7c1ea88d7055219721e1c8d71029006629b8d7f0c12183c306846d12ea0fd41478c7d1ade25b492b87431466088c00c91da83c703cc30b879f03b60f541ed81e3183e49ec154c97500a607ec3428ac51c3a48a40f082a900d6443444842a98f2e1c840538601221a2072116c89b2065078e60f861707b62a9c0ed80f32b2e1f2c3ec82871772078c116867b1ce61ed436085f8845b0f543cf81db01e6185c1ed81fb03c608b446088c318e21ba42398ba30e4216e440e92ed221908b60358891118611cc88641e390e6221cacb81db0c2e0f6c4168bb9154e03cc3e587d9050e29bc53a8d6f1a723ae445688af0346058c43487d90c2e0f6cacb8bb901e629bc69c88af115a20ac3cf881502de459c0dec8a3174505be2d185ed03461acc0fd8bb9154e15944e38a1508ea2c7406186c30dd205bc390416385fa28340ba8e2909ba25ec394822d0e9103ce0b1928501e63a8440494dd0c2e058c1ed80f3100a2ee43ec8c350f6905be5dc8aa7110e2314537866f1a722eac37b80c48277014c4ff8a510d0e52bc290813a81e7185c0b183db01e60c2c81940f38f3e237c0ed861702c60f6c0b786ab01e61ed494282a90f3e0f54acb88d70cf607ec5dc94bb000a2ec43c58d4306b60c6cab294f9095e09b42798d7d03be03c40b3416f81e61ed40b1928518aa3a82079c61702c60f6c55381db0fb20a1c07987ff1d422014acb818f0bf22ee2079c8c302c6185c1ed83d50f3e4a142398475174603ccacb847b07661f640b78887175623048f88a6f14ea218c6868d391d72235c4b4955d10c246e417e845081e7205c0fa845901e505be0b186ab250a1f643cf9597110e29d40fd866f1d7217ac42f88c10bda1ba446b94f10e41007e33980530ad2175c0b68017003e06d4ae041638f3e237c2558617082e0f6420882a903b61e7c1ea81fb02c6005c1ab816f095e11cc0de416f8c2e0aa40b1801703b612ac0b7857708ea06f20b7c58f0fb2129c22088af151229fc542806b0f3e105c30b83d9082207ec1548163002e0c7c255836b08b24bb475085b90b6a1aac90a8e35076611f437487210cf619bc0bd87b508da21744a88ffd00e21ccc358879902de037448941bd9186207c412954507e9058e30b841707b210443cf81fb0b1e129c255836b05521f640ed8287037a078c3038441115e2a147328163100e3a8497681ab0aee11d44d588c522023f2c6af86e90ba60794674810915260f0a0b1c58f0c0e0c6c035809d0c2e105c1ec84110f3e07ec255836b03b60f543558819242a38d42dc85b50b7a0ecc37491130e42126433d866f02f611b44a9816307e9181e3cf81db0c2e0aa420b83d9082212ac2c784a703c607ec1ea910d0c0e3a8403d86ab29e216e47e98e350aee1ba422e872100e219bc23646078f3e0f5430b841707b210440fd81db055212ac2c784a703c6) (ReplayFast.packedGroup 6 0x190c1264353802a07f444f835302d21b845f8853715662fac8018bf517ee543c0078ba517a61c9471e90c31112230479e82230b8e29b42d084d90be6282c4f646e197e22fac8018bf517ee543c5e985370ab64854880847308f2095c37083d52b4a0f34927813101590d4e1a981688d57136457f4353913e07f45fb8bf517e2208c39286ab06a62f4c443842b1d0a29ba370d0c31e7a34942708b128db71c9c4aa46aba006230a0adcd6f1a1a27ac0ad8cba802b226c00a46a99a4618248a38ffb2b0e32a4561469f8dfe005a339ccd510cd195e3058fd68c5f137c163854b296617c4363446588ca045e37b811701b10d161dd89eb1b6e40a41438320835b06b441e4015802a2fd216ac7931571005616a889f0c5e2fdc00a816884c71e2cac68739068a276200acbe9104607f45598beb17a6221c5378a751d72326487092151182156c7e9910108e6098c0458b8b174a562c12b95a516de005430586f10e7e0de635c95ae84c7073c2398641050e1ce45f9872b2bc64fcc48f82630c160de448e462f83fa2fdc0b4888714de35bc5f48bf122fe2faa2ebce35242a208c77881cf0bad13ae5df8bcd179645fc5e044bb982e30640388c0e86cf1e2c593433d81aa042c0a242ed86de2d3a13ac6a91241093677280f68437002c25d88ea83fb234c09686db0c2e490c33191630c6a07f46308937098a005c0788275234a0cf412681d90476086a126c12d0c2e07f409486db0cc618d463084c522c624dc00b924301e209d48d28fb90dc219cc65283212a2d07f630b92430db6198c31a812d22c607f494b824d275e16fc390889b0dd200f43808e0104f62f6c20f83cf0796195c1b3424d8c2e490c096866322c64a5c0fe86db0c6a18bc9b484eb002e1a7c37486731306041403a824d05d91a7ea8e8658849b149c668824d1c7519ce66d93350cb518be09686172486198c8b192970db618d42df8e610e41185e44d82d48bf33fd46aa8d071845175e0548caa8ad3089c79a41fd916e07f216ac401002907f644d81fc856333dc3a441fd83fa0ac407e82d4856307f415882d58db619dc31c42b181fe07f42b486e300f6199436d829d0472227c158916326d2005c13a82d504350ac646981fd0db60bfc82d41fd8db6226c2b4812d2bfe234c921866301fe458c31a81fd0b7e0ac439045bf8b6e539a2b4c01511a6100219bc0fd066d0ede05a807a857b08d415e433789ea2c2a135c26b076d0af61358b51079e0af40ef8337092514d60e7920c885b09e41db40e9817a03a21d9c09f16950ec6440842d0d3d0d9ea8a9480866b159450a408181020eea160c455087e007422e426181fe56ac3c58eb309f613cc03d809704da0b020f7c7890a4e29220f1c6b71dde19f20edc6b714d100663cf88df003104fe6388576803f07bc2eb4019827e307c13081e303b61e7c1ea801f0cba006421880a78cfe1b7c4ba879700a607ec0538ac4803304fc0f181db04c2307c00f865d12ea11b419a87950f96119c57a86ab0956185c20b836b003201c44a88a8508ba18ba00fc13f066a119c57a86ab0956078c0ed82610c2e1e7c1ea8be50f46007c236807102760fd4134cfcb06b5007e20b836b0ce607ec4ff801f036e0e6200fc269003d0cd619a813f183e09840f181db06ce19744ba846d0dda05521b3c261027e078c30b81db0f3e0f5409d83b109550cd609f84ab04c2078c0ed833512ea0d9a1d8c3f51f96313219ac13f08da0cd430b40198956182c00c43998ce6014c92a856886cf36041fa43498f461d4a130c13f00d6227c2bb84ab0c2e226c7e986aa82f73ddc0bd872d0bc105ee7bb87690ece098429a406b827e129c2558617082e0dac6bf806b03c6076c0bd881f08ce2094416882b07ea0afc3e587ed06921904451857708ea2c549b788c50b722a121a4c46d066b11640aa42fb8cde157215fc78b057e1f5c45187d30fc2408417342bf8ea6518c15f87e125590afe33d86390fc2275a0bdc2bf0d66078c3cf81fb027e129c24c84ab0c2e105c1b58d7f066a11348b287f51e862a1447382fb130e354c2f6830b073223044618c710dd20ecc2bb87210cf605ec33787b512a211b406e904711460ab439986aa866b1acc0f1879f03f604fc25384171afe185c0ed8e1f1182230c63886e90aee0d9c19a85ed06161c842a1867b0d821ed219ac3671afe04f4143834906690d9e35d845c8693113c1b388e6866b28343e2854310ce240c19a430b9c3e230444a88c2857f04fc25384990956185c20b836b1afe078c0ed8287057e17bc2f8830b0f961fb445688c3150a2a1c23d847d1dd6261c75c808f0b5a21844bf834f00c60bc422682fb15620e64266866d01a619ec874430b827e12ac30b83491c6a0c2c28c4349827e17e430b830b027e129c25581e30c2e076c1ea86ab15ea3a644618a85150e0ec451c8eb90d5e21843c585bf069208da2fcc13f0c2e31c41adc45d0aed0afe09f8617094e0d6c2554237846e09b415f42e5846e09b417244578cde00f422b45bf8dd21bb4236866f08af30cc583436791462bd21adc8f515ea0c2e6388c4c85bf0d6c22b82df279d02264bd8a19069e0224116c08d0df105be782876c82a320b41b3413f8c2e0f6c0a88ba30b7e08b422081db03c61e7c1ea81fb11be05bc3da867b061612bc1ab813f1862224a09fc61707b6))) (q (q (ReplayFast.packedGroup 6 0x29bc6b78d0d1aea388c4278ed511263b0a0a3c015005e0064027885517722ebc5d48ba1111629bc53a8a6d1ade343469c8ccd18f2051c41f91a7174e09541138791134e093c45190bb1745089e5d384df16d22a9c320875d170a0e8c06380130a0e17144f689ef0f063cdc127851b2652183411394b30a85051e00a8bb91612051c4298ba703c71bec637402f802a013c39e802f1576304c5b98c1d1bee29bc1c280bf182e228c5eb402f868e078c53c88a1111a29bc4518015005e2f7405f8c40805f35bc23780bf24c62e245b68bd50c4200ba237c015170630342378b9e83c700541a3835918822de458483e701c646cc0f1845d17b90d664a98b0906b22df45b887251bf10d6658483e71bee24545378a77089a113c6b78d0d1a7235a400d89b90c6250fc1ac850292a7005456d8c4f17060f9c071888f0a2e29bc5f38d0d0cfa117239ec015009e0d1c320875d10aa2ee45d78ba916d22e9c26f888714de29d46b78d0d199a09540a38a79107e2e141d180c70026141c2e289ed0f06433471d8f371446146c2588104828f00545d78bb9161204ac6fd404f962242ac00a9287028e00640278ac712a63102027d287028e00640d286e1111629bc5368d391aea31e46918fb520e2013c07188df177a0dac78d8bed0e7a4b7a027cb7516d63f8408b804f2b09254e5bc8c21178e1824089828c86b3222c5378d751a1a038c05187af0c521c244ae414791be05a45f58953174a003c4458a6f14f217d405f841f028e20fc3c78f41134e49bc29082791f56010c1ac83cc92a72e945f5800f111629bc69c8bf11a1a17d48388b6f17da2fd46a586090e4a25722fac01517f5051e00a88a12a06221c53b8d69287e29b46918a6f1aea343469d85f5172a2de46108c0301c6352c304921f1cae13440a345f5802a540c69d88a1110e29dc6b4943f14da348c53a8d4714de34e4686895319e641c402e85f50452140c90f885d260e16b24aed1d12b720dbc1b888fc85331e1414c45178e4a22345378d6f1aea573c28b8f8892a7465c114862091af20d4460464d8dda193245ec8bd1765005646b801483eb10140fa80f902d924de8e38b3e924313cc022491387ce2592481d347176d23be1298af2808f011c5e048eb980a2efc7e58bd491cf1aa43c6427f812a09fc77348d3a68e2ab200fc129191a007c8d88b52917b0f9c5be48b796e60f9c5d4471f801231c22ebc88914da31e4af2836b1c3e29bc6ba8d0d1ade1bc432b83530c161c7a110c2210bad22a63778a8e8f4b3f2c3d248a59f9642ec7d0837308ea2bda00dcc3b180e006c8ad48a1a27e09ba1e0cbcd189631141e08b9a8d6b174c2ea85e10a861ad4821413b881e04ea1fdc32d07f5227e44f8628810f021c33990ba87472da45c283a3174d227e55880dd1215226e4118ae11c3628cc90a8e3519562af4101832905ea10ac4f248938346276a38fcab90baa16b42e9879315621c7caa84803982e2a5490a47cb875e1bb490f8d5513f611cc5478ecd0115174661386ed18321f2c6aa8db301b20cc42e881cb035919165d4860917550b563058802822b222c536910118f2480c23a8b1d18e23e845508151022a191416a465186d6045c96f8e1f2b9e1c9c2e989d10bc243fc08a91f083d3045476b4147809625cc0a381e9021a1942448cc4b184e30242a88c4490e7284c3318ee106291fee61e8c4b0e4a1fea0f6cf3d1046515208dc2ad125e175408d81ec90cb34341a98ccb07111e9e16787a713d521364aa873d072d011e60a8b8f27de011c6a7483d87e20aba40ec93f23f9064e68690431a1a182c31284d91dca2bec0c94819907e4a4a409cc7904c520469018aa08327182c6868192900b207c59147e7911647b453a438d81de0ea21c4cd6f071a213c68687252b9e1ebc4f5837111fa18a41c493b28c4f1c943f38804832727a43138193131520161138742876b23bc1da438d9c460e323e9c02d005200ac8f58aa68dc3228455346b99aa22afa00ac8d30029185e26d84d10dc1145e711884f1fee1ebc28144b38452182c392888d250629bc1b783711ade3434427874506a623f2234c8a507010e36427850286a7182c35c946e806357dc0184263a35a24420fecc170e4a304a039cbeb17ea2fc45f68bbd2b2a2e9200ac169113600541a98617010607f444f866b00e64e9c7bc947d252a2fcc44488c104c629d2039c1fd0c2e145c00a866b06a6020c5fb80732b4a51f41c68bf280e711a4039881109ee4be21c6c889118229d45fa82638dd232644b08e7c83fb145c30b8353002a07f43e9889b04c6003c29b8bf317ee51f43208d07111223045fa81cf14ea1ba43958c99192a1da46d184b30719145e44d801506a6185c64180838cd61e2404144b3801e1904a3e8bf715662fac5fa8bf3174a2dbc305872b1112341ca5b92f114ea230497b81cf19f60dc464c84b30a2d122e966848b07011f4e3d188bc8fa346ec66a47cb9582309a3dac42b1c21162630084f70b11193e1b59585059e1cbc2f081150c9d1ec65c487b116d91e7e0e78ae48e731bec32c470d8e1a1ce4425803c8e731c347e88c9c8e1b149c866803d18dd1b8e5f18ad3179a54bc1b9920311de27aa370caf90a0519ce10682648c870d0433944e18baa16b42a1809109c2495a1a9c89b06a516862d485ab1c8d16262c485c0849b) (ReplayFast.packedGroup 6 0x6d43ba4193896600544448a6f1ade018453a8c991aea342c6298c4923a6230cab488c10e4651b454c81cf0b9e13841da8ff7151d03ce00a85c50036175c0798c41110e29bc05f8bdd032601ac1098bee8327005400d80f31882175c2e28c031a7630f44438a6d14de34e48b28ac723c6150c4a59231017e2f7453b8d6918f2064c1ac8bc71c3e5794a7981510bde4bdc861838982aa2c221acc21322622e542038b7883270054620801b1a7630f44438a6f1a72459456391e30a8602fc5ee8a6d1a463084304921f02a2056e560845c81e700542eb85c50036064c0358bef042603cc22d95f106b103ce4438a6f02b602fc930897d01e5056e00a888714de303489a8c53092e181cac3815b1dca1fbc3f886da8327006c2eb85c5071212cc00a8217032605521c4c3af08de12cc00a801b111229bcae78d751a1a35bc10b8c0d226a116c1c4446f802a006c4448a6f1ade35d43e98a6d1a4634342598c0d226a314c2378497185616ac314815b258a487c88080dd19d5175e00a85c5003618342eb8c41187a19145e3950b0a62222c00a8c41158e29bc5368d3918f245948f18e1f2bca150c1ec94f302a2308446086f103c5191600a8c3d18822b1c29b888b14de34e405f8fb522ca2f741098b950c5a30840f1870d280a214a316c88b14ea3ae45378d0d14da182496287d11f2e0b0a306c01911ba2fba2ebc5c5003618340f1862d0966064e00a888b14de343466583530cae182c5368c791aea35bc6298bd10bae4bdc26795e506d62c740c985ad15721c24558462d802a078c4458a6f1a721c34a02885310ca313a306c01b111614dc3ae860d096600545378d0d0d7229b46298c2b17a24b14328460d911629bc4b68d6f0966005400d8c53092e226c62788dd1cfd171600a801b24f62ee45538baf176a1fb42e28ba7110e137c7398a6f14da1afc3608d6f1a1a34e44d28d23246e37ec8ad900b115e1ca439383010552150c28189c7050e23544b7910115da02ec05c82d317563fec8f88863121d171600d8bb5175e183400c8015177239cc44386b714de29b40f18d6f1a7225b432285c48c1b005429b8baf1772006c5da87ed154e3a2c44486b70d7e1b045378d6f1a7238943068ba103c62eac310c88914da387c5378d39115e29d475c8117258a0b0c2d682fd13da40fa306c01517722ebc00d8bb50fda22245378d391ade38944b68a6d0b8b00546918aa71772226c5d9870d17564b1490f80c5037912ce4458a6f1a1a35d469c90710b8a35bc3e984b28b8b21fc2e245dba43e2a3a259c4b31115171643e87290e4e017442645ab802a2f9c1098bd08037006c58845678d7e28b2298c44f0d8203948944517889a08ac8a4437d9c5e3834362832d10850dc66b78d0d1a72573c4f590711f6a0dc447e837d0c510e8e09491b10701006e00d90aa828f113c8428e068037006c26040c98746032439188871a7629bc53a8d6f1a1a333403081471dca18243168bfe8193308c5658c050c12137c4438d3b058e561c53786bf01ba34e40ad890b01910e8e00a8497181a44d4624872302b629bc0d7401ba50e03b400d83a3034912ce53795cf028d0e8e4448a6f1ade573c03085db0e46051e4438a6f1a7241c46b78d3b0f9e140c3d78ab906e223f44368e5a80e7051c443404fa11e231200dcb1121564a1c076804f003601cc3e083a3111a29bc23780bf044e4a1c076801b00e61f0402783a3111a29bc23780bf1aea35bc259813d10aa07f40aa44b38f820e8c02c88a31cc62f5493194c30acd11be00a8d751a1a35bc6208c0d226a573c1c443a3907e1e448108d3d08ad0e2600a8b9f281a2b647ee8cbb202e411484685ab060a2552161c88b14da348c90f83bc8203133c5988b8680e70694076804f003622345378d0d0d7204f442a83a2809f4a1c076801b027a215403981011612013c563888b236629bc5ee84ad08b9013e00d928701da01cc080866f027a215402787912be21414951811103fb222c3708147895a29ba080c0150cde313cab081010f2257c42828bd1254614c4088c6fb0cb5040600a8c4115b62e7c28b84b308ba2f9a076c8df001d01ce0d28b09250e006c09e885500e62b1c61d8c210c123f84445891514de29b4226844f1a7225b42568d23258a150c28181110c6101ce0d28b09250e006c0768101028e237c039414784e6237c3db891521021234a614101961222345378d6f2a1a548417740ed8036013c020852501da00bc039404f911629bc6b788df17ea378c5c5402f87fa237c161401b96220054027802f0032051c00d8abb18262dcc60e8bc106d604048d38bfd111629bc6b78d391aea02fc838891717ae2fac09b8b8f295648047e09329208a23ba080c015183a2c2460981fd233e2e3c8d9810117ad089e4518bdc8037013c00d8147005e006442a822707122a7c4478a6f074712b40aa438981c600644458a6f1a1a48740aa4227802a469c5c180e3111e29bc686867d02a9006e00a8147005e006400d8ac7188230ec5bc8bc71612038c44591b3122a3c4c5378a6d089a113c69c8d7512da31e431889b91e36579426785610a0623e44bb88c113860a9a00dc147005e013c00c822716121b84445891514de113c6b78d0d1a72214c37d8c6f0712006a113c01515b62f44627956117060dac07191d10c161bec6378c0d111e)) (q (ReplayFast.packedGroup 6 0x153e3f1850e8a932fa400f8bec8a1f1d74286c44317d9138e1cd837114de02fc6ba8d6f0036186c3e9838511be13869978be289bb309c221cd230c221bb4560885d243e27ec0d6439b89ae17d2042c0850663099c5f842b19a46184419885351aa9099e46f8c3c820322ac8fe408586e2006c08082b10eba186c13380851715099e74086bd111229bc6b78f810d7634e48388545139215844bf89630a06150c5368c7914ea351c4f48d750452467c133930710fa242caf28da10baa02ec378920485630054080837118a62e7ca0689c511120ac443e887f2ac21c94394872714de2d7c4f48b41088600544448a6f134a2e7c1cd832a888700542d3859b09ba1a7460686ed234e30aa1cdc01508860d464518be6865700540cf8adb0ac2140c4bb89b30bba114c05d90bf086e230c19582d282030dc400d861b02020e6c3ae888914de35bc6ba87d30ff21fdc4448a6f1a7224242a289c90ac225fc4b18a6d18f229d46a38d751ade2e2c13384cf06a10e6e00a810117f50cd600a8adb07360cd2080c3710eba006c30d888909c229bc53a8a6d1ade35d46a38c790fa6135c08083510109079694081e486a31fe44448a6f1a7224243fb856112fe0d442a289c912c6150c3f18a6d18f229d46a38d751ade08a4133829b154a579412988ab0baa23a437888ec89c30ebc1b8875d0036186c4448a6f14ea35bc69c8d751a8e1f4c26b89090ff21fdc2b0854512c625fc4e4808504cf08a498383510536099c006854f0e523d6c27144d7802a237c62943e39146313a1cdc1a103460e6a19ac3350d910dc600a875d0036186c5dc8aa7175e0f8c5d084e1050e0dc427f8e8b0fda22245378d3909ae22ba27fce8b0fda22245378d39115e068c97b86bb09fe3a2c35d888914da387c63c8a751d7229bc4f48d6f0fda0c0417e8e4b1c7a218443e887f0e4e480c1ed85d313c21e4c674857b20520eec1df88bf1f1913fe4448a6d18f229bc6b78543138e257c1b98475217646b44f1826489c30f8c5d08baf0036186c1b8801517723a2c5c2888914de34e43f688af154e0ed426bca6d1c3e31e453a8eb9134a35bc0d187ed032621fc392872924060f6c4a0897112d2281c361806705a6114423a842f1f4111be22e8ba284c711d4901826280bb012c02e43e3802a2ebc5dc801b0c360dc43f68e8b111229bc53a8d6f1a723ae445783e308de12cc22e94c2896700545dc87ed115e00541098ba322022ee4224828703461fb45538adf10d223740b18ba688df00545538bb901862e8c1098ba487c70dc400a801b0c362ee45538baf170a0ed474587ed111229bc69c88af1ade064c09580150c362ee45538155076b3a2c3f6888914de34e445781a325ee030c35d89c7111229d46a38eb914de35bc180834d0e9221a4151853f214d0dc69458ba48663007c47c8ac0845718143c784fe8327068c3a1918d06021c6a02eca771ad2150c2a2894b125248c4075401f9a4618446aa8ac1243e143419881ac8037005400d801f0cba01740c9801f02d1064e00a801f00320e7c253801b09561fb4218841703262a1477589f706e20e3c1da887d0c121d04115846c876b10c41cf88dd093219b42f5438f88ba17921b8c015003e0e7c20b8431003612ac00c8193150a27dc77584a70fda182c35b837111ba1264336900b071e18aa1b8c01500320f542558417094e35fc42c85e5088a0f8c6c686ed082204a42364193802a129c3f688530769017600f8169003e0e7c218801b0956064c4c88a5300b908ae9af866c80bb005425387ed082e35fc1b8850106d6480c70f853107b611bc5428eeb13ee08ac2a184d70c1e0172115c44d04564262237d07123c6150a1edc5d502a2349482c4371802a129c20b87ed06e235fc1da8a8513ee261c22e85770d02330406980e308220f6c4fc85711c8e11b21edc6c10d7e261c4fb8eeb0fda330476289f90c3e227c3a343b5802a129c58a835a86e3182c35b88531e262a1477589f700ba189426c89f921321d0c226872912a9064e00a801f073e129c00d84ab0862105c6bf8d3923c61fb44568fb51ade38946ba8d0d06e21c2444f40f38c161e9a064c0e30959007e00a801b003e34cc00a801f183a304c5d4801b18321d7406483e507b61f0c98d40c9802a30745d48beb0fda2aec745888914de29d46b78d3913d202fc1c28d4720e222bc5eb844f026e2e3ca559201233e4c1c38d85430a0621f443f872712164bdc2ea89df011b2d7c2bd806b81761bcc352401f803e2fc400f85c500d6003c259406b802a2fec00fc01500361714079801f00d62b1c6208c03187a30e444391591b0234ec5378a7514ee343469c80bf1d72333464c8d6922ca478c461854500d215842b28543039e241450f89bd129a48c4044847f10c62254a79817b0a92143c02683db0679022646181cf011a45bc19688670ed21db42888f870d6e1be2035c015003e03cc2e2801b0192064c0358bef07ce0e8ca83401f802a006c07985c50a6e007c444819314de29d45368ac7188230f461c8d391d72326405f8fb522ca478c8ac8d070a8623040e789b706b211fc431889529e60f643b688671af6096c0444359811a45bc321401f802a006c07985c500322fbc1f395070d0a07ec00f8883158a014c51e8ca30212034c30486791ba2141c26685630bf6180400b86e500f6) (q (ReplayFast.packedGroup 6 0x54c2372c01529751b7e00a92be8db7005469946c9802a507a0d7c015035d197600a865c8d8700549fb46a5802a501234cc015282519e600a944688e300542384573802a15ca32bc01515b504ce00a81328ca300546274645802a2f42253c015094d18fe00a8bb88c3f00545c1460f802a3072303c01518a517de00a8c488bbb005460645d7802a30aa2e5c0151035166e00a8c408afb005440a44c1802a2e7a126c01517cd04d63fc8134844f09345d780490982005461c8c3d188222240028c3b044e29ba260c24d0981144e82a865a89d313a40bd88bf0775089e05f8226849b0054024801b049a144c93d80150afa186c4448a6f1ade01841c280bf29fe28d4997457d802a186c4448a6f1ade01841c280bf29fe228c6214513849a012400d88df0afa22245378d6f00c22224537859b0a262e922cdc88914de186c2618ba517a60e14958457d91be01245f945718ff222bc18087428987222453a8c9914de0d441b8c44b200d0d4669c89f50e46368c6778a830e7e0642195c66324ee166a126c01500922ee400d8bfb002a31244448a751932093433188df18a6342c6ca82efa9aa2302126c01518921c8c4448a7519322a645378adb1856237c6298d0b1b2a341c46081cf049906c64548d5480d722041bd921f1086165c2ea891913ce0ab42be84c2809301ac0aa801b0c360dc4024806b06a20bbc0d88ac710aa401400a8855280a222474090c314de168c69c91650ee2505a0d8c01510aa50141438e8b111229bc53a8a6d1ade34e405f8eb918f20ad48b2941703261dc41c2887f0b462fd482c8869065620b44158175240606c2177c35100d601241b88155002a22245378d3922ca35bc42a801b0c365014a0b8631056a113c3b88adf0b4e430c1779004873700547cb8adb22622f441b59203154a36842ea819f0a861c548b44351809201ac19ac88914de35bc4b6808582aa00546208855189e4fdc2478a331c6a485419485cb0f66073c597406b80920dc4042888914de0d4405f806b18062f74451839a814f0c2c433406b80d60a1c024835107c60dc44448a6f1a72459448480bf14da348c63c8a751d7235bc97b801b0c361fb419a8f81070a029c2a1897b02ea21840a895e50ae24ac45e945718656134c22d8c2889a72f641098bc286572f841098bca80d70d440248855010a0dc400d832100d6012442a808506420d441f18371111229bc69c9165121229b463c92f700362b1c601839b0a06134c6108a130cc635741958bc72a16387c90185ac89a7184437689fb0ae10f8e3f986bb1d010e6e00a8ac714ea3ae45378d3910aa30eca029005282e0e6c71a921521c2023636786f322de238a035c88914de34e48b28909017e29b46918c7914ea3ae46b792f70c361fb474583351f021aec1c285430a0625ec03580a7011a05d45c888611426198c6ae8151065657945c3408d93be22245378d6f1f0229d46a389e90452467c983904510fa21fc485808d0b59029e3769147014d01ae4448a6f1a7224246b78f810a06277c53a8d4713d22e641778229233e134c983887d10fe242c2bd8c8900d62d7a1a8c01517f6005402480851112303426b83e3188229b46918a6f25ee0dc400d853518560bac22d8bd10b1e0d422cdc03d0cb1163e63c847514ca231229ac01515b61bb46aa91471dae11cc0538109084200d4a0944d7802a3104537896d1ade313c5198e350d32226a1f1c0151882012442a888914de35bc1b88b9f288e3abc1f1432ba2c6339445d40a78c221bb45608d551dca14d44fd8ed702a21c4c547408580920dc400d861b0a6e021419a8bf10036186c1b880490a6e021419a832b0f2e19dc0538b7911ba2f1c26a8c21111639440514085810a17d226aca130a4e3572042c01500360124620888914da12d46278c7914de35bc97b832b0f2e0a1c1b8875d0c36029c5c188dd17a20dac70f95e50ba616b404285d706a1028e3768e90810b00544f48d751ade2b6c0488e0b01be0214051873b11d227aa25ac0151c6a01c437484d4865714dc024885506e2006c30d808b06560cd45ee888914de34e48b2890925ee14dc4518015158e29d475c8855187650148028e35242a0e6c1ac8cec866b22245378d3922ca242453a8eb91ade4bdc3f68e8b1f021aec2b085430a8a25fc4f789c90be63cd482c88690452163a195c015188201244448a6f1ade0dc45cf8eaf189e50344f489a51aea2154045801b0cee186c04289c51fba2d0443e887f0e521c9c2668b5f01a6067c31f86b3255a0bc4229832b135a166c40e4085802a2b6c29b87ef0fe21c5419a887f11020dac5b1874517a212d43868c930d39012626b8085009217722f5ca6f017e2f4a024c45d2986055402441a78d961c840d386b102aa177c53086348bbb17d426bc371010a135a2ebc4752176357c4f189fc89af237c26b85c5911629bc05f8db88ae3348c90f885d29e5153e0aa8c4a89c711749d34085810a2fc40428266873700546208a6f14da34e463c8909115a1a9c26795e50d7653cc37888d6810b021444540a78036103c36f8ac500a6029cae481250bee005a042c39b010a0dc45378a6d09c62fdc00d861b0a9e198c2b88ab3070a2fd22b8c7911b5e20fc7ea90211a7a4cec01e92810cb5153e69c90711212348c2a788ad15662fb435d850f0c222b046aa853519c5) (ReplayFast.packedGroup 6 0x7540b4838f10aa45d45378a6d1a4608542eb8ac1100a246210ac46912a907566c58c5f07fa340479941b79aaa175a07ac8ed175103c6058838f002a1d744af8855270e237c07881d5083203d40db818f270e1e1440b8985053103d69c3805901e9075607888df071e00549c38b0501621d744af8855132e063c36e895d036f05a4370940314de29b469c8ba50bea2fa42a486a712a60ac45f640f581ea07c40db40f5960a1e14423867b1c3a07dc40b807b2aae2c9438c94e881e3237c1c780b1002a1e1407881d501ea123410a841f0a3a0f347d784f30085085604f93870f0a08546c540f591be0e3c00a80b101e207544c6878511462c144af8847002e1decac6959d0bfe09e42958b251f5e1c3c03d8b47030203d43ec80d102120f1421f84410476129c23688af048f264c76b423ba2ea24545368ded0bad07561c78015270e02c43c2895f03aa362c422821590d62f3a0eac90b0b2903c63c293870cf60b2c4c28fe309464eb45c080f103e24d620e9cbbb10a22e820dbc09d270e1e1402c81b714b2412a0dbc67b0f0a2b3412381e1118d06d634c87b68163237c0b4838f002a257c46f80b1036a06dc5d28855111629bc53b8d69287e26cc2fa4025891a00920dbc703013a1e143e0866f03e2049c22b865f2702017c02c821502ca4a4c5a481b7065506d61c787851b7e211c00b85e31bd2430496c905106720e3c3c281b5101a13f47d741b5871e1e1443d82c51d4502c63c28dbf160a4e1c3318daf03aa0274381916305f6196c02b841b03be074c94086871216091c058823b255a0d9403d8595036a08a2123c7851fc6262c94d41d58f0a198c6d78dbf108e005ca8b8de920a2242c2ca81d5048e205c40780f506c9091e3c2833f067241447f1887b048e0c5c38c822883ab1e146df80170672211c1658711149904c60988f2d1635005600a8b108023129c90e89f3147e182c1fa8d7f0a322bd4008872b0556253c3e3844d089e0dbc0ea401592be237c00a848b0fcf2fcc5f6897d17d1122e46f895f071e2e942fa81710915005646f8ba5002a237c4af85f509172154234c88914de2acc4d94015802a198c8b188df0259005646f8ba511be2fcc245846911be17ac4af838f0bea005421088a30e172dbc5c5870b1ca60ebc53a8c9910dd005642a813d002a1f165f58ab300e5005600a88a30e172e2c5de87e717e900567dd870b0029122e23488df0bd6257c2fa885509161f144458a6f14ee35a4a1f89b381922faa3e2c38f025a1f1400a448b871e215409e848b136626f60fe8bea936725743e2c6d90dba265a234c8df174a0e3c46f895f08d217d43e286b70c16397c5b747c582e22faa234c8df17e60e3c46f84690bd622242108a7519322e2c14f92b088d305c43cd860508d20104291801713662fcc2fa888b0f8a2faa4d9c7ff26310c96087804b04b20c943b649adab7223c2064cd0d019248724d5c6b71fc2222c6aa903d14de299c69b498b8dba2b324c1c8891d02381c53a844b19323adc338497d9d7a02ca420cbdf17b253bc5ea40158cc618d427d905d223a2ad43808015194a060c3ff88410fae4bcca50424197463c345d08475235a090248ecb330d6121be5f48bf5030e145a3e2ca6d224629bc69c8fb518f229d464c8ab3177a2fd4984836b099e26e4353891d0f8a21bc281479f971e1e7c60b45eb8bd62c424b7c0bf13220db423a896598e2480c29d8aa092c329bc53a80bf19322f7c5c4829f17c1257e46f816908ba17aa364c5f70bba175c3648d790ca117ae46f888b174a17ac2fa495d859653a43ce8f1092ab2a9c2568ba891f3133caf288f915ba16b24a9c30d1c2e140a389c4950e2524a622e824c92172d5c5398fe891df0a7c5b348ed8c1e02fc5eb486f8f5e097c681479f911229d464c829e8f2705545d945c782aa194228bc6c51eda1e7c706438f844e2c42111c223044e05a2195c86f0e410c8e1958481092214a43834229887e431c88e4223844e105c1cf84a71afe006c30d822908da088c57a85190a2e0e1452988df0956119c0388e35236e218437b916f0b5a25e40ba8287071d088e4518227094e0e7c20b822911be12ac3f685170f7211b46bf857706da2c542238a8514fe45244d191b7044605543088d5512a21e343c98971137d08a61138417073e129c6bf801b0c3623b457a85190a2e0e1452988df095619742338e35242a218482c86e90b8e073c19188951dc216b424c897921c205d42a18229089e4522476c01b0cc6089c1cf88df0cba228c2558417094e15dc2f28b1508b629fc2c7850091c720ac61748d791f228ac2d644919f9a49dca714015802a124246ac0151b9122ee00a8bf8906300544184595802a16523d5c0150f55179e00a85e6910b005444248ab802a510a454c01529fd085e00a82168b9b00542e6443d802a10f2175c01505d5227e00a8f0291370054763448f802a123a449c0152795220e00a92c090fb0054576486d802a501a434c0151a15219600a950690c70054527484f802a51723a5c0150e95213600a8a4a903b00547b2481b802a43ca33ec0150cf9205600a9134892f005424b47f9802a328a3fbc0151b9d1fbe00a95608fa70054aae47d1802a29123e7c0152ad11ede00a8e188f6700545174747802a28723a2c01529c91cf600a954c8e770054a454709802a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c2bd402b80562ec40648033000a02264518bb2805708b4044802b18461bb4460802b01920224116803308420b7c415882d1846184400a83af110e29b469185db0bf100ae04480330842089c39b80c9020208b2014c029005636845554101911229bc69c890907c6459453a8c991a8e3ae44f48d75000a2094683945125ee23040e78abf0a86140c2b08545136e175449f89df12b6387c56a825d065a09644748769045e21fc3968393072e15ec08040f5904a23040e789b7036211fc19694c506b1022606480f5045a022416fcbc906d622241f192f7028e29bc5368d3918f2459470f95e51f790226019822d01ea10840648089111229bc69c890922ca35d41f1882525ee230437982df06d62b2466e8aea85bf222453a8c991a8e3ae45558b870a8626dc12c4089844e0a1c4448a6f1a7224248b28a7519323ae46ba8d0d07c6108439b8005104a341c97b88c10dd21bcc1768aab17962a3c1e8854315aa01b41ac81fb0cde28643ec85ed01121c8416f92ad026d0bb64448a6f1a72459453a8eb91aea0bb21e8caab16d62a3c12e832d07fa1cb43b443bb8cc607ec207910d03b10e3e8f1821106ef054405342ed86d633741c2429f955608440d840f5806610840648015075e44c407a8b7b08ba085460a8323114622245cb947d188629d446088bb1d724bdc37988611f360d2c54742158c16085207ac0332262089c1d784210e6e03244448a6f1a72459407a822d12120f8c4448a751932351c75c8a6f1aea20946838d7b11821bcc547825d065a1da443f872d19ba140c4da825907fa2d9a116c45d006508468b291e31f6a150a0d8c1cf136e2864116847e81eb22245378d3922ca29dc6b4913109021c1c19184b1026e478c7da943f0a8a0bb41c7845c806700cc0648bb1000a2ecc4448aa71746030c0aa4033819206c4019888914de35d405f8cdf17be2e245ec80f51776209441440f5875e0dda019c1b1044e032414f821111120eec1f18a6f14ea29b47868d391aea02fc64c8c791a460b3c0a3916519be2f645dd80330a8a18445ea864f17ca03d21ddc3af03620ddc064429f850e06c406483bb04223c34444829f06ee051c5378a7514da34e46ba8eb918f2459466f903d24060e144128e1f185e0d021ddc3af04220dde4448a6f14ea34e46ba80bf1d7232648b28cdf17b246dc4128d0711821bdc547916f065a1da43b6887f0a22051c32141b1819206c44448a6f14ea29b469c8d75017e3ae46a38c9918f2459466f8bdf17120ddc48483e30a860eec7868bbb04b6057459c81cb1af6387c2ea43bb87c6150c4db83af04b3209468388c10de611fc036825906b244dc29e876c86ef22240aa89608363032414381b106ee0844786888907c6051c5378a751a7235d405f8eb922ca337c5dd8385904a387c053437783620324108888907c629bc69c8909111229bc6ba8cdf1a7245942a1897b14ea326475c80bf050e089c39b88251a0e05d4460847310ce1ec43838895096209741fe429f9e1a0054444814714de29d45368d391aea02fc75c8c7922ca337c5dd8e1f28465794412891f0eee029a0d8c1b1042321445ef41b18192005400281550421032600a8c45176a03245f7888914ea32645cd83bb08420a7c99741798cf607ec074cc370241032600a8bb5188a032400c83e716fe03a44d48c09110e29bc53680bf1a462f8c8988c2701661172074c015176a2b4c00d8887187a186c5378385017e1382064c01515a62ed44458a6f017e2f8c064801501d22dfc4458a6d1a4629d464c8bb514de02fc1138c4502f2309c81e8377014606c441d8ac086ef00545f18c450d960ddc9dd8e2f265d05e600a80e916fe2ed44458a6f017e2f8c53b8d6914da31e453a8c9913d235d469c822715a631141918663179a21d41b58ac92bca302448b830308ba35ec16785750ba617544a2894d0a86070435d833d1d0213a40bc859f0d4103a600a8bb5111629bc05f8be315a603a4064c137019211721ccc40f03f60e62074c13d002a2ed44458a6f017e2f8c5368c7914ea32646668d75044e0a1c622867b10ea30241e88bcd131e2b24af280e9184e40f49dd883281d300545da8bcd2bca2b2433d861b081e07ec09e828708ba35ec0ec8c37011e15d4886895b125611cc07443d197c60ebc89883d1184e1bd428b932e87871bdc23c88c487331e8c1e1839887fb15842a2895b07f910662d190c287fb08bc7e085e086071134457830308750eee5f1894317350e3e35b901101e5097e25b857a814f150c50680a681d300545e6836b0032089c39b80e907762a346d0825f06df113411743518d6e288445640ed8a22283a00ac8df02d203b400a432ba27e229c20b42cb9a1a1ae4064429986a2075e22581d6801f00645f785c9001d086e451851881e3147c29193470e0d02c62f38dca8063310c5678c251796301c5cc86751119005646f816911be17ac210803101e202c400a875d12be21542fa821b027a21544de421b8436129c20b8411086211b4a07850084370b5411d888b0dc21bb45378a6d13d2348c42e8443243e35544fd8ed71232086c54787130ba9075647c8952806303c4058801512be237c0ea823b0062107c0b491751aaa29b42398d23178908ee16a846d0bae2eac5ba8c0f042b1adc72f41d58bd6237c00a80f101620e3c3c2895f027a) (ReplayFast.packedGroup 6 0x545da8ad3179a0dac0d881fd16fe085460c866301ee2f8c4458a6f14da34e463c8303265e075648481d483fb005406a8bcd0362003c024813d04b24e9c0fe801d8cde07ec9c38a1303b230dc02c81bf0aba01d416b809d087e00740c580cf1a610966337813d002a2f340d88bb5001e01242078c5104b207f60fe8c1884b319bc0fd81d901ee15742418be2836300545da864112de36e206ac00f00920ebc4ee8259059603545538b85111229bc53a8d391d7206c406183e304a32e8c451825085bf182c91089ad10a50946553801520663c643e9911b0d7a271a0d8c88914ee35a453a8ccd1a8e3ae45378d39154e2da402487370c82078c1768ba71752012c08e81c31cb21be448f8a19105a4c1c1288957223608c208ec9fb11822314415908f018a2a3a06ac00f00920b2c12c89dd075e19040d882df067a085455d8b8f1112056c5378a7707c62ff469c8d690096459448485450aca24c44a6923112e6052406a811d06b31bcc027433d93ba2a7c5b38b731112250c97b860b0d6e29bc1f18e071d0234344f4844f089a1f74034856513ce251490e8d7304bf47f41c3825e85bf06c40078049059609644ee93870cc6284c8b18889002e29bc53b831f1a7202fc6b4916512120b7c19e943f01e21bcc4448a771ad203c44628e35211e012c5c488a317310cf600a8ab717aa03c445186f32a3e230216fca9f16da03c445186f3116a23020d8c00f00920b2c12c89dd075e190400a81e3111229bc53a8a771a7235d44b680bf1d7235a48b282df05da50fc19e835901c634ec108894b070a2e240e588a3036248545cc438581c6104c20341cb9296222453b8d69246223044628145039605421acc015001e01244ee888914ee35a416582ed287e29bc69c825928ae228c60b92450fba3a6449c89cc867b45945ea8b8d17fa038c69d91e31146395c2818c072a3e1ebc3ee8e3506b252dc77886e685db1bec00a86cb10e6447216fc2cb08ba2db2165c9dd2c0d0966007804913ba00545da93a7173644c42408b7f08ba085460c93870cc6284c60491631112005c53a827b199a0f4cad688730cb2434c31d42278bae1d7429b93870c1e1eac87f9584833719a42c7892882b743040ad881f1a81061e1658c1882df348c00780150c221f2a0adc5270f1238e4356866081ef0dac05f8475204903c697b83e315d500ae8b2838e801f00ac07884c1002a17dc31f800f0c3e0f9c4448a6d14ea326432b88691182230c0e7815b01ee19120adcc7907ce0dac12d892d153623cc59c40f78056005431f800f0c3e0f9c4448869118203dc53a8c990bee228c16f816e81ef00ac07880150cf103c6015800f0c3e056c2eb80f1002a181c2fb863f07ce22245368d2318f229d464c8a6f0cae21a442788c1236e073c0b786450226133c7bb8f4b0ec603da0b7c42114ea32642fb83af02dd056e07880150056181c2fb863f001e187c1f3888914ee35a45368c7914ea326475c8a6f1aea195c43488c111861ba40e7815b0c8a0dac2678f7708ba35ec16785d50b5a0ab44a4833d2076066c918415b918611cc21083af07ee124419183cd1bce170c3078109049e2a3c489876d019201b429e85dc81e300ac31f800f0c3e0f9c00a86070bee22245378d75049a382c1438a771ad229d464c8ccd1d72089c39b88691182230c6388eb7039e1a6407885d7236e08bc2d685dd12f227b45f282590c1e0e0c2f940f19186073c37482870192177407885ad011e25244bc8963246209642638ede81e3195c6928ef10b9e061c2a094c90b521ff2064c66b01e21962007c0c90842005401586070c7e003c5f7888914da31e453a8c99098217dc32b886911821ba40ad85d7236e20a40b7c51705d9056e33791310c8a096c0b78b38819300540158679001f032400a802b10d2003c0ad85d685db228c328400f80560054434800f019204f430385f70c7e195c32083a3003219144448d0711820dac5378a7514da11cc0e7847b1a1a35d464c8c791eee0a04307845d059e4bdc1a9811b0d6a0374aa88301198d0b7e2e787f6850319bc61b83ba801f00ac00a8607003618fc113800f0bae03242fb825da8a21172064c02b049a097406485d7002a181c2fb82810d32341a140c287075e26a411785dc84bb00ac06485d70bee166c391863f06da00544348ab9045b221c53a8c991eae1f3a064c0150056181c2fb83a300673f2c322402b806600ac00c8bb117de0f9c5bd83a318460ebc064888714de29b405f8d23236e2f7c22e86ed0c2235544fd85da806700cc06480051766228c019822d174508be44384e51d6e291a116c03301922a9c11680c3110d08b601980c9000a1e4a080c66b01e21ce2019c02b020200cc5f780c9000a08b4a28800511463092116c02b00321204898849106461c1c45e85290b1a22dc265860b0d6e3afa080c03300560f9c1f28019020208b41178dca84b353240ba8866845f2fbc05f85e713522102116c7c30f61040600a81008067117401940ed8df63252019c02b0192006400a8825006604041168d810dee1bd44438bef075e29bc53a80bf0bce32644d488c317aa03b4547422d8f862f62080c7c3050100ce00c86fb192a02c2005c889159216b44f689790baa27842e98a7519323ddc47483e31d7229bc4f48005070a05d435e88671c0e17cc0ca817b0d46)) (q (ReplayFast.packedGroup 6 0x22c09e800f009200ac1d783f908ba4e9ca228b89155e22245378a7514da343469c8eb91a8e348c8b2805b17aa0224a2b93e9042234ec90f892f02a20b0c461916f00da0cb4150853f0a7a18a48f980b90231022600a93a70d9653a413c81550796167494a405b802a4e9c0458b89111229bc69c9165155e012429b938728ae014669d862c800f00ac00a80f700b62a9c5da8bab16d2222c5368d23236e001c6aa86ed01861bbc05180aa800f00545da8bab16d2222c53691b714ee35a46918c7914de25b469c8d0d154e003c024878b050e1d74acd8ba11c3e3c9c0898ef9011e174c2cb8ba312c6279c0288ba7208e001c64783bf049e0994183820d041238440444051802a2ed470f91b71e4e16b44a48901022614dc9c38051175205243f2923080b703dc00780490056005402d81590dc2222c5368d230502074e6138b7f01462f320acc3af2b1a207c4288ac109a5016e00780490f160a1c0ac959b00b6074c12f88a3111629b470f8c792bca29bc69c916514ea3ae46ba86e1002a263c14682590fe617c442f88e31dd909662a18258851b387c00a8c072a3e1f7474c8419014d097e007828700921e2c0ac959b00b6074c4458a6f1a7245945368c7914ea3ae43708015177e097c09b821123c63ed40aa825884bf186c4518ad117963a0448a882321c21dc20e9c88b14de34e48b28a6d1a4631e453a8eb91aea21443708f0d03a62db45ec945f235a480c77b91b7122e2ce404785d5049e25fc2a1830702ea0d0202dc00f0092566c0ac82870a6e4e1c370888b14de29b453b8d391ad2459414681370422478c7da894b00b648c4a708b6b04be2dd2146c85103a62f5ca2f93e90519056600780490f160a1c3ae801515a6309c5bf888b10a229bc5368be31a7235d44b68c791a46084c5e6836b0226579477b84cf122e0c0c59c824f060e230437a85d3011e175467489770a860994193820d1fe24cba07bc00f009200ac00a81fb027608dc07b8aa7176a2eac5d0888714de29b48db89e91a46387c793859713ce05641f180c300e235540f486ea82b3005407b8bb5001e00ac02481fb027608dc5d08bab110e29b470f91b71e4e15d44a285d319d231e453789a5050e229423740f7801e00ac02481fb027608dc07b81590dc20a0214fc2e529d24ab440487e08503222407883e314de29b45e18d391a4618448b289090a16487c2a1815082b303dc007804903f604ec11b828704822144370888b14de29d45368d391aea3ae463c845d02b1097e70f83d884b325ec0ba82512bca387c1bb425195a230445e5424182761b2c1b394e8846f1e2c00a821304e6563415d8c5f21023e7ca8484c519ca005c44d84710ee903de007875d002a2b4c613888b10a229bc5368be31a7231e41098bcd01ee075622186a703a903de00a85c480570054007802b07aa006406a8bef114244c4165887d1745035600789dd011b006c034ca13120500ae07b80690056023455380d5170a22245378a7501860f8c69c8eb904a103565b48aa7001e01244458a6f01860f8c69c8ba301aa0b7c09b40d5801e020c3c580150cc6284c61b88a328d23c643598146811b00ac07b80d501e202320a3c00f0cc6284c0df8e0504520cfc00b40f186d622240a38a6f14da34e46ba8c7922ca00a4078408d802a2aac44483e303a629bc53a88a31a723ae45688bcb115e208c71a808d242908563fa834d115e0c047ad41cba45e2cd2015c069111629b463c8641005603545b4845d048100ae007806905da078c06a80f70c82222c5378d3922ca02fc53b8d6914da31e453a8eb91aea1b8410a81cb2bca387c4c78237042200ac4a5845d16da0e145ea423796e62e3c5fe804b046e150c063c7f30be23a042d380c6846f222c53a8ccd02a2175472c88c08397222c5378d39178208440e542158dc20a1c4458a6f017e29b463c8a751d7235d469c8159026e08447da81cb2bca387c01541cb911629bc69c8fb5129648c450c80bf14ee35a45b580e3028a072c14f81cd1abe1be20accbbb17ae579470f898f005501a607b800f009205640348aa711120f8c53780c31a722e8c0d88ba90c161adc429922115c623c2034c15901ee035403441b1942600740df828080d30054007804903620854045888907c64bdc5378a6d1a7235d463c9165121200a403480f19c3e579407840699a7224246ba802922ca15944a2806913ce27a46868bc10c161adc9108df10c4a3a6412f4215842a08dc12c813685af1e2c4ba938108ad096635b860b11124bdc5378a6d1a1a34e463c8d890422096211bc36b046e1adc298888907c64bdc7038a6d088e113463c8aaf0a86096670f95e50ba908de55d8bd70186222210ac975081e19bc5e0860b0d6e37c47538e8101a62f2c3ec849d19ca0afa0d8c66f001e012400a8a1303b21574178831f036200740458bbb1e1a2abc444814714da03c463c920283630d54207878b04e255920acc66f027a035400780490c821ce4088852d0a5e3d8c2ae81fd111206c45c28ba102b211ba0d8c0d5002a003c0f180490cde1ce429681111ec614bc2ae81fd111229bc6ba802914da31e453a8ccd1d7234e40fd81b1063e042407b808b185a1174af28b3917aa2e24a2b821102a21754460830b1cb20a4443341fd881e1e2c1ab823683631bec33786cb1f6616fc39040f781aa) (ReplayFast.packedGroup 6 0x93c0b28d732b5a580a036c007002a00a422e8678806b00540038607005213044448a6d0056191470f863f18f257941b5864114ea33345378679001e012439b875d0c364e1c2ee8035003a4bdc30f85d50ba6012c3c089d11f7e17c445186511f6e146c2738546806b066c176402b801e005400380290982222453b8d690c7e022c33c80490596120430f815b0bba012c015860f080e244c0f381091e5a0f4c13d8a23007a14b40988cae80570ebc00a86070cc6284c451845d22c6194497b801710da230490a831f03862a3a014c00f0092001c00a86070c7e195c3ae82872b3619141b580290bae00ac307888b25be045c5378a6d1aea27a463c8d23258a387c2ea808f13c2258c043824d006a01b409d845d0bba355403fc1e926c61baa036c74b0f66081c132403586d64e4439982ad04ca5272015c0070bae003c00a86072b3619144438a6d1a4600ac0518d5500e2187c34c829f0ca100ae00a80070c0e175c00793870bba221c53691b70c7e31e4acd86452bca387c04789630baa27846918a6f12da1e2c143875d0482187c0da87b30f6e044c451824f04ca0c1c8238651041a4962014c0070c7e003c00a86070092566c322836b0cae020c2ee888914de29d45368d0d1aea333463c95e51c3e00a4307802b25ee0d4c84193630baa16b42a18901006a187c3a58301126500d630780830bba19043c582870cae04f433782d71866141402681fd2042141c2a380b70ca21344399811a8057001c0078049002a181cacd8645111229b470f863f18f257943208aa108ba1a62014c015000e003c0248083111229b4acd86450f16198c5098daf28d2163c126845d114606fc61b81b10ca2051c43688c1255a1ba43f0830f2a864b0a003c007003200ac00a8029154e2ed45d58035114201fc00d8ba9110e29bc6868d3923c601b44299221018606e203fc8a1002a2ed4553801907aa003c03f81791746221c061808880ff228433d861b002a2ed40fd8aa707aa2ebc3f6807f00b205ac443810914de29b47398d6f1a72348c4578ed703260554095407f975e22840fd826f002a2ed4553800f00320f5403f8ba31b1a4b9c3b7812104f24bb49d684f50afe557a03fc00f07aa006405886ed0c2214dc3f6861b220202e452991b7078635541ed878101b22a1453f8eeb1382037c03f86bd21b5037e033856880ff150c35d90d90762447c03f869c81b3005432488af0d76299a05cc00f07aa006405880151a7227d432486bd0d76234c2e1873f1aa902c636588d300b71bf42fd9112806b2eac007805b00362ea415d8c5f006a141c8ef405b801e566c30d800f04262e8c00a8bb5154e2ebc4438a6f14ea030c7398d6f1a723ae42594029800e00640158015001e18345f78213016207ec11b802900b602e449d8154817300544438a6f1a7202fca0b8bdd17c20e2c570405b801e0ebc3e184d280a311e40c840298f862f8a003c029000e003c024802b002a01445538bb517562da45c2888b14de29d46868d391d72351c0278ba7270e1e245d487e50c5a446c5b283fe809f222c53b8d6914ea351c5378d39042a012c0278a8b116206740d0897280a300a4003800f009200ac00a805b01724e1c11d82d5111629bc53a8a6d14ee34e46ba81871d7231e4691885d1ad205bc02840b980b600ac0038029002a022c4458a6f14da29dc69c8d69121250fc05592f707c64594074854302de2dd45c88bff00960d6405c40ab9a46309c5bf8ff50c221bb437780a310ba02aa02dc00f0056001c014845d00b501468db9165287e14dc3c4805106d6579470f85d50b5a08444a48b73171e053c7098ef7122e093c918830702920a44321404fa36e012c063804f0a8602e202dc015288a016c4458a771ad250fc5378d39002a022c9d3944517122db45ea9165236e012c02780c70172150c22780df116206744b940b994ea351c0a885d5118645bc1fd404f911629dc6b486f7009d00a60158015005202e45538bb517561bb444488c1018606f481940b9805200ac05c80d901d303c4555828081b302e400a8007005207ec01580d9111629bc69c916501d204842209221114612ea074c015111629bc69c89090116511455786ed13f6096206cc3f903f6003c0248015270e19ec02c816b111204245368d2301d2005476b9444817300a40fd8007001e012401580150eba2b4c61393a70dda02e45e6888914de29b469c8c7903a902e61fc8d8d0ede0484973810925da09e406c93ad183214ac6ac4029800e003c024802b002a00a45538bb5175622245378d39236e01b45d08e1f1e4e16b405c8ba9144e11ba05cc01500522ed40158bab000e222453691b7001e01245378d3900da2e847938e1f0baa25c44a08c79134a19ec365863929d203ec0ff8d4305e211745d08015176a3c345d184751fa62d847d0406d802a2ed48db8aa7001e0fe422e8ba3078603140448ba88053001c0158015011601b405c80f7111229bc69c8d7522ca00a408c8e1f131e056422e8259802a5114a2b93e90585056600a888914de35d408c898f14da387c63c95e5005234e48b28a75199a022c33d86cb0c7218d406984cd1b42117400a944517122f548db85d50a861fcc2f88b5d1dd9046600a808b185903de003800f0056117400a805b288901465e18b8700a22f0205cc007002a138a036c015000e))) (q (q (ReplayFast.packedGroup 6 0x19c24c802b08da144400a84ab027a20940078019075e105c6bf84a7050e01241f68431133a2684108903d1b022a1437b8a3923f2023a015c015001e006400383a30055019e0038015010a003c00c89a90bca44c40334085800e005432e406d8a564eb2015d1310bc900a61958858803b001c00a80870955003e0158007001e11b40428ac0801f001c014885900da10840158223001e005425584171afe129c0418499010a007421886b70112228c3d685191182214c47a88c30de21bcc5438eb922361b3c1a58895151e150c1b5853081131fcc2f888f4803b005400380830932129c3318a13003a228c61b81bf0f5a146404583af01121ba443986590cb60d94296905525860b6c21f408b942606fc3318c370842005400384ab094e14048b18017063e09ec1e9808b0d6623d44618e350bde0862045c663223a417411482e1295d02160038015191601b2014c06d0056088c0078007082e084c280802908da0214560846d0dda184414384210eba00542558417094e207c233882d1056022c15f87d9053e10c41a88d551e26071c2d88150811711b4376861106d6104408981071aaa1934504847d1332023c59c89630ce502162539387027610c4a0784108053001c20b800f00da084c280836b050e00ac1118737002a129c04288a30f5a146404486f10de600a421886b710a6076c4618a850e621ccc23d89870f32175406e955112ae0dbc8944029800e0054007822300da228c28c80890dd202141098663142600a44398c370cb606fc1b290552ba61f82044c015000e272a042c78b103e4b643bc8d3d2a8a14bc99d803d037e07cc09781e480db00ac111800f002a001c20b85e50aee01b423686ed15822c7440f958d0a0101b625380bf13221e2c4ee850118e22d9485d402b801e088c003801502aa119c22e8015000e17942bb8c712b361402007c015000e12ac20b802b0862003c236806d0aee0214043c071043502160038417002a12ac0158431001e01b41ad40818d9a201c2c4406d88da0fd46bf84a706da111c1e19101236e031454289870cce0e54396872f01ba1e62007c007005610c400a84ab07ea105c007806d10b21174042850122620202042c4a70c1620946bf836b1c3e34ac461872d0e5e11f46c086f10baa1e6410880dd1e3901b60078007005610c420b806d0103104403fc0e3002101b60078007005610c400a84ab07ea197420b83a30732140424c845d094e35fc35b8d810de21bcc4128e1f0ba617541088a8513ee28e4821817a801f001c0158431002a12ac1fa8825082e129c2f2857718e214041d1841101c6003c34086b7006b05543d6402b800e00ac236803500cf005400384ab07ea09742364049800e11b401a8015095609741fa4035802a12ac1fa88250cba105c25385e50aee0a1c5f280bf18e2126451b85111a2e0f0c88091b7148100ae003801507ea12ac20b84a7004e00d442c845d11461464024836b04b600ac0ee8c688093005400384ab094e19741fa80270cc630dc01a88590092228c3d68519051e11742088421104a14048b1848100ce1264205804b00da1acc74c8e3511862a143798a8f12ce44da036c4810cc630dc00a8635045213ec5398755061e424a033c66316ee418c9b490c7255a522400b4049802a001c25583f5006a21640138641104a129c898850104b6387c461847d11461eb428c81dd051e3db4521891e806b009c00380150cba12ac1fa8825082e35fc2538be506461264280836b08ba228c3d685190e560a3c0158e991182230c88f8a850de611ec30c8a3902f6174a015c72b1eda1a3c4a88a428053198c61b8ecb0775009e3318007002a197425583f5104a17942bb8be518e2140446088c307460fdc37484730cb22bc429484f3062a18ea008c45d11460042007c36d0d11001e0078015000e18fc303802707aa00643068bef01aa1774acd85d7110e166c5378a6d236e35bc4b68d230a6a0212013c007002a181c31f800f009200a4260808b111229bc53689e918f2348c01585d7236e00d432295e51c3e17544f0806d0c1e125c01380671aaa01c403f40278bae56144448a6d236e31e4af28e1f0ba62744691875d0bba43fc70a802680cf22245378d0d06d6021c4b48a75199a020403385a12376136c2298eed0a960a5c5524081911229bc6868087140e29d46a38d750cae150c363834d044a346438a82a30a7e3bb2013c88914de34342eb836b010e29b48db8c792bca387c2e989d10baa25a42d68a751a8e195c3ae8537044e009c03385a10706114c8618eed154a22fc0404087a37203946634027804e0d342a1406d802a001c303802909822224536802b0bae46dc31f8c79006a1914af28e1f0baa278449385d31a4629bc4f48d750116003c02486570c364e1c2ee806d0dda028c6aa807103d2451c37585e100ca57d201ac015000e00a433c8607111229b401585d7236e18fc0b7845c805700540038607005213044448a6d18f229bc6ba8d0d0c7e195c015864506d6579470f80350c1e01b497b860b010e187c3a594b7044a087c1a984b70d69021e00a80070c0e00a4260888914da00ac3228e1f0c7e31e4af2806d25ee175401a860f0c1629d46a38eb914de35d4686808b0cf2003c024865703f619bc1b485dd00b24d8c1a98543069a08941cd8da105460a6c2f680d30a7e) (ReplayFast.packedGroup 6 0x351c00a9451108205c45f14015800e2f645ef8c010d962f5473d851109ca2db400a8be3104a341c7568ae50ed900560038bdf10aa1f6c1928b8880172abc4448a6f1a1a34e40058bd7002a1adc91088530c160c1404585a91ae502fea0891e6802b2f7c46f8be3000a576a005c007111229d464c8aaf17be00243318c9b1a860bc403c8555177602fc6bd801501aa2f8ca118825000a1bcc0058be1050e102caa540d5800e01e42aa8461048a1f6c40b835f23ae488c96480c9812e512200ac015000d02fe00386631936350c03c855502aa026c8eb40af800e10143348ece80d7209483c4011800e13e48a28b77002200a678b8b16802b05c427c8be51fce4a62004c0150bea00545f8801517e600540048723111229bc53a8d6f1a723264030857100522f4c5f683c3133e45b45f54029800e00544448a6d0e4629d464c8da3153229bc6b78d390ae2018453b8d6919de2694004806b098600a43f18bed078617544cf89710896381c35981a1032e067473d8b6f028a043405788810c8e531c21a82091b2102be69189a50e4627ac654820f108610cc3b388bf0c9501ae00a8bd280cf0dcc4448a6f14da29f44f5402b99521c8c64c851506f6487c0578eb706fa1aac0354015801200542cd85f7111229b43918a751932368c1268eb70bae0f0c2e9865711be21a49c1822d157232a452b4027889222ca00ac015004e30e45ee8bc708ea341c1334027802a002401380670191009e0138015001200ac5658bdf1792308c60a811706e611d444592df022a29b43928812804f005400480bf004e03265ef8bc9169a308a013c0bf111229bc6b780610986009a05fc007002a00243658e7b00562f7c5e48c2316f602e64458c7b1df100ae4448a6f1ade33bc030802b004d02360588bc2803b001c33b829c802b002400a801d1872308437688c111be456200ec0151872099c002815518750056004802700ce00540038c2315960fbc4448a6f14da030c2118442802b001c1f7888914de108c64b4009802a02345f9801d002a02345e98641111229bc5368d6f18f2018400480b11779005600e80150c8217dc126859b0c1e19143918373111229bc53689eb0c1602c2046c01d0c82023461c8bdd158e2f1c4458a6f14da31e400480b188ea0dcc63c8964811b007400a8641011a2b2c5ef8c15111629bc5368d0d1a7201244fa8085018612b2024cbdf179211d41b98c79284246b46af8048811b007400a86410e4628d44448a6f14ea29b46b78c9918f2018454c8da3004e130c04688df0dc611d439d408d97822a541b988108117003c91088ff24390126901891e803b00742fa80070b3617dc46f88692276474a00ec01d17e200745f9888914de35bc677806100922f4c00ec0070c82007461c8bdd158e222453a8c991d6e237c61e91590186341c460847308f20a2c9cf408792e6188c009401d802a019c5ef8c1515960ebc4448a6f14ea29dc69c8eb91ad227d400e8b9711be311474580c32202478c36080ed00fe150c5bd8c0507b6012c0e1811c810b182c35b921d1952035c070401d810a1fb400e4085801e0a1c4448a6f1a7235bc7408853115e1afc3608101206e0aa203fc0070cd6458c980873880cf22245378cef1ade01840138049898600ae1c48029911229bc6b787231a7215c45368e81115e495c225877109b2140c7128af8802b00542cd86631112069453a8c990bee21a41778d92804f237c45440198cc61b2c31c80190c69006e003823f046a4ab41db400980a2130c6bd8bc728aa0dcc23a90bb00120b3c2ac4015802a006c4448a6f1ade0184061802709860cc2013cbf3003b237c622401b8cc61b2c31c8635002a00644448a6f1ade198c3658635099a05545848f0910f21d0444b40198df6458c39c93fb0d620554530858109910056aef88a880231b4c7e2400f86fe001e00380150265001e00d8007004e11b400a8011001e0064acd85e5003a117200dc007004e11b400a8011001e00642558417094e0e7c00d84110656216410988dd0aee126405f8b15236e280454291010052055437686111dae451c84489348053009c00a800709560044007801900360cac42c82130aee129c20b910108da0e7c3f691b7078616b44bc84470a32119c16481751e85006e00d8015001e006400883d5000e04f40fd80290bca04843b792e71b1a4bb413c93ad09de15fca8c4029800e0054255802708da00440078019075e0a1c10983ed0aee266c8db9101078616b2013c011001e00640038027059627740144027801e006400883d50119004600383f5002a12ac20b84a700561044013846d009210c43048011093251441ad903d104a0db405f9041140228dc396872f0c6e440449a4011800e00ac2088417004e012421880e3002a12ac04287370a6e019c008857680cf0fd42368609207a20946bf84a706da02fc9e08a010d7e487c46180c50f1a2a143c089f70cce4aac6a54027800e003c015832b10b2104400c8417004e0c8c03f8430804f001c1fa801509562094007802b0656216403384990822105c2538577004e02fc223843114a6038c461910108f25134255882511821904253891f006a209a033c00f0032230437480c88057005400383f5001e006425584a703f6019c24c802b08da021c2f281210882228c3d685191e1e22ba043c00707ea)) (q (ReplayFast.packedGroup 6 0x68c4458a6f1a1a03244b68bd308922fb45f583c30c120ef44fd883714f5057601781590c0a1e3c41f8fd524de055440d88ad0fb21a0c1158ed8829f001c00088df0c0a1e3c34283f30676147404e81f12ab6049478f81670e4203bc3598521119e3f544ea402f82b219dc017814f00aa17f42ca86770c0a1e3c36581a7003a1bfc6f44159800e09cc1f8856e829f001c302878f0cee399c4d3833b04f2007404b9501255a20048888682805f001c9c3878f005e03f41f9851d1521051e06588da8287050c0034145800e36fc512413b9a1a03242568c188263001c5eb8bd90d6e48848488e44825f001c1f8826a825739ec0034121a792222208ec00701fa19fc893411b95a601cc60c4119955e2f8c5eb91e30115045e00380fd078e50d2087d389000d04362568bea804f34e468686b70c16125453887eb004d041e40d8e8081e7001c5ee842317c103660038405109900ce0078bdd001315c44e34001801200042fa4009800204cc0008bf3000e000401993e700122f4c5de837302ba2e2c6bb9308806700045f98033000203cc06c8bd315662fd440d898281b3001c0048b1f10aa05c406c40f390aa00cc00080090e6e1ee40838bd315662fac40d860b1c0e3a044448449089629bc47b8ae70a7235ec0288eb702ee10a407985d2820f001c0048d770ffe21546cd80d9800e00cc00088891af629d464c8ccd1a8e00245e987e717162fa40288eb7093e023c5b7897f00960c948ae85070eca198c7af88c080670004099800117e6041c019888914de34340648155111229d464c8a6f12da34e46868033000203645fa9123207a20bc3958e0d0d8a1bdc5f59383065a165c4dc87e513ce19c42bc87c6820f19040aa80d98002222453a8c9922462fd43958e0d0d8a368c2524033800e00043658e7b0012300406c885500662c7c6bb93e717e6156c362941b1d262f2c05c8b7c806700045f9888b14ea33345e98eb717da2e2c5b78be9207a0f0c288810e8003001c00480010bee041c46f88690c0e00cc68388c108e61a6437683ef0bae03949cf8d2720ea093c74f821d048603a44184033800217dc46f8607049a00cc004810711be03b42ca4107800209342fb800911be21a430381071112341c53a8a6d0d3211dc64c80e30bae125c42e88cb270627842e3888914de25b439587b525e1041e00380010bee237c303800918021b2c73d80d9111e29d46838c990d3203b436440d78816035a05fc0bf000d03b600383ef1ece04042aa4081800e4c2c6ab406f800e0fbc07690750df601fc121938524ee2eb49f68e9f0206288c366806f0d61002e00381fb080a3752000c00b0002237c0408107111603d423a85f8820f020446f800100160024083888b14de343406480c3188a309c4d58c18820f001c1f78f670aaa01e4080947d0942222446088910dda2afc061410189f601e440384a101bd020646f800b01020554a3e8101088224546388ad08203002400588df0102001c6ab8f9b078211d45e480051795020600388df001202040fc8463286203c60aa800700ea0fbc7cd84731cd64c549cf4081800e0024005800111be03c42aa8599010222245378a7514da343469c8eb9193203240aa80fba8fa52149e88e011f36459c8b6873f258a03de4428ef081031b3407880810c0251f407b87d90b6a350400386b12226040c8e691e681ef001c30084f701021b3407892f90b8216141a48007016e51f41f78e011f3611e44458a6f14ea343469c8c99019203dc8f38441115e221437a80fb188a2e6c625915706f903ee4e680c5182d03dea5791ce81e3001c30d8c01104200442aa88890b3213ec5378a771a7235a4a1f80df0fb222b445784490ee1037e0038cc90eb2090c20540c98d722aea024c00709f613cc3a780c88023001c36581f908c603fc0dd863d09722482000c641001622245378a6d1a7231e4008804900a2237c07894230de203d41b9847518e246b47d080df1f3642542d685d30002042c3dc860b144e1e9c0d640f59556030c5e640f18012002c008804911be165400383ef01ca41d44448a771ad229bc69c87370f7203a4a1f80c3181230649b1916d2442214c2248ae681d3001c07283ef0cd622e48b18055167e4c042768f3b0cb103960038dc3074624f2024c011111229b4320800b001202c446f80e300922f3400281551795038e00386fb07de03b403f907501c601dc23186d123ce50c4081911508161ac40aa889b0b162982071c00701da0fbc83a86fb0aaa1b340aa8f9b08e60f34082925f01c3161435840df94da31e453784750e3d02be1d280068023001c444800b001200443318c9b1a860bc403c855511be00a40578c451596030a057c007111229b402880af14ee35a453a8eb91d6e35ec2d6897901be102caa583c1287e030a014c00709f245140148b7681bf0a1c06a834f28fa163c128940081bb03542ca4011801202bc00880d98cc61bec00c86cb20ba18e432c83b30a65035e00383ef1ece50b42aa8b3f239e1b4c82e85850caa3e6206acb55000d005600782311989002e00780091112002c5378bd91a1a34e400a8bd71fc2035438b81b9244103565ec888914da00549f48d2317ae487c5378d391a1a1f947f08a7519323ae45578bdf11be2f8c683806b077a150c70f80f4802b2f645ef8a6d207a348c53a8c99199a) (q (ReplayFast.packedGroup 6 0xaa2046cc79011a0f0c09c91b7018a304c5e0811586e6045209cc05b1799041e00384050cde07ec9e3800a81f31ba494d4093800e095c77382791afa03bca39405b86e6098a017cfa11799006601781330002024c9c3805b00321f64017888b14de020c6868d390192041c4564093800e016c00c87d9005e024c01d80f9111629bc53b8d391ad222b4a1f81078d6e04ea07cc007012600ec02d80190fb200bc00088891d0229bc53686b31ade348c17f82b50306074a049c001005e00642be805b0fb222247408a6f0d6e35bc15a813b0126041a02dc00700321f64017800100b605542be86e5072204e401d888b122a29bc2208d39115a068c0ae81ef01f1057643b80068273001c2be83910f121b943ec83ef160614742aa873d2a72222c5378d39115e11048f38173295e0154ae388da81f3222c53b8d69287e29bc69c88ad14da00bc29b817717c62f5c5dd8bd927d21afc310405b803200bc000938702aa15f200cc02f0002016c07c8019111629bc53b8d0d1a7235a4a1f81390276182c35b86310c4a1334adb413b82ba2f5a09cc007003203e402d802f000204ec0b28789072256dc3aa84f709da091411e807b222a011406881ef18ee04e20b2c02f111629dc6b4943f14da29bc69c81a102ee05920d0c1e3000104ee003800107de04ec0038001005e03e400c805b111629bc69c8a6d03c60fbc53b8d69287e14dc5848631282e068c0bd80f3089206440cdc4490346222c537896d033606764118e35242a1094153419b982e30943168b98832330f460c93f118961fec9418ca906f623f20bdc7970285006607c859501f200049c38b0900b600bc00c817b0cee1b2c31a84cd0c061fec0f68b7d184a02e45e5417b800e199478a8e950539006600380f900024e1c584805b07de00642168e810d66007207cc05b005e00043ae87b901f205540bd888b14ee35a4a1f8191033617440c1ca6d1a46030c0c1419b800e00bc000852703361e243aa823d03dd066e5368c7914de34e400095bf1b7a03d20c8c007005e222c000875d072206442e880c302c906463cb953282f7055407c805b005e00040bd8055111229b463c8d2302fe06420cbca6d1a4631e40c8c1d30306061e07a80c303663e820c1cb6d1776028c5ec417f800e19dc2938ee119b64da4466803d0e06326c250936d0306212c16c417b8002001c33b87970806026c7b386d909ea180405a801b0b8209b43ea8d3c82f319dc26a4177811a0f0c0ba91b7018a2f0405c8b7282eb2dfc05c8bcc82cb00bc4458a6f1a72343429b8be317ae49845dd8bd927d23f843f2862081f3001c000805b07de041c4458a771ad250fc0aa80f902771e242ec95b681f300bc44587b900021d7438680f90ba1041e003800111ba01541f793870e1a19dc216801d286a025c31985210e32158a02dc007005e000401d8405197e234c049810702762c2402d88891d0229bc35b80f3157605760618c188277001c3c495b72a361d5202dc0070076000420288d316123a04359805a820f0284000813d005e408c672888b25d229bc68680c902aa04ec07cc09d1d021adc0618bd6813b030c9304093800e10144698525197e047c9c38509268211042308093153a0482017c8df0c0a0004017815d02f202743ec80f900aa1074445891514de110469c88ad02ea2fd4083817f02ed041e003878f102e092c9ab40f9813a1f640ae88df020e001c30288df005e0574000809d0f821a140bd87d902ca205c46781f701f21b4448a8441037612e4022417b8fb2041c40082b30ebd0276000817911be05ec2ca809c82ff34e440d9486813b001c46f800102ba02740178179083a01540bd86050f1e078c0b28f3f02fa092ca168f2300f62ccc02286e906321ac204ec00111be05e40bd815d0f1e1f0404e817f02fb52e4003409d800e1a1400087c111be05e40bd815d0c0a1e3c0bf8f3f1d463f8c467807b099a08f40c382d5013a1acc4458a6f1a1a4daa04ec00703ee03bc390809d06c621ec423927d02fa059c1ce81ba813b028404e868c830f1d7c37f86fd108e56d400b417f9612041c0b2cb09111629bc5fa8d3902ca22b20bdc6050f1e20fc3418fd504560ce476c417982ba237c0bd87d902fe222c5378bf51a7205e44564053800e181434282850812014caac856b0b7a172a0bfc00702f6057446f802f27ce2154000875d0f72469c4008a311116156c5368bbd18f23dc419789111e4e1194607417b800e057446f80012b5605d4584888b14de2fd469c948702f3206c0bbc8df000205740f18164829f001c302878f0d0a10240298041271a17f4290814f01de2d6a0bac8df000221543ae87b9234e222c536850d02a905be00392ad066e01ea0aec00111be00bc0ae816f0b2a001c302878f0cee1b2c64d801d1cf618d42508239083a069c27a85e923561bfc18995f282df001c302878f02de1a0c0b08313062217a20b7c0070cee326c400415d800e0004302878f0cee399c46f802f0ab6207c0ae92ad047e0d7443d830f2596348404b415d8f1e34f400e414f908e4c5c00b402f800e237c30280010f1e0d1c0ac802f029e01544458a6f1a1a34e40ae840d29723cfc125833b0f7a01ec2c9816b05aa206c45687d91dc63a8a0b5cb330dfe05fa0aec8df000200bc4458a6f1a720d1c0ae8b09290e206c5fa8165922a) (ReplayFast.packedGroup 6 0x222453b8d6914de34e43ee87f52202301c5678b99182e45b42b2894d2462065c37d80e50372202c5be4197910a4f341e183bc810f02745698c09189630645cd87eb22da140c2a1894b13de48c40c880872999064600383ef0596234c44285c307861e3449140bf94de34e468681872442110405f40279812312c0138c188307003c5ea8b89042a48f2008c1830066031c46f8011032216540038033111a1f6474086b31d4203fc88e81968323001c1f78f671d4216520c1c0110b2a001c0c88033018e000446f888d14ee35a4a1f8a6d14de34e4008875d0f72032c74088af0d6611040c140eb838203aa0c8c007001e00cc06380010032237c2d7888d14ee35a4a1f80110c361d740c8809d287a030c6048c4b17362dfc3f5837100b9064600380c7019613ec0c892ad239653da0c8c00709f64c2c3dc8a6d018e060e0ba911d23ce060c26e4175800e13ec98584f301fe025c03d823d259212a41d240cb800e4be43a987591fce4ab431e8635012e2c5c2c3871c818f001c202867b1d9d0046003801911be00cc00085af0c361b2c0088e7b111229bc5368a771a7235a4a1f80cb0fb23a8474088af0346031c58185bd02e9031e00388df003200cc00085af01961f64740888914de34e445781a30882004475086cb1cf629dc6b4943f14ea351c536861b0c6a198c0c8874d27d6066c224877115be031a0cdc019111229dc6b4943f17c62f545c48b6d009e2f620c8c757113608742cc877108920bf45ea8b891eb62db2065c0070d9639ec01980010032237c2d7888914ee35a4a1f8a6f1a7229b4008861b1992066c0aa80cb03224be474088af09f6068c9ff817580f60bc43b88adf0366031e0638175218622d405c80b082eb05d405840c7970e2dac5e680c7177d06ce5f1945317c1066e003863d0c721d3c65a4191800e00cc0088cc911be22245368c790d9639ec0aa80cb25f213ec9ff8ad1287a31c47d080b1022622d40ba40cb800e1b2c04b80492446417458b85850e3902763f987e9189502362ca805b8f0a05f45ab9027103100ce04e8b09003206cc09088891d02068c5378a751ade34e475c82b500662fd40dd8bf7104638d430d930d20f2217c3488ade8067027458481b31d02222402d803300fb1adc0c340338366027402d8019111229bc69c8a6d024235bc019844916120ad46868e810d66068c22080010eba01f40e383210322066c06592db281645fc04640cb800e0fbc28e81d5000e0fbc8f383a50196034c10e8d270b3a03320eac00707de234c65f85df0dfa1ac49fd83a6838f001c143815d18e2230c08a8473267905760078b09200a4914a8f825502b901f600380010c821bec058811507de039403e81bd8642147406581b9800e0fbc1e78d270cc21224657411589d6502a03ec007267a11cc6e681b880b701f430d81b3013a0064090888914de35bc69c803308922c2415a84411d021dc42cc85a7038606f402d940b022a21e20e1c09b000d06ce04e801911be06cc68a81bb961235bc5fa8be917e22bf45f541b3813a165446f809d1612222c48a8a6f17ea35bc69c8631056a2fc430d81b283734d146c3407d813a165202dc019013a2c244468a6f1ade0ad45368c791a72186c48a8033088206f40e1809d16123a04000875d00b606ec0dc807c8387142400341bd800e57fc0d341bb813a2c244448a6f1ade0ad45368c7900021d7402d81b901622f1a0dcc88914de35bc0d9c7250325016e02d8bca834f001c1f793eb23ce087406980cd1c96300c5ca855716f103366038b7d0aae2e62019cb09056a18c445781a317c22f74392918d00650276066809d0265007e604801f184d061e55d813a819b02740aa80cd111229b442a87b90a1e0002066c155013a00644448a6f1a7203340968a6d1a1a21545f889f515662fac04284ac825b2f545eb86d517b9033604e812d00320004003883f0cc6284c64d916310022d0c29682d125e60ee4066409d830e027446f8001111229bc69c81550f721d740d995be813b061c46f888914da31e40aa87b9034e04e4003888914de34e46b781b5013a22bc2208509030506d667e82b4834f001c00788df0032069c19081870002222453b8d6914de34e453681550f721d741f7851d286a03f4a1f84dd07c6027474088af0d7a11041d2824905e2030c4e341a7830e006446f8001111229bc69c8d6f02aa1ee43ae8287034e05940d9ca6f1a1a032406185d0834f00040c381a1050e237c4448a6d18f205543dc81391112069c07a80c308ea355455f41a7801e00043ae8aaf17ba13fc5dd41a1800e026415b92770136212403c85830fae2aa41739341025d061e00088df0032068419081b1111229bc69c8155030e069cadf41b1800e0fbc28e923f1a4e2edc0d88104830f00040d088df00320c844448a6d18f205543dc861b036604e40078889030e2abc5ee83b5171106ce00383ef0a3a48fca1a8bb7012e06c642492d88343000400c88df111229bc69c8d6f050e116c0d08165034f22245368c7902aa1ee409c818794da31e40c341a18032237c4448a6d18f2000422d81550f7204e400d86b31d163a04563809c8037001c3318c9b0036284c201937b0c6a015c2df8e05002e09c49b0413980021d7409c8be282ef2ff400f8c0e82cb498400788ad115e068c5f18bd517ae2f748f1815d89be))))) (q (q (q (ReplayFast.packedGroup 6 0xa645f840b1800e2c7c003888714de00041ea8bf108462622015c02b157102664438a6f14da343469180c900e6305460780b317f902365ca83e916f101f600386cb0cee007431a863909ea4ffa033c6fd0d3d018e5bd83e1179101165e083e116e5009e5b683e1177500564fa899e8027001ca7188da8007001cad5809900890006001824d0002005430380270026019c3228699011a06dc4448d5f220201442cb89d30aea253449588c3103e17541b985dd14ea29b453b8d47199a31e46b490bb1f4236f4127850726ee130402c82530bea003c08486410cae1d74005861f0096042c8688fbf055a216c268911900c603aa033c0130006009c00080670bea006600380190bae1bb44478a6d1a46157c4624019800e20f400c934508e6230c40f8b9280cf005409980130006005430380270bba000403385d7111e29d475c91b700fa11cc046d2150b8d01f6003824d07860fbc41e84c10c0e195c693939f25fa09e40aa865110da562c8708e3500221ba40c7855524be1b3435885850b022492033c007107a0554328859d0033001c1f78d27273e095c084824f10c638844184013800600543038027049a195c000859b111229bc53689a518f2440400986450d320dcc7e98b1d18e242ec7d092031abe207c2ba808f0ba625144b1897700320d1434d88e9041210da00cc373085e082416982f700c651fa009c0030bea000c12680150c0e009c2ee888914da440400c92f700a2175426b859b0cae000402f85d70dda355435480130c1d017e0d8845b064100ce00383f104e64cdcaf8935100ae0af4082402780060934000806700be00040198003111229b469185f5000e056c013405f80060004126805f00cf17d400386450076187c2e680b914da175c63c85271b79017e003800100661e2400180150c0e0554328873d10da2304374921508e617d4693939f07de09e48d79539048a033c48e403380060934000888914da31e400c80330c8a1a6463890bb1aaa207c127902d0bad00ce00c8003002a2224537824d000200cc307860b00b617d4003888914da348c3868027804e175a02dc96d0b36181c32887ef091e485421589ea8067001c000801900060054303888914da348c25a86510e1a175c2fa80278abe355200cc003002a0cd4303401580060692009c00708e61a6476683ef273e349c13c8109022e2a4406988628023140c39f89228007009c000803300b6165401980190022000402d800300fa222c48a8a6d088231e402f8013002a2ef42ad881f2526093c0c28bd2802b001c033912f102d004e48a888b14de34e445681a314ee35a453a8ccd1a8e000400c803300b6000c5fa8a6d10aa1cdca1f8bd3152e2fa45c58b6f17d6012c35f85430a8a25ec4f789590026005430e87330c2d019e003878522fa3a8ca31806680bf001c220878502fa20f4ad58eb304864f9c40b9463195a017c0b58847213e2ef496c824f23aa3dc203ec0070066006400880010f0a45f402d80030fb23a8ca31806727ce001c75195ab0f0a230c40f8a4925260b14845827c80cf1e140be8b331fc63a8c5c086ff02d61ac403d84f111a90116003883d2b563acc59486e50b7a015c03d826106362ba2008c027002200cc046800080230044013c003026500460038001006600643c2817d00b62c1403d80ff0dae18f4279888b14de34e4008823d09723f8c2208d9c8023011406883190d6254ac95081e12a79000e46f8011111629bc69c80270fb222b403e8002805f1414121805e80070044013806702aa04644448a6f14da29dc63c8d69005e000c55d8309155641b4060402f911229b4008802700ce1f644568155115e00bc08c84490346066c05840cd83f61bec33781068163305c5e58e1f019a02c2083c1070e423a6c358402f82aa046401387d9115e112445681a300ce004446f888b14da31e40174119804e1f6400888df17c62f8444589151d4e29bc53a81a31a723ae40c84087800e1e2c0a64067800e1f6400888df000200cc1f78b0314d622245998a6f1a7222bc22091e702e60e9408190750e9a0554372873d238e1ac4a5789471a4d009e00888df003222245378d0d1a72021c03381870d6e182c9108e811b120c1408c81390f721f745688027023504e64448a6f0d6e34343058d8914da31e4061813880cf021c46f888914da31e453a8eb914de34e40088067115e22b40d18155032211240178197159e3f4c555419791be00444448a6d18f2021c5378d3900ce22b445781a302aa29d475c8191089200bc8808803033603340588bca805f2b4c6258c19280200bc5e694ad0d7e20d40e688d70a05019e04388df000222245368c7914de34e4008875d02aa50f456894ad18e20dcc0588f2700ce1bd4922853b10e21eec06281ac819b18241614087800e006446f8033000256ac4448a771ad229d475c8a6f1a7200441f780bf02aa021c45788ad0882068c35991e7074a034c10e8191089205cca1f80cd032e066e0d18a6f12da06720cbcc091736155c5bf4173800e0fbc1d2823d048a234c0ea8b1902e61d3c2c095188323003c5f18bd717c226e441190792479021e00380190066237c0088889017e29dc6b48a75199a29bc69c8001013a50f40cb8ad31812312c60c8b9b010e1fac8b688b10aca0c342a18441129a06448f39231299a034c4b94197813a) (ReplayFast.packedGroup 6 0x4cf4244934f253a02dc68680c9050e34e40b2810908e6230c03580c302aa18c4a0b92450d82071a035c0c91a46302461e8c1927e2309c4fa8255195245b48238af280c7001c99e8473269e37340754057800e003c0298037056e170c99e847304e620f41d78287001a000409e811f01ca0fac4cd89a1120e013403180570499018e006888714de34e46b7816500af221c53a8ccd1186207c3c1850700ae44042d683c317fe30848188c0e80af302461e90311831014e0038037267a122415b934f107a003400083d5142602e40d0826b253a1a94a5783a7245a110410e86530e8d00de143800d000200dc02b805300da018c022888714de29d469c8eb92846009c8b68eb7168a1e94412806b23c62aac4618543141a22544334027804e0002029c00d00a501b609e803700ae01b40528287010200344438a6f1a1a03245368d2314ea326469c80b301be31146118c151792289c8808f27236e16b206fc00d110e29d464c8a6d1a4602cc6668eb701be23ac7e5822f1785037e604940127e2309c41c921f11f502ce0068bdf17c62f645dd8bd5104a3ab44614081800200dc02b806d07aa0204006947d110e4b5c5378a751a723ae4a118f9b2802478ca5180050fba27345658bdf1de2299a040c0070cde090c0fd8081100e1d642db85bb09e21c841c6803d05c60b72052c0070f460532036c00700ae00dc143800d000222a439d806d0db6047c40e8053014a027e4438a6f1ade018469c916d013e003c4438a6f1a7235bc6228c3923c6137c3f682a90ca5027e0078887016629b46388b1d08ea29bc69c916d18f235bc75b915915421c8c67781cd139e2bba02bc037050e003400083d50172018c0368be501aa51f402b88870f0e29d464c948518e223ac11792f480af001c12183a901fe198c6a18079013500de0038287001a0ebc02b809f006e17dc12686070bae08bc45c85dc806f001c04f803700ae50c49858441015a13dc9038348815b1664006888714de29d453680bf1a1a34e475c8c9902aa032407d8786813f001c01b80572862118c9c2800107aa23448e3849b15e100de003805728624c2c2318441075e0a1c0068be509f600dc06f87d90ca617dc12685dd05d608bc3034057801a22a402b86db110e29bc53a8a6d1ade348c030809f0ff21824052802b8bee166c391802a814b221c53a8c9914de34e46868a6d0fca00566b780611a724b141e180c5188a005461e409f8db6221c53a8c9914de35bc1d7828724ee004c04f85c3015a042c2fb859b0bba21a44558745109e3adc05281cf0401042e36d85c3110e29bc6b780611a722074059815508d63e6ca0b86bf14cd02ce35b860b01860b1c61e4057800e000400688a902160f547b3809b00f21b6425083d700ae236405a8663110e29d464c8111000e003404d86d900020f547b3807909420f5c454810b00ae236405a888714de35bc0308a75193234e433187f90c362074059947d1e121a949ea846b282e2b040c940b394da348c3dc81550166030c221410b800e003c1d78287027a047c072876107d61fe436d8887134222645378a7514da34e464c810b022317dc434889f0f9d042e96283c3011e031475b8c4481d74d149b8406d8e760f84432403789f600dc06f40538bee1a64427400d800e00041ea800d00da237ca3c82af0002237c036800d021651e414185f50172014c98180ea82170004a3c82830f2219bc79186e90f7d014e00387911462053c4008052820f0f845df409589820f7c32240938c8a0f8430f406d800e003400083d511be4274ad280930f0a05f4a16809500b201b455685a5078a07c40f582f9102e01ec07784f11d4501b60038785285a21147c5959d00da0f3204ac0070f0a50b430286850676233c0f8812501de059a049c00111be0f540068093213a569406085f5027a0254075c0eb110e29bc0aa81ba812b001c1ea878f0d0a1ef419d851d155a07c4092847302ce03bc2908dcd0ef1024e00388df001a00041ea81072b4a3eb404a8f8b1e3e04a469f8092820f001c0ac933d266e00cc7c58cbc81f3221c46288e714d903ae006875d10aa04b44438a6f14da343469c80c903ae12b46078bfd182605dc15889f512a5034605888931eaa069a067c155150102c626083e90c3d010673a8b98801b00041ea88df016251e49f3800d0082043ca324041800e0a0c3b09478801b001c000828328f20f54337800d0f3a090c85694b902be0eb456686df03ee03e4462400d800e0004a3c82830bea02e43378287260621545598bf317d601cc00680410f52048c08840b98ec2001a058c8df000202c4ad280b917da03042fa800117e6221c536903d1a4629d464c8ccd14de269469c8d0d11325694067813d075e21545e98beb17163adc1e180730c121f9404785750baa25dc4a280d117d214444dd917112d6285c0e2854305260dec224876b115e41bc21a40d1800e1e6c30286851e7e0554a5c912300f61ba43af40cf97e622644438a6f207a34e46868bd317e22fac4fa8eb7078633bc3f28aea8183001c07e95ff26820c5c99140b9800e02541c040b191be02c42fa400d97d2003c4438a75193229bc4d28d391a1a35bc5e98bf117d61c8c65d825513ea45b4af1899f15de1cfc0068203118a072448740b1800e237c5f98b1f0162221c5378a751ade34e464c806117a6)) (q (ReplayFast.packedGroup 6 0x40c92f81ab23cd00e6013801f00720004011809f0102003402d80b1110e29bc53a8d0d1a723ae4064916722da478c06181551f36380439f91b701ed027e5c783e916e50236003855503f203c2040c00116da0fa45c44039910e00440008023004e3d8400f80b1001a02fc0714027800e004400f8023001a00041ea80390a9a025401d80810136221c5378a6d011a343469c916722da478c880809f0192150c05283df17864b1401340a5970e0f645c8409f800e016433780cd03ea1b34042409ba9822e3a046c081012a03d406183df15450216003930b216102065e683df1735014e00381fb113a50b433781f505723a848a84039800e004400f802300020f54015807700a6183c01c88d3197e07ec165806b0bae06bc0368a6d0dda348c6d54039801a014c008802b01ca175c0d788ab14ea1bb464c815500721b22029c011005601dc00f8023001a00041ea805311a632fc0fd806b00da02fc443406d8d9a1bf42c086b080d74fec92f82f880a70044015801f01ca02b4006800107aa014c4438a6f1a1a34e40648039018604c201cc6010071014e008802b003e03940568601027a00345698c1900e600e60aa86cd28fa3504889402b800e155403a8b188023001c00f8023001a00041ea801101623d840468039110e29bc6868d390056005421680c900da27d402d87ed1ce6194c0cd8147110e29bc68680c91a72170c02980c507861cd202dcb7f07d22e6a015c00d110e29bc69c8d0d14da56fc0c3885313ea332c3f6808500e5005600389030e02078c0de4011800e0034011801f000204f4008854d012a00ec00a806b07be221c5e08aab179a2f0c53791b71a72009e1e180c4802b001c0068023002200ec1908059000202542a683d5002a07ec3378c33001605b415c8127004e00ac2978779110e207c63880f48057001c00b9517067237841d084ae804f001c33780cd0e722ccc29782391bc20bea008c01500020f5446985c301ca1d7409e800d003e004432b824d0b36183c30381af092e175c5378a6d1a1a348c02d91010786055437680f901cd004600a800107aa234c2e180e5027a003400f888714de343469c80c9002256fc09d802b00e5004600f80e5001a008c4438a6f1a1a032469c801500020f5446985c3004e014c00891e300da45b48b380c50e7e0f0c90a873480db00041ea815501e5004600f800d110e29bc68680c914da348c69c8d6f17c6302461e93f1184e45b412a89f5243e00442a74053910e29d475c8a6f1ade30640aa8052804f02840fd86850bf6009a029cb8f18261fb460b92450d9e0a54719402b83ae440402880c50baa304c09a8062804f019c0678720802b001c00f8023001a000445486db002a1fe407289b1012a1cec40e83df013d005636d8899110e29b46918a75193229bc6b78609005634e48b68014803f001c011800107aa009c02a80b11ec23d9c00f855500f213ec36c801d009a221c5378a751a7225b475c8c9900a6015c2ca8ea10195015e003842d1ece155427d863d012e16147cc852b268e236c97e815713021ac2029c079009a003427d8599081604043c3947d1f363804a42847908ee459c38486531de2112c2128c892a0a3ef2026c6631a85007600386d90cee4e1c8a28601119a007482e8f25047a33e49f5401f800e008c00080271ec202c402a800d07aa023401c875d00d210b4a1a8097008a221c5378a7514da35bc69c84231a8e03440aa801f0fda39cc0da86530d7a1aec061818316d9011633b801d0a421c645864039816253ec1f484bc806f02844248ad6804f008c00083d5004e0164017c00703f60502013c039000d008e0068001050e00dc0298057005e024c0228027168a021c464888700461fb47398a6f14ea14dc32986c10d7e35bc75c8449056a4404506854310c23bb44f7882b0be5008e0078b45008a024c46488870fda39cc53786530d821afc6b782a909be041c011402f800e015c0298037050e003409e811f010e00bc0368887049a191434c859b0c1e181c2ee84970bae29d453688c5258a333437686f718e2387c0a885d3140e2414026862e805f001c006811f006e014c02b8087005e195c12686450d32166c30788150c0e17741b98887118a29bc6b789a50d86387c6af81550c1601449b182c7296616b43498503086e0bdc798406d801a00044438a6f1ade34e40b2806b801e221c5378d0d019229b453a8ccd134a34e46b7806b22ce4404061806d23c645b42b0854313420fac23a8b1d07b22a845ff8c210392137c3f682a91e6101b60078887018644045378d3922ce35bc3e88bfd18261fb4329844b02c62b7c776406b981230f460c84df04aa27d48b68a5c805f001c08f8057006e19bc035878b005d01ae003800d023e015c0298287110e29bc6b78d0d1a72059403581b5018605544018115282e45b40ae8c7080d7001c02b811f001a221c5378d6f050e34e40b28d0d027a00dc5698c19095a45b40aa81c7282d018e4fa88ad03ae1aec2a14057800e014c01b800d0002186c1e480b9012623240138b450fda221c5378e730ca635bc22584491f02030c38d85990135006e003801b18ca4ab2029c007006e003441e933d08e6014c0bd888714de35bc02b860f102a1b0c02f81b702a9015e003805700020f5401b800d00a605ec41e888714de35bc536806304d6) (ReplayFast.packedGroup 6 0x35bc02d810105e2198c50982ff0c6a04740df83210b7e01ec69480b5002e0cfc0b94025812a0334056813b090236340128b59087e05cc59640a3803e008c0048143080201040118b09028604bc143801f0012003400084210076070c2cc888714de29d453686531ade34e44b68eb91a46016c31881d30d7a040483c9005116a044407f900101462f2a097c00d000200e407880eb025e123494e80970d2e02620a1c0410002050c0c1c0090265050e04a803b02b6070c04c809709de14b426585b30cc602d2007c00900821d740068f61111229bc5368d6f1a46016c0e9800f031a2de2007c00d1ec2003c0c18b868013008c58488df001a000421080092b4a22247408a6f1ade34e415a88af0346007c35d806197162fc40308bf4801301043c880231612194c0a188df001a500c5378d391ade008c584800917e1018631381008083007c0118f091612000421088870ca629bc6b78d3912da018431886bb0d7a01020c8c00d0002108404f879f1829063e0d18100805b221c5378d390d6e00b44564041820215c417b8c3918764f14a82402d8c161adc0008421110e23946b98a6f060a00b42d4804082231af435d87430ae204441028203129e184434a87cc831b30840518bc683131bcc23e88c4830f003c5c74185984600146124027982a001460b400d801a009c099400f801e0ed20c1c00f09fd001e0fa800680bb003c02e4177907a001a0b9c2c1000d05b697c800682d726bc0034167a862001a0b2c2d1000d058e30a8006816b02d40034161a73e001a0afc2af000d05761b0800682b7184c00341599fce001a0a9c18d000d053e2aa8006829b479c00341478972001a0a0c8b9000d04f615c800682774fac003413982c2001a09ad5ff000d04c646d8006825b552c003412ba22a001a092ce6b000d025e04b800682474d04003411f9b2e001a08ecc9b000d046e6648006823345f40034117ab56001a08ac45f000d044600788e0821b4e14003410ba596001a083cda7000d040e10580068203003c4e340ff8846001a07ed397000d03ee6a6800681f34f8400340f7a892001a07ad349000d03ce9f6800681e34cdc00340efa616001a075d33d000d039e83a800681bf003c47840d1a37e001a067ce9f000d033619980068193470c00340c3a85a001a060cf67000d02fe54880068173341400340b39a4e001a056c3ef000d029e07f8006814b03f4003409b8756001a04cc3a7000d025622a8006811711840034081848a001a032c23d000d011e12180068077100c003403987e2001a018c405000d003600680270be900360008039004e215409e801f001a1f1400380310f0a52e407e8b05237e1e82018c0070f0a0fcc59e91af101a00ec5c0400d803e011c000803900ca009c42a808128f2222453a8c99001a022c451803122461bb40c4408b800e19bc07e92d503b213ec3454081800e007c02380010072019442a813d07e6208404c827f1f5a10e41d24065800e10240874047800e007c01c8285004e00040239479023a215409e888914de343403280c902190196003802700720a14000804728f2007c08e85370f822fac4448027001e29bc69c885324420c1430586b71a1a36244f488f7000210845de8bf30102297c5648d7b00ca1bcc2ea896908a1011e0038f3f167900e601385f50072215400f800d808e009c09e800c808f009c40d4039804e00e40459479111229bc69c8001008e04aa048c0070d9639ea045c855003e009c060813d011600360068bea8117009c060881a8103003c182800108422fac5f98bbd138e182c5648d7b14be067c0ca86f30c561a8c21385d4808f1acc6b3400997ea003c39288ad034600042108f81231a002201dc48d2ab500e601385f5003e215409e80390d6e003201cc0070ec2009c5f5400d8c160032013c007080a000422a8027074e564458080ef0072237c00f860706c2008c328857300e238d42eb86e90cde3aea01cc007080a000422a8027074e034cac88b0101de4f8446f801f06c2221c5378d0d243a008c0239245097614b4460866f1ebd009e003800127c2101446f80270072195c260859b0c0e183c040860b03f60d8404a803b0c8a222402c85dd102a29bc53693632b0e52cc6b780d32b9a387c0b685430cde0f642eb4081800e00049f088df004e00e41b080950076055410b4039800e237c013800127c204f41b0803b003e046c01c800f15762e3c609809b0769016e0da8ad2804f001c00093e1026e047c01385dd102a237c303859b0cae0a1c20284550842221c5378a7514da35bc6868eb9199a117430593630cfa52cc06983ad043a1d1480590450eba16ac3f880911c3e150c0538f3707b220ac42b851b252101066868d39011500e635b860b000210844438e731ae629bc5638c0309b6343469c808b0fea214a013c007001e237c08f800127c204dc1438421110e29bc53a8d6f1a1a34e475c8023161218c4a0b82b50d821afc4e3815d060241e4a868c3c8047228c000401f88ba0002006cd73005a01ca000c001001a04ca008c007268257fc4418152800300340008023003e009c02d80810022221c0588a6f1a1a03240618155008229bc69c91670fba27340cd8e988023001c0118001004e3d8401c8011003e0f5483a80b1001a240c29787010cc2221c74f8105017e09142c58b330d62))) (q (q (ReplayFast.packedGroup 6 0x146432e80b90aee00fc236803514c500fe0138001000600a400287ad0a320a3c3958d650d8a246c51b403582ce022c05a806e805b228c000802907ea20940164009804e0004014800307ea209432e8009006a140401f85190e56011c025c8591db6363c4604047804e000400187ad01722f9415281db086100fe00083f5006a228c0008029007e140201ac0290006009c000800907ea209432e80350f5a011c218885311862a142398a3902c2093c3574047815a03040a78079094100d60138001005200241fa88250cba00d4020cac108d900d601380ed015a039407380e88013009c000802900060fd4412865d180210c4020846d006a055428c80470a02012c2bb80b910b23b6c51b8a391a7229544568e1f22360022025cfcb0051011e22e8001004e000c00280290cba00d40aa851907ea0504147872b008211b429b88250aee44047cd808d0786165c48d859913e2294cad14035804e000c00080348083000403f850100520004134403f9f9615da016c001027e1402014c027000212aa013c001162100966aa846c8047025c000839f0c7a4abc266807916420924648809b150e110421e401f96b2009420a401d812a02b4066815d013d006658e8500801300340048f6c801b000c00286bf0d82150a004c6f70dea1752002c0011afd000e2538001800617d400680030c3e0014307801901262234322801d0c0e387c53a8eb90cae002400080b90982007c97b802d031216b42ea80230ca221b471a87df2b16217c1c18542803b000c0d2401980060014004803f0be9001600185f50006003400c80930c8a002400293870bba187c32b800101721304025801d0c0e223c53a8a771d7233346b48e1f0396008c328886d1c6a562c8708e590b5a15d42818a1b004e044c2eb80a30df1009e2ee861f0982012c0a4819910c5007600080b9012a1e1458288a3009d006600185f500060034002800902ee02c4000845d270e0062002c005000617d2002c0030012000405c84c10bee237c43480050c8a008c9ef8650800b002400188df001a000405c801f00aa17dc30d80cd01da01340a786510bae00742a885dc80070024006800307aa0014013815f1ec200fcad24027800a000c0048027026600241ea800d021e5692013c3d5001a039c0008095017202647b080cd238e52bc0b1400580060f54004800d0002001400f802702be3d84ad280230139009e00183d50012003400080270006007c002861b0012003400080b91ec20134011811128fa2b02013d5a50506011c0b380c9088213ec5018652800b000c004800d000201cc46f95a48007008c00f8003000a00344448a771ad250fc0134005800600a400f885500b62faa001c029003e008c006888914ee35a40048005287e4e1c0208003111229d46a38a6f1a720034000842117ea2dbc5c58be900ba2fda020c78502fa2c149c3800100e60004068807b014e026c10e800d16de2e2c5f49329049e4ab408e877f2a120c7431e4029803e008c006888914ee35a4a1f802911be009e03083e3111229d475c8a6f1a7200042108027139a3a6441181a30081018602d8c18804f22245378d39001a00042108c4b16fa305c1f18026807f000404a800d015a03340a680e7007e363202ec3e3139a3a6410a818e8053002400293870c360004043801f004600344448a771ad250fc5368a751d7229bc69c842100c2027405180ab07c600a403889cd1d32208c5ba8b9117fe068c83c805c805300345be80291849028e0008095001a284c05a8663037e01e4040859101362cac04b942b04ee047c01e8512813b021c04a80ad090203340a6813b0146363497e8065264a52bc17484af087e07440c540618002021c04a8785160a013e0be807b014e026c02785530ea22cea027c0950f0a05f4582807b014e051c0668087028a0a24387815303020452020d079020100a65cc804f180d009e9108717005a037a002c00100c2008c700800504660442002c02300c222245378d391a1a00240008421000a02e400f80410052009c35b860b2442214c0168d89013a037a014c009000201840118889000a02e400f8a771ad229bc69c800d0842198c05a811d05e201e4014840b023650fc3ec8e81115e1af435d810082230614613409f829a039c49b4027804e3062002cbf317ea00145fb404d8046000405c80ad019a0644051804c80c3027c42a80610001027e46f8beb00020024039802311be05c404f40f5814602d6331811d0099028e03c80810191027e006800108421c2c5f94073808e1e740b5875b102e029c07a406188ba016e006888914ee35a4a1f8a6f1a72343400084210d6e182c91080731d02452cadc85a901bd010653a8c99001a00042108b7b11de2df2016c60b06f1002600485f50012166c00084210046194446f86070e8e221c5378d6f12da1b0c2478a331c6a485419482f504062792007c15b03861b6405a4009801a0024007888714de35bc69c805b005a008c318801f0d6e027c6098187183100b60c18001001e04dc016845c801f186c00f80a300820184088800e80c3028c00f8023161200240068001084256944448e81024229bc35e86bb1ade016c0304111801a000404a80ad027612046c68b5908290106051801f00462c240048041001a00042108183004a3d844448e81024229bc35986bd0d76) (ReplayFast.packedGroup 6 0x3e400f813a80271174008c0070b2a00040b48001001a00a42bb8011002610c4056801708da00543988733236e440400c80e7242a006c00480010d9a02b4239847901664bf43cc815700ce038405b401b801202b40bb814f01de1b44083814d025606a400d8487268e019c2c586b08037009c03a80ad02c24c540924019801202b40bb802b197e234c0fd807700d601b200bc009015a240c38281b90252039c06781050102162c59986b124be06a40d5814c802700040b48009015a03040a780790da613ec31e80a5016a015a008c007000215dc3ca8011086200540098168802b009c00380010052000c002800d0016119c2368609236e0f0c90a80c5150a2a1c4a88a3b08561f22009c0070002002c0138009000600a40068005015a10c43ca839f08ce240c38281b90252004c24c866d22fe159c6338a29192235bc3608a3f150e294c3e4801513ea1b3c16682871419004e0f18008802300042bb8169000e000401480050012000c013800d00161e541cf8467015a0044236807d093246dc07f86cb0122294c21690e1242a11cc3c68a6701d627846538023096215e2008c009015a01a2006c00700021462005c0070006009c00087ac800f228c00081690002000c2bb800d0a0211d4152801102aa005c218860b0032126400d89f71aa6254400e81fb0062001c2368ed7243a04240a54007800215dc006850102aa005c21884750032126430582a50036254400e801100b2004c33780071d42002a00ec001000600b40028475003639944fb86b70c16004c39b801110b21ee420883dd243a189485d80bd09a2094c13a401b8052000c0028a851abe0144062400b8002002400681550aee140400b84750032006c0088059002619bc0fd80310016001c0938ce5010a0074010806502da02bc64294630b6e33e43eb82e3007900760048079024e3394008813d2b66161c3b9401b80060004004801110b2126402c84310d6e004c08c875314921334283801d08224344687914a8033000401280090106004a00bc0010026004442c80c708220d0c23680b500f202040ac880902ea03da006c02702660004014801100360164017800d08da46dc0aa95f700060004004800d08da055437684310d6e02b42bb8013006603f400b816d1ce238ea00bc009004e02b400980fd002200649a388d30262058497e80cf002e020499281f300861dcc257858701dd006600980a10032053c07980ef155205343eb858d025500ce0048029000600143bc80510a0e03144c98918801b0024056801301ca240c07380a110921c0429781b90efa00343a780ce805f00240568013005e00fc034842d01fa0124065401b80020024009878902aa1c342368169015a030cafb80090ef24c9c2928521008604c200cc00900f200da009c8a3000200140018029073e1fb400888590f7215dc00c84310036126433681550c161adc4298013150a29fc43f87270e5211148808eeb13ee268c37886f32b9a402c31585ad011e1e6405d80db0a0625dc04484bf117e10da00dc00100520014001801908620e7c0aa801b1ac211b200dc001001215dc00d8501163a1ba4637401b8e1a002200cc00102d200a400081550aee006c23686ed236e0064000846d1aaa00a40008003000a15dc1cf87ed08e61e3405980630212091a00dc0290002000c01380090022006c1908577073e1fb442c805f0512140406c841107ba198c509858f02ca28a453f88ad0d6618d426685bf0e92381410e8db4803700040b4800102aa006c280803308b211b2019c009002231bc66d81030e06015417f8139256a042c0bf401b8012004438680ad0182006c2168055017e011404b401b824604d418b816e802300040048011010e05a2008c8a3000200a4002800302aa0e7c01a87b90aee0044218860b0d6e214c5428a7f1346006c28082a508ea2d3470f8c71163a32a40c48d5f02a216e44b88f31086e1124169401b8052000c0008009086205ec77984988023002401380010aee0554008850108ea05a401d803300360092019c00100121e5c0aa8d5502f211b2008c00902f603c407582730072077c54e8ce500823e2c2498033284a004494f40418012009c0bd805f034100d60148003001200043ec87ed022e0e7a016c75d001300040048168802700040018029073e10c43368994801b04145ce80128013009c000802900060fd432e8825001a0024280802d0a3200d405c804a806b000428093a30aed00b6004802c803b00c40294009800200a400683f5104a010400080270cba02b40068009006a165407a801c806b009c00080030f5a02e4086816701a6110406e82ab086100260138001005202b400680090cba0fd401a840b007e011ca28846c808f009c0008029000600141fa8825093210c435b80890816030c42c87b9167e228c25885771af6230c028878d018a27845428a8714fe15ec51c8eb913824c3c8ab911b121900fe05680c1025900d60008003015a0354086816701f610c40698441099a182c35b8485244100360008027000600a400283f50012126441281550f5a146401a8859007e14044608edb146e28e469c8a551f36387c88d90e110be3a644e68895001a1dc201fc00102aa002424c83f5008e11b401f835a808f009c000865d001200d406b801d01c500d6013800100520fd4004849902aa)) (q (ReplayFast.packedGroup 4 0x216488d90e10a06005c3988733055a036c7894017800e009c000802900060034005800f0022140423380150862230c23a857702d2004c05c885910a62a1c75c911b1476230437986f103b61f241ba80a88027009c00380010052002c001800d000a00540088467001e10c446086f10a02230c23d86f30ba6214c5438a3b073e1e548ee8d1d03b5003e0008169004e001c014800d00020024007801108ce0054063801300e2230c71a846d08e61ba405a86630cb2196c2969055023e4b0a009c0070b2a0052007c00102d2001c0008027000600340148013073e0054008850108ce003c24c8017150a2a1c7758eb91476392c82c86cf1956062446182030bde0bcc0544017800200340038027000a00a400180130f2a0e7c00a84671dea505c35e86bb020241e48548570801f0004001800b005200340098577073e19dc0078859002e2a145438eeb1d7228ec31382211c95005e0018009000200a400680130aee004400a80f9073e3bd435982ff00e211b200ac00106b6004e0148001001a298c008c0270266001c01380090026005404e8010802b00040b48027000e002c0018029001a00040048795073e004423380ad25ce363413c8013002a10c435b885318ce2a1c2668a3b23ba01c42b6846d166e041200ac009015a363424080950426) (q (ReplayFast.packedGroup 1 0x240008029001a0014005800308ce00442808015001e10c442988c100e2230c54386f10de611b423d847502d23ae446b85d50aee004c04180b90932) (ReplayFast.packedGroup 0 0x7004e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474028 : (runProg 6 (evenMask 217) (s2474028,get4 s2474028 0) p2474028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h61 h63 h112 h122 h125 h128 h191
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474028 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2782,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z795 1),Z3718,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1411,Z4104,Z1411,Z1411⟩,(R u112 Z2048 112)⟩,⟨⟨(R u7 Z287 7),(R u57 Z2928 57),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z948,Z3874,Z948,Z948⟩,Z1561,Z2265⟩,⟨⟨Z468,Z3351,Z468,Z468⟩,⟨(R u6 Z1074 6),Z3956,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1743,(R u112 Z2413 112)⟩,⟨⟨Z612,Z3555,Z612,Z612⟩,⟨Z1271,Z4029,Z1271,Z1271⟩,Z1880,(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2807,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z849,Z3763,Z849,Z849⟩,⟨Z1428,Z4125,Z1428,Z1428⟩,Z2126⟩,⟨⟨(R u71 Z313 71),(R u125 (R u121 Z3148 121) 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z976 u52 52),Z3904,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1624,(R Z2300 u61 61)⟩,⟨⟨Z503,Z3408,Z503,Z503⟩,⟨(R u7 Z1116 7),Z3974,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1775,(R u112 Z2483 112)⟩,⟨⟨(R u6 Z651 6),Z3586,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1312,Z4048,Z1312,Z1312⟩,(R u6 Z1918 6),Z2688⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2835,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z884,Z3803,Z884,Z884⟩,⟨Z1481,Z4151,Z1481,Z1481⟩,Z2170⟩,⟨⟨(R u1 Z379 1),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1000,Z3920,Z1000,Z1000⟩,(R u1 Z1659 1),Z2348⟩,⟨⟨Z530,Z3443,Z530,Z530⟩,⟨(R u71 Z1153 71),Z3992,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u7 Z694 7),Z3620,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1347 u59 59),Z4066,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1952,Z2706⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z2881 u52 52) u64 64),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z916,Z3835,Z916,Z916⟩,Z1518,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z434,(R u128 (R Z3312 u127 127) 128),Z434,Z434⟩,⟨Z1041,Z3940,Z1041,Z1041⟩,Z1710,(R u112 Z2371 112)⟩,⟨⟨Z569,Z3501,Z569,Z569⟩,⟨Z1207,Z4010,Z1207,Z1207⟩,Z1846,Z2607⟩,⟨⟨(R u71 Z730 71),Z3663,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1385,Z4085,Z1385,Z1385⟩,(R u71 Z1999 71),Z2757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2786,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z804 1),Z3724,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1415,Z4109,Z1415,Z1415⟩,(R u57 Z2067 57)⟩,⟨⟨(R u7 Z295 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z952,Z3878,Z952,Z952⟩,Z1566,Z2269⟩,⟨⟨Z474,Z3372,Z474,Z474⟩,⟨(R u70 Z1086 70),Z3960,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1748,(R Z2434 u127 127)⟩,⟨⟨(R Z627 u69 69),Z3568,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1277,Z4034,Z1277,Z1277⟩,Z1886,Z2676⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2813,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z860,Z3775,Z860,Z860⟩,⟨Z1434,Z4129,Z1434,Z1434⟩,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3158,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z980,Z3908,Z980,Z980⟩,(R u128 Z1631 128),(R u125 Z2310 125)⟩,⟨⟨Z510,Z3415,Z510,Z510⟩,⟨(R u7 Z1124 7),Z3980,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1783,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z664 70),Z3595,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4052,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1924 6),Z2692⟩⟩,⟨⟨⟨Z141,Z2844,Z141,Z141⟩,⟨Z894,Z3817,Z894,Z894⟩,⟨Z1490,Z4156,Z1490,Z1490⟩,Z2188⟩,⟨⟨Z391,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z391,Z391⟩,⟨Z1004,Z3926,Z1004,Z1004⟩,(R u65 Z1679 65),(R Z2355 u48 48)⟩,⟨⟨(R Z552 u44 44),Z3469,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1163,Z3996,Z1163,Z1163⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u7 Z701 7),Z3635,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1365,Z4071,Z1365,Z1365⟩,(R u7 Z1968 7),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z2885 u52 52) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z925,Z3841,Z925,Z925⟩,Z1526,Z2253⟩,⟨⟨Z443,Z3320,Z443,Z443⟩,⟨(R Z1053 u69 69),Z3944,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1720,Z2382⟩,⟨⟨Z577,Z3512,Z577,Z577⟩,⟨Z1215,Z4016,Z1215,Z1215⟩,Z1850,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z3677,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,⟨Z1395,(R Z4090 u32 32),Z1395,Z1395⟩,(R u71 Z2004 71),Z2761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2796,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z811 1),Z3739,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1419,Z4114,Z1419,Z1419⟩,(R u57 Z2076 57)⟩,⟨⟨(R u71 Z301 71),(R u128 Z3095 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z957,Z3896,Z957,Z957⟩,(R Z1583 u127 127),Z2278⟩,⟨⟨Z481,Z3378,Z481,Z481⟩,⟨(R u70 Z1095 70),Z3966,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1754,(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨(R u6 Z635 6),Z3574,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1286,Z4038,Z1286,Z1286⟩,(R Z1900 u69 69),Z2680⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2818,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z870,Z3782,Z870,Z870⟩,⟨(R Z1451 u61 61),Z4135,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2158⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z985,Z3912,Z985,Z985⟩,Z1640,(R Z2324 u105 105)⟩,⟨⟨Z519,Z3425,Z519,Z519⟩,⟨(R u7 Z1130 7),Z3984,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1794,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z673 70),Z3602,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1327,Z4057,Z1327,Z1327⟩,(R u70 Z1938 70),Z2696⟩⟩,⟨⟨⟨Z164,(R Z2856 u127 127),Z164,Z164⟩,⟨Z899,Z3826,Z899,Z899⟩,⟨(R Z1502 u32 32),Z4162,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u128 Z3303 128),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1025 u5 5),Z3930,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1695,(R u112 Z2359 112)⟩,⟨⟨Z556,Z3483,Z556,Z556⟩,⟨(R Z1187 u32 32),Z4002,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1828,Z2586⟩,⟨⟨(R u71 Z714 71),Z3645,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1373 u123 123),Z4075,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1977 7),(R u125 Z2728 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u128 Z2896 128),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z931,Z3860,Z931,Z931⟩,Z1532,Z2257⟩,⟨⟨Z451,Z3327,Z451,Z451⟩,⟨Z1057,Z3948,Z1057,Z1057⟩,Z1725,(R u63 Z2396 63)⟩,⟨⟨Z586,Z3519,Z586,Z586⟩,⟨(R u57 Z1226 57),Z4020,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1857,Z2626⟩,⟨⟨(R u112 Z772 112),Z3696,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1403,(R Z4095 u32 32),Z1403,Z1403⟩,Z2023,Z2766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2803,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z830 65),Z3752,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1423,Z4119,Z1423,Z1423⟩,(R u57 Z2083 57)⟩,⟨⟨(R u71 Z309 71),(R (R Z3102 u122 122) u123 123),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z972,Z3900,Z972,Z972⟩,Z1616,Z2287⟩,⟨⟨Z495,Z3385,Z495,Z495⟩,⟨(R u70 Z1102 70),Z3970,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1769,(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨(R u6 Z644 6),Z3579,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1294 u58 58),Z4043,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1905,Z2684⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u63 Z2823 63),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z876,Z3787,Z876,Z876⟩,⟨(R u125 Z1458 125),Z4147,(R u125 Z1458 125),(R u125 Z1458 125)⟩,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u1 Z370 1),(R u125 Z3192 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z992,Z3916,Z992,Z992⟩,(R u1 Z1650 1),Z2336⟩,⟨⟨Z525,Z3436,Z525,Z525⟩,⟨(R u71 Z1146 71),Z3988,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1800,Z2547⟩,⟨⟨(R u70 Z679 70),Z3609,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1339,Z4061,Z1339,Z1339⟩,(R u70 Z1947 70),Z2700⟩⟩,⟨⟨⟨Z190,Z2863,Z190,Z190⟩,⟨Z905,Z3830,Z905,Z905⟩,Z1510,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z427,(R u128 (R u112 Z3307 112) 128),Z427,Z427⟩,⟨Z1034,Z3934,Z1034,Z1034⟩,Z1701,(R u112 Z2366 112)⟩,⟨⟨Z561,Z3491,Z561,Z561⟩,⟨Z1196,Z4006,Z1196,Z1196⟩,Z1839,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z723 71),Z3656,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1378,Z4080,Z1378,Z1378⟩,(R u71 Z1991 71),Z2753⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 Z2903 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z939,Z3864,Z939,Z939⟩,(R u63 Z1550 63),(R u112 Z2261 112)⟩,⟨⟨Z459,Z3335,Z459,Z459⟩,⟨(R u6 Z1067 6),Z3952,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1733,(R Z2404 u48 48)⟩,⟨⟨(R Z601 u5 5),Z3545,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1234 57),Z4025,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1874 u5 5),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u112 Z781 112),Z3712,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1407,(R Z4099 u32 32),Z1407,Z1407⟩,(R u112 Z2039 112),Z2771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2783,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z798 1),Z3719,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1412,Z4106,Z1412,Z1412⟩,Z2049⟩,⟨⟨(R u7 Z292 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z949,Z3875,Z949,Z949⟩,Z1562,(R u112 Z2266 112)⟩,⟨⟨Z469,Z3352,Z469,Z469⟩,⟨(R u6 Z1076 6),Z3957,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1744,(R u112 Z2415 112)⟩,⟨⟨Z613,Z3563,Z613,Z613⟩,⟨Z1272,Z4030,Z1272,Z1272⟩,Z1881,(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u63 Z2808 63),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z854,Z3767,Z854,Z854⟩,⟨Z1429,Z4126,Z1429,Z1429⟩,Z2135⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u125 (R u121 Z3149 121) 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z977 u52 52),Z3905,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u128 Z1626 128),(R Z2301 u61 61)⟩,⟨⟨Z504,Z3410,Z504,Z504⟩,⟨(R u7 Z1118 7),Z3975,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1777,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z653 6),Z3589,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1316 u89 89),Z4049,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u6 Z1920 6),Z2689⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2836,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z886,Z3805,Z886,Z886⟩,⟨Z1486,Z4153,Z1486,Z1486⟩,Z2181⟩,⟨⟨(R u1 Z382 1),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1001,Z3921,Z1001,Z1001⟩,Z1661,(R Z2351 u48 48)⟩,⟨⟨(R Z549 u44 44),Z3445,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u71 Z1155 71),Z3993,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1821 u44 44),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u7 Z695 7),Z3627,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1348 u59 59),Z4067,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1958,Z2707⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z2882 u52 52),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z919,Z3837,Z919,Z919⟩,Z1519,(R u112 Z2250 112)⟩,⟨⟨Z437,Z3317,Z437,Z437⟩,⟨Z1043,Z3941,Z1043,Z1043⟩,Z1715,Z2372⟩,⟨⟨Z574,Z3505,Z574,Z574⟩,⟨Z1210,Z4011,Z1210,Z1210⟩,Z1847,Z2610⟩,⟨⟨(R u71 Z732 71),Z3665,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1389,Z4086,Z1389,Z1389⟩,(R u71 Z2000 71),Z2758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2790,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z806 1),Z3733,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1416,Z4110,Z1416,Z1416⟩,(R u57 Z2070 57)⟩,⟨⟨(R u7 Z296 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z953,Z3879,Z953,Z953⟩,Z1571,Z2273⟩,⟨⟨Z477,Z3373,Z477,Z477⟩,⟨(R u70 Z1089 70),Z3961,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1749,(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨(R Z628 u69 69),Z3569,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1280,(R Z4035 u32 32),Z1280,Z1280⟩,Z1889,Z2677⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u63 Z2814 63),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z863,Z3776,Z863,Z863⟩,⟨Z1439,Z4130,Z1439,Z1439⟩,(R Z2142 u58 58)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3178,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z981,Z3909,Z981,Z981⟩,(R u128 Z1632 128),(R u125 Z2312 125)⟩,⟨⟨Z512,Z3417,Z512,Z512⟩,⟨(R u7 Z1126 7),Z3981,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1784,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z667 70),Z3596,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4053,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1925 6),Z2693⟩⟩,⟨⟨⟨Z161,Z2845,Z161,Z161⟩,⟨Z896,Z3823,Z896,Z896⟩,⟨Z1491,Z4158,Z1491,Z1491⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u65 Z396 65),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1013,Z3927,Z1013,Z1013⟩,(R (R Z1687 u105 105) u113 113),(R u112 Z2356 112)⟩,⟨⟨(R Z553 u44 44),Z3470,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1170,Z3997,Z1170,Z1170⟩,(R (R Z1825 u44 44) u52 52),Z2579⟩,⟨⟨(R u7 Z703 7),Z3641,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4072,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1973 7),(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u128 Z2887 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z926,Z3854,Z926,Z926⟩,Z1529,(R u112 Z2254 112)⟩,⟨⟨Z446,Z3321,Z446,Z446⟩,⟨(R Z1054 u69 69),Z3945,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1721,Z2393⟩,⟨⟨Z578,Z3514,Z578,Z578⟩,⟨(R u57 Z1220 57),Z4017,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1851,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z766,Z3684,Z766,Z766⟩,⟨(R Z1396 u32 32),(R Z4091 u32 32),(R Z1396 u32 32),(R Z1396 u32 32)⟩,Z2005,Z2762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2797,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z814,Z3743,Z814,Z814⟩,⟨Z1420,Z4116,Z1420,Z1420⟩,(R u57 Z2078 57)⟩,⟨⟨(R u71 Z302 71),(R u128 Z3096 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z959,Z3897,Z959,Z959⟩,(R Z1584 u127 127),Z2280⟩,⟨⟨Z484,Z3380,Z484,Z484⟩,⟨(R u70 Z1097 70),Z3967,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1760,(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨(R u6 Z638 6),Z3575,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1291 u58 58),Z4039,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1901 u69 69),Z2681⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2819,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z872,Z3783,Z872,Z872⟩,⟨(R Z1452 u61 61),Z4136,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2161⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3183 u58 58) u61 61),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z986,(R Z3913 u32 32),Z986,Z986⟩,(R u1 Z1644 1),Z2329⟩,⟨⟨Z521,Z3427,Z521,Z521⟩,⟨(R u71 Z1139 71),Z3985,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1795,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z674 70),Z3603,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1328,Z4058,Z1328,Z1328⟩,(R u70 Z1940 70),Z2697⟩⟩,⟨⟨⟨Z187,(R Z2857 u127 127),Z187,Z187⟩,⟨Z900,Z3827,Z900,Z900⟩,⟨(R Z1505 u32 32),Z4163,(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R Z2196 u59 59)⟩,⟨⟨Z421,(R u128 (R u112 Z3304 112) 128),Z421,Z421⟩,⟨(R Z1027 u5 5),Z3931,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1696,Z2360⟩,⟨⟨Z557,Z3486,Z557,Z557⟩,⟨(R Z1189 u32 32),Z4003,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1830,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z717 71),Z3651,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4077 u32 32),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1978 7),(R u125 Z2735 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u128 Z2899 128),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z933,Z3861,Z933,Z933⟩,Z1534,Z2258⟩,⟨⟨Z453,Z3328,Z453,Z453⟩,⟨(R u6 Z1060 6),Z3949,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1727,(R u63 Z2398 63)⟩,⟨⟨Z590,Z3521,Z590,Z590⟩,⟨(R u57 Z1229 57),Z4021,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1860,Z2627⟩,⟨⟨(R u112 Z775 112),Z3707,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1404,(R Z4096 u32 32),Z1404,Z1404⟩,(R Z2033 u48 48),Z2767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2804,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3754,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1424,Z4120,Z1424,Z1424⟩,Z2117⟩,⟨⟨(R u71 Z310 71),(R u125 (R u121 Z3136 121) 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z973 u52 52),Z3901,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u128 Z1617 128),Z2289⟩,⟨⟨Z496,Z3386,Z496,Z496⟩,⟨(R u70 Z1103 70),Z3971,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1772,(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨(R u6 Z647 6),Z3581,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1295 u58 58),Z4044,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1912 6),Z2685⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u63 Z2824 63),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z878,Z3789,Z878,Z878⟩,⟨(R u125 Z1469 125),Z4148,(R u125 Z1469 125),(R u125 Z1469 125)⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u1 Z373 1),(R u125 Z3193 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z996,Z3917,Z996,Z996⟩,(R u1 Z1653 1),Z2337⟩,⟨⟨Z526,Z3437,Z526,Z526⟩,⟨(R u71 Z1148 71),(R Z3989 u32 32),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1803,Z2548⟩,⟨⟨Z682,Z3610,Z682,Z682⟩,⟨(R Z1344 u59 59),Z4063,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1949 70),Z2701⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2869,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z907,Z3831,Z907,Z907⟩,Z1511,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z428,(R u128 Z3308 128),Z428,Z428⟩,⟨Z1035,Z3935,Z1035,Z1035⟩,Z1704,(R u112 Z2367 112)⟩,⟨⟨Z562,Z3495,Z562,Z562⟩,⟨Z1200,Z4007,Z1200,Z1200⟩,Z1841,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z726 71),Z3658,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1379,Z4081,Z1379,Z1379⟩,(R u71 Z1993 71),Z2754⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2908,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z942,Z3866,Z942,Z942⟩,(R u63 Z1552 63),(R u112 Z2262 112)⟩,⟨⟨Z460,Z3337,Z460,Z460⟩,⟨(R u6 Z1069 6),(R Z3953 u32 32),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1736,(R u112 Z2409 112)⟩,⟨⟨(R Z602 u5 5),Z3546,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1235 57),Z4026,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1875 u5 5),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u112 Z784 112),Z3713,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨Z1408,(R Z4100 u32 32),Z1408,Z1408⟩,(R u112 Z2042 112),Z2776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2784,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z800 1),Z3721,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1413,Z4107,Z1413,Z1413⟩,(R u112 Z2054 112)⟩,⟨⟨(R u7 Z293 7),Z3052,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z950,Z3876,Z950,Z950⟩,Z1563,(R u112 Z2267 112)⟩,⟨⟨Z472,Z3353,Z472,Z472⟩,⟨(R u6 Z1077 6),Z3958,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1745,Z2419⟩,⟨⟨Z618,Z3564,Z618,Z618⟩,⟨Z1274,Z4032,Z1274,Z1274⟩,Z1883,Z2674⟩⟩,⟨⟨⟨Z35,(R u63 Z2811 63),Z35,Z35⟩,⟨Z856,Z3769,Z856,Z856⟩,⟨Z1430,Z4127,Z1430,Z1430⟩,(R (R Z2138 u44 44) u58 58)⟩,⟨⟨Z315,(R u125 (R u121 Z3150 121) 125),Z315,Z315⟩,⟨Z978,Z3906,Z978,Z978⟩,(R u128 Z1628 128),(R Z2302 u61 61)⟩,⟨⟨Z506,Z3412,Z506,Z506⟩,⟨(R u7 Z1120 7),Z3976,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1778,(R u57 Z2493 57)⟩,⟨⟨Z656,Z3591,Z656,Z656⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4050 u32 32),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1921 6),Z2690⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2838,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z889,Z3806,Z889,Z889⟩,⟨Z1487,Z4154,Z1487,Z1487⟩,Z2183⟩,⟨⟨(R u1 Z383 1),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1002,Z3922,Z1002,Z1002⟩,(R u65 Z1670 65),(R Z2352 u48 48)⟩,⟨⟨(R Z550 u44 44),Z3446,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u71 Z1156 71),Z3994,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1822 u52 52),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u7 Z697 7),Z3632,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1354,Z4068,Z1354,Z1354⟩,(R u7 Z1965 7),Z2713⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z2883 u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z921,Z3839,Z921,Z921⟩,Z1520,Z2251⟩,⟨⟨Z440,Z3318,Z440,Z440⟩,⟨Z1048,Z3942,Z1048,Z1048⟩,Z1716,Z2374⟩,⟨⟨Z575,Z3509,Z575,Z575⟩,⟨Z1212,Z4012,Z1212,Z1212⟩,Z1848,Z2613⟩,⟨⟨Z735,Z3668,Z735,Z735⟩,⟨Z1390,Z4087,Z1390,Z1390⟩,(R u71 Z2002 71),Z2759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2791,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z808 1),Z3735,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1417,Z4111,Z1417,Z1417⟩,(R u57 Z2072 57)⟩,⟨⟨(R u7 Z297 7),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z954,Z3881,Z954,Z954⟩,Z1572,Z2276⟩,⟨⟨Z478,Z3375,Z478,Z478⟩,⟨(R u70 Z1091 70),Z3962,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1751,(R u112 Z2465 112)⟩,⟨⟨(R Z630 u69 69),Z3570,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1281,Z4036,Z1281,Z1281⟩,Z1890,Z2678⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u63 Z2815 63),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z866,Z3778,Z866,Z866⟩,⟨Z1440,Z4133,Z1440,Z1440⟩,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z983,Z3910,Z983,Z983⟩,(R u128 Z1633 128),(R u125 Z2316 125)⟩,⟨⟨Z513,Z3422,Z513,Z513⟩,⟨(R u7 Z1127 7),Z3982,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1786,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z668 70),Z3598,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1321 u122 122),Z4054,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1926,Z2694⟩⟩,⟨⟨⟨Z162,(R Z2853 u127 127),Z162,Z162⟩,⟨Z897,Z3824,Z897,Z897⟩,⟨Z1499,Z4159,Z1499,Z1499⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u65 Z399 65),(R u128 Z3301 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1019,Z3928,Z1019,Z1019⟩,Z1693,(R u112 Z2357 112)⟩,⟨⟨Z554,Z3472,Z554,Z554⟩,⟨Z1176,Z3998,Z1176,Z1176⟩,Z1826,Z2580⟩,⟨⟨(R u7 Z704 7),Z3642,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4073,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1974 7),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u128 Z2890 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z928,Z3858,Z928,Z928⟩,Z1530,(R u112 Z2255 112)⟩,⟨⟨Z448,Z3323,Z448,Z448⟩,⟨(R Z1055 u69 69),Z3946,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1722,(R u63 Z2394 63)⟩,⟨⟨Z579,Z3515,Z579,Z579⟩,⟨(R u57 Z1223 57),Z4018,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1852,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u112 Z769 112),Z3689,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨(R Z1400 u32 32),(R Z4092 u32 32),(R Z1400 u32 32),(R Z1400 u32 32)⟩,Z2011,Z2764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2800,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z821 65),Z3746,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1421,Z4117,Z1421,Z1421⟩,(R u57 Z2080 57)⟩,⟨⟨(R u71 Z303 71),(R u128 Z3097 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z962,Z3898,Z962,Z962⟩,(R Z1586 u127 127),Z2281⟩,⟨⟨Z490,Z3382,Z490,Z490⟩,⟨(R u70 Z1099 70),Z3968,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1763,(R u112 Z2472 112)⟩,⟨⟨(R u6 Z641 6),Z3577,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1292 u58 58),Z4041,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1902 u69 69),Z2682⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u63 Z2820 63),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z873,Z3784,Z873,Z873⟩,⟨(R Z1453 u61 61),Z4137,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u128 (R u125 Z3186 125) 128),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z987,(R Z3914 u32 32),Z987,Z987⟩,(R u1 Z1647 1),Z2334⟩,⟨⟨Z522,Z3433,Z522,Z522⟩,⟨(R u71 Z1142 71),Z3986,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1798,Z2511⟩,⟨⟨(R u70 Z676 70),Z3606,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1333,Z4059,Z1333,Z1333⟩,(R u70 Z1941 70),Z2698⟩⟩,⟨⟨⟨Z188,Z2859,Z188,Z188⟩,⟨Z902,Z3828,Z902,Z902⟩,⟨Z1508,Z4165,Z1508,Z1508⟩,Z2205⟩,⟨⟨Z424,(R u128 Z3305 128),Z424,Z424⟩,⟨Z1031,Z3932,Z1031,Z1031⟩,Z1698,Z2361⟩,⟨⟨Z559,Z3488,Z559,Z559⟩,⟨Z1191,Z4004,Z1191,Z1191⟩,Z1831,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z720 71),Z3653,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1375,Z4078,Z1375,Z1375⟩,Z1979,Z2742⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 Z2900 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z935,Z3862,Z935,Z935⟩,(R u63 Z1547 63),Z2259⟩,⟨⟨Z454,Z3331,Z454,Z454⟩,⟨(R u6 Z1063 6),Z3950,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1730,(R u63 Z2399 63)⟩,⟨⟨Z596,Z3522,Z596,Z596⟩,⟨(R u57 Z1231 57),Z4022,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1863,Z2630⟩,⟨⟨Z777,Z3708,Z777,Z777⟩,⟨Z1405,(R Z4097 u32 32),Z1405,Z1405⟩,(R Z2035 u48 48),Z2768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2805,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z845,Z3756,Z845,Z845⟩,⟨Z1426,Z4121,Z1426,Z1426⟩,Z2122⟩,⟨⟨(R u71 Z311 71),(R u125 (R u121 Z3137 121) 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z974 u52 52),Z3902,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u128 Z1620 128),(R Z2297 u61 61)⟩,⟨⟨Z500,Z3388,Z500,Z500⟩,⟨Z1105,Z3972,Z1105,Z1105⟩,Z1773,(R u128 (R u112 Z2478 112) 128)⟩,⟨⟨(R u6 Z648 6),Z3582,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1306,Z4045,Z1306,Z1306⟩,(R u6 Z1914 6),Z2686⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2829,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z880,Z3791,Z880,Z880⟩,⟨(R u125 Z1470 125),Z4149,(R u125 Z1470 125),(R u125 Z1470 125)⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u1 Z376 1),(R u128 Z3199 128),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z998,Z3918,Z998,Z998⟩,(R u1 Z1655 1),Z2339⟩,⟨⟨Z527,Z3439,Z527,Z527⟩,⟨(R u71 Z1150 71),(R Z3990 u32 32),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1806,Z2551⟩,⟨⟨Z686,Z3611,Z686,Z686⟩,⟨(R Z1345 u59 59),(R Z4064 u32 32),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1950 70),Z2703⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2875,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z911,Z3832,Z911,Z911⟩,Z1512,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z431,(R u128 (R u112 Z3309 112) 128),Z431,Z431⟩,⟨Z1037,Z3936,Z1037,Z1037⟩,Z1705,(R u112 Z2368 112)⟩,⟨⟨Z563,Z3498,Z563,Z563⟩,⟨Z1202,Z4008,Z1202,Z1202⟩,Z1844,Z2594⟩,⟨⟨(R u71 Z727 71),Z3660,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1383,Z4083,Z1383,Z1383⟩,(R u71 Z1994 71),Z2755⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u57 Z2926 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z945,Z3868,Z945,Z945⟩,(R u63 Z1553 63),Z2263⟩,⟨⟨Z463,Z3339,Z463,Z463⟩,⟨(R u6 Z1071 6),(R Z3954 u32 32),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1741,(R u112 Z2410 112)⟩,⟨⟨Z607,Z3547,Z607,Z607⟩,⟨Z1237,Z4027,Z1237,Z1237⟩,(R Z1876 u5 5),(R Z2643 u113 113)⟩,⟨⟨Z786,Z3715,Z786,Z786⟩,⟨Z1409,Z4102,Z1409,Z1409⟩,Z2043,Z2778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2785,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z802 1),Z3722,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1414,Z4108,Z1414,Z1414⟩,Z2060⟩,⟨⟨(R u7 Z294 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z951,Z3877,Z951,Z951⟩,Z1565,(R u112 Z2268 112)⟩,⟨⟨Z473,Z3357,Z473,Z473⟩,⟨Z1084,Z3959,Z1084,Z1084⟩,Z1746,Z2421⟩,⟨⟨Z619,Z3566,Z619,Z619⟩,⟨Z1275,Z4033,Z1275,Z1275⟩,Z1884,Z2675⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2812,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z858,Z3773,Z858,Z858⟩,⟨Z1431,Z4128,Z1431,Z1431⟩,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R u125 Z3155 125) u127 127),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z979,Z3907,Z979,Z979⟩,(R u128 Z1629 128),(R u125 Z2305 125)⟩,⟨⟨Z507,Z3413,Z507,Z507⟩,⟨(R u7 Z1122 7),Z3979,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1780,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z661 70),Z3593,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4051,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1923 6),Z2691⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2839,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z892,Z3816,Z892,Z892⟩,⟨Z1488,Z4155,Z1488,Z1488⟩,Z2185⟩,⟨⟨(R u1 Z386 1),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1003,Z3925,Z1003,Z1003⟩,(R u65 Z1673 65),(R Z2353 u48 48)⟩,⟨⟨(R Z551 u44 44),Z3456,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1158,Z3995,Z1158,Z1158⟩,(R (R Z1823 u44 44) u52 52),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z700 7),Z3633,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1356,Z4070,Z1356,Z1356⟩,(R u7 Z1967 7),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z2884 u52 52) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z924,Z3840,Z924,Z924⟩,Z1525,Z2252⟩,⟨⟨Z442,Z3319,Z442,Z442⟩,⟨(R Z1051 u69 69),Z3943,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1718,Z2380⟩,⟨⟨Z576,Z3510,Z576,Z576⟩,⟨Z1213,Z4015,Z1213,Z1213⟩,Z1849,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z739,Z3670,Z739,Z739⟩,⟨Z1391,Z4088,Z1391,Z1391⟩,(R u71 Z2003 71),Z2760⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2792,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z809 1),Z3737,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1418,Z4113,Z1418,Z1418⟩,(R u57 Z2074 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z956,Z3895,Z956,Z956⟩,(R Z1582 u127 127),Z2277⟩,⟨⟨Z480,Z3376,Z480,Z480⟩,⟨(R u70 Z1093 70),Z3965,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1752,(R u128 (R u112 Z2467 112) 128)⟩,⟨⟨Z633,Z3572,Z633,Z633⟩,⟨Z1283,Z4037,Z1283,Z1283⟩,Z1895,Z2679⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u63 Z2817 63),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z868,Z3780,Z868,Z868⟩,⟨(R Z1450 u61 61),Z4134,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2154⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z984,Z3911,Z984,Z984⟩,Z1634,(R u125 Z2318 125)⟩,⟨⟨Z516,Z3424,Z516,Z516⟩,⟨(R u7 Z1129 7),Z3983,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1789,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z670 70),Z3599,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1322,Z4056,Z1322,Z1322⟩,(R u70 Z1935 70),Z2695⟩⟩,⟨⟨⟨Z163,(R Z2854 u127 127),Z163,Z163⟩,⟨Z898,Z3825,Z898,Z898⟩,⟨Z1500,Z4160,Z1500,Z1500⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u65 Z405 65),(R u128 (R u112 Z3302 112) 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1022,Z3929,Z1022,Z1022⟩,Z1694,(R u112 Z2358 112)⟩,⟨⟨Z555,Z3479,Z555,Z555⟩,⟨(R Z1184 u32 32),Z4001,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1827,Z2583⟩,⟨⟨(R u7 Z706 7),Z3644,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4074,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1976 7),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u128 Z2893 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z929,Z3859,Z929,Z929⟩,Z1531,(R u112 Z2256 112)⟩,⟨⟨Z450,Z3325,Z450,Z450⟩,⟨(R Z1056 u69 69),Z3947,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1724,Z2395⟩,⟨⟨Z580,Z3517,Z580,Z580⟩,⟨(R u57 Z1225 57),(R Z4019 u32 32),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1854,(R Z2620 u59 59)⟩,⟨⟨Z771,Z3690,Z771,Z771⟩,⟨Z1402,(R Z4093 u32 32),Z1402,Z1402⟩,Z2017,Z2765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2801,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z824 65),Z3749,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1422,Z4118,Z1422,Z1422⟩,(R u57 Z2081 57)⟩,⟨⟨(R u71 Z308 71),Z3098,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z963,Z3899,Z963,Z963⟩,Z1614,Z2283⟩,⟨⟨Z493,Z3384,Z493,Z493⟩,⟨(R u70 Z1100 70),Z3969,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1768,(R u128 (R u112 Z2473 112) 128)⟩,⟨⟨(R u6 Z642 6),Z3578,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1293 u58 58),Z4042,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1903 u69 69),Z2683⟩⟩,⟨⟨⟨Z88,(R u63 Z2821 63),Z88,Z88⟩,⟨Z875,Z3786,Z875,Z875⟩,⟨(R Z1454 u61 61),Z4138,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R Z2165 u105 105)⟩,⟨⟨Z368,(R u128 (R u125 Z3188 125) 128),Z368,Z368⟩,⟨Z990,Z3915,Z990,Z990⟩,(R u1 Z1649 1),Z2335⟩,⟨⟨Z524,Z3434,Z524,Z524⟩,⟨(R u71 Z1144 71),Z3987,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1799,Z2541⟩,⟨⟨(R u70 Z677 70),Z3608,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1334,Z4060,Z1334,Z1334⟩,(R u70 Z1944 70),Z2699⟩⟩,⟨⟨⟨Z189,Z2862,Z189,Z189⟩,⟨Z903,Z3829,Z903,Z903⟩,Z1509,Z2214⟩,⟨⟨Z425,(R u128 (R u112 Z3306 112) 128),Z425,Z425⟩,⟨Z1032,Z3933,Z1032,Z1032⟩,Z1699,Z2362⟩,⟨⟨Z560,Z3489,Z560,Z560⟩,⟨Z1194,Z4005,Z1194,Z1194⟩,Z1837,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z721 71),Z3654,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1377,Z4079,Z1377,Z1377⟩,(R u71 Z1988 71),(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 Z2902 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z937,Z3863,Z937,Z937⟩,(R u63 Z1549 63),(R u112 Z2260 112)⟩,⟨⟨Z457,Z3333,Z457,Z457⟩,⟨(R u6 Z1065 6),Z3951,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1731,(R u63 Z2401 63)⟩,⟨⟨Z599,Z3524,Z599,Z599⟩,⟨(R u57 Z1232 57),Z4023,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1869,Z2639⟩,⟨⟨(R u112 Z778 112),Z3710,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1406,(R Z4098 u32 32),Z1406,Z1406⟩,Z2038,Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2806,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z847,Z3757,Z847,Z847⟩,⟨Z1427,Z4123,Z1427,Z1427⟩,Z2124⟩,⟨⟨(R u71 Z312 71),(R u125 (R u121 Z3138 121) 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z975 u52 52),Z3903,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u128 Z1623 128),(R Z2299 u61 61)⟩,⟨⟨Z501,Z3390,Z501,Z501⟩,⟨Z1110,Z3973,Z1110,Z1110⟩,Z1774,(R u128 (R u112 Z2480 112) 128)⟩,⟨⟨(R u6 Z650 6),Z3583,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1309,Z4046,Z1309,Z1309⟩,(R u6 Z1915 6),Z2687⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2833,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,Z3801,Z882,Z882⟩,⟨(R Z1475 u89 89),Z4150,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R Z2169 u122 122)⟩,⟨⟨(R u1 Z377 1),(R u63 Z3231 63),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z999,Z3919,Z999,Z999⟩,(R u1 Z1656 1),Z2346⟩,⟨⟨Z529,Z3441,Z529,Z529⟩,⟨(R u71 Z1152 71),Z3991,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1812,Z2560⟩,⟨⟨(R u7 Z691 7),Z3613,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1346 u59 59),Z4065,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1951 70),Z2704⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z2880 u52 52) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z913,Z3833,Z913,Z913⟩,Z1513,(R Z2221 u123 123)⟩,⟨⟨Z433,(R u128 (R u112 Z3310 112) 128),Z433,Z433⟩,⟨Z1039,Z3939,Z1039,Z1039⟩,Z1707,(R u112 Z2369 112)⟩,⟨⟨Z568,Z3500,Z568,Z568⟩,⟨Z1204,Z4009,Z1204,Z1204⟩,Z1845,Z2606⟩,⟨⟨(R u71 Z729 71),Z3661,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1384,Z4084,Z1384,Z1384⟩,(R u71 Z1997 71),Z2756⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u57 Z2927 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z947,Z3873,Z947,Z947⟩,(R Z1555 u32 32),Z2264⟩,⟨⟨Z466,Z3341,Z466,Z466⟩,⟨(R u6 Z1073 6),Z3955,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1742,(R u112 Z2412 112)⟩,⟨⟨Z610,Z3550,Z610,Z610⟩,⟨Z1269,Z4028,Z1269,Z1269⟩,Z1879,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z792,Z3716,Z792,Z792⟩,⟨Z1410,Z4103,Z1410,Z1410⟩,(R u112 Z2045 112),Z2780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474028 ok2474028)
