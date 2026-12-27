import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2434321 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1785946) (lf 286739) (lf 286739)) (lf 129204361732267) (lf 5302198343) (lf 15369535652)) (node (lf 99516339658901) (lf 864788446912544936) (lf 1695823) (lf 7584211023)) (node (lf 10805813403) (lf 279255615845777434) (lf 120960776315028) (lf 3195149)) (node (lf 11208532131) (lf 35738221944865) (lf 123709890928797) (lf 3195245))) (node (node (lf 13423149193) (lf 4094009381) (lf 119310502125765) (lf 7584161893)) (node (lf 13745439023113) (lf 252230719546621972) (lf 16040714439) (lf 7583965233)) (node (lf 2080595991) (lf 68723570860085) (lf 123159866572952) (lf 3162391)) (node (lf 125905424130211) (lf 141300197728417) (lf 123710025195679) (lf 119856968712216))) (node (node (lf 1204243) (lf 7449468967) (lf 58829979623499) (lf 1925227)) (node (lf 7969822186296669536392) (lf 1368215) (lf 132505178595529) (lf 679987)) (node (lf 8191210140627843104918) (lf 103916399665325) (lf 122060489179290) (lf 3227943)) (node (lf 11342766243) (lf 13356277955) (lf 123710025179297) (lf 105565196386356))) (node (node (lf 46730922074131) (lf 35737416605737) (lf 1053955576194228418) (lf 7181475917)) (node (lf 102815008776339) (lf 12416622745) (lf 6107586627) (lf 141304157569248)) (node (lf 106113677893785) (lf 9298010295745849426076) (lf 68725718556749) (lf 3178821)) (node (lf 128105521160357) (lf 125907571876035) (lf 6778806339) (lf 1572928)))) (node (node (node (node (lf 1335443) (lf 1835104) (lf 1335443) (lf 1335443)) (lf 102816082649251) (lf 5302181955) (lf 60480119652390)) (node (lf 810733705035423890) (lf 3557187619) (lf 7449747535) (lf 13503521126143666798638)) (node (lf 10805813397) (lf 104466222637226) (lf 6375923735) (lf 3326221)) (node (lf 1351717) (lf 292768064398032928) (lf 139103053717661) (lf 3211631))) (node (node (lf 1417373) (lf 11611234469) (lf 119311039013061) (lf 7584161865)) (node (lf 252215324504653832) (lf 103915996881045) (lf 53331750412365) (lf 132507192074417)) (node (lf 6375596055) (lf 35738221977629) (lf 423388948615282714) (lf 3162395)) (node (lf 99517413531813) (lf 9445602264933595545760) (lf 53332690051153) (lf 131951596797976))) (node (node (lf 5570207763) (lf 12819243183) (lf 12175328513094859710530) (lf 495454789460115498)) (node (lf 32437673631771) (lf 35737953542169) (lf 132506252353741) (lf 8389361724)) (node (lf 53328528793625) (lf 139100906021021) (lf 68725987057755) (lf 3244331)) (node (lf 1384489) (lf 46734143692867) (lf 141302345474257) (lf 138550545711156))) (node (node (lf 29139004497941) (lf 11216124826914795126824) (lf 6241787981) (lf 8389533797)) (node (lf 837756402579759250) (lf 106115288703145) (lf 51132995624981) (lf 3162371)) (node (lf 1008894837821505688) (lf 35738356244511) (lf 105181121517887267174711324) (lf 3244363)) (node (lf 8560118005452542083208) (lf 117111747322053) (lf 811043) (lf 131954818023496)))) (node (node (node (node (lf 1122313) (lf 1867876) (lf 1122313) (lf 1122313)) (lf 837765199746654370) (lf 13826064583) (lf 1908841)) (node (lf 1677910035) (lf 11289668610479358230546) (lf 7449862223) (lf 131957436268718)) (node (lf 14832345237) (lf 104466155389082) (lf 6308806678) (lf 3260687)) (node (lf 29140078370853) (lf 141300197744829) (lf 53332690034767) (lf 3252619))) (node (node (lf 385055) (lf 12684992677) (lf 128107668971721) (lf 132506789388489)) (node (lf 119307280507029) (lf 103366241058964) (lf 62127843418185) (lf 1153054011731804368)) (node (lf 12819112095) (lf 68723570810925) (lf 122610379350171) (lf 3178785)) (node (lf 810742502202319010) (lf 1597507) (lf 53332622934048) (lf 102265856147496))) (node (node (lf 3422773267) (lf 16040452267) (lf 129206509478091) (lf 130857655943338)) (node (lf 10404224882845128286226) (lf 3825639449) (lf 1080987069898653896) (lf 140754468700348)) (node (lf 53330676293661) (lf 139101174472877) (lf 51133398294557) (lf 3244337)) (node (lf 3837174995301750325284) (lf 46734412161093) (lf 9445746397716005191888) (lf 123157785346106))) (node (node (lf 10182836931263069331474) (lf 132503030849709) (lf 761933) (lf 8389533741)) (node (lf 6241361947) (lf 864792845361676440) (lf 50583239802900) (lf 3227907)) (node (lf 2617548835) (lf 106115691405487) (lf 123709890977949) (lf 3244369)) (node (lf 58827831877675) (lf 954875284611965122) (lf 6778806341) (lf 123159530176596)))) (node (node (node (node (lf 145140367032329) (lf 138554572243056) (lf 145140367032329) (lf 145140367032329)) (lf 1417261) (lf 468418346611163204) (lf 925801)) (node (lf 10671562903) (lf 29140480991253) (lf 16040730831) (lf 7584211025)) (node (lf 2214846491) (lf 35738222026781) (lf 123709622395033) (lf 3195157)) (node (lf 10773132750418941878306) (lf 106115557171361) (lf 6376087631) (lf 102264782405656))) (node (node (lf 1433759) (lf 7449485359) (lf 8560262138234951729288) (lf 131957033566408)) (node (lf 119309428007061) (lf 1515687) (lf 12396716465226540220488) (lf 9445818464106941382832)) (node (lf 14966579355) (lf 106115557187765) (lf 999920078253801626) (lf 3227941)) (node (lf 3154452519) (lf 6644342851) (lf 123710025212113) (lf 128654135607336))) (node (node (lf 10403111059) (lf 8781505959783715651750) (lf 120410416439491) (lf 8389533803)) (node (lf 120407194837147) (lf 3825541145) (lf 5704933395) (lf 141304224686305)) (node (lf 106113677910173) (lf 7084401006900703232156) (lf 68725987057749) (lf 3277117)) (node (lf 92919941079177) (lf 11953940561512800755778) (lf 9445746397715736690848) (lf 125357211287616))) (node (node (lf 117108257235091) (lf 106114751766697) (lf 14027432133) (lf 13429788193594112835628)) (node (lf 4093878293) (lf 279256166205636650) (lf 119311307415701) (lf 3178761)) (node (lf 2886000675) (lf 12819325103) (lf 139103053766861) (lf 3162463)) (node (lf 10994736874783114616866) (lf 1026937276964864197) (lf 128108474179749) (lf 138552693194836))))) (node (node (node (node (node (lf 548883) (lf 125359358771296) (lf 548883) (lf 548883)) (lf 102815948431523) (lf 5302198343) (lf 127558718357668)) (node (lf 117108525703317) (lf 1080961229026328744) (lf 5436465227) (lf 7584210991)) (node (lf 10537361557) (lf 105016045559963) (lf 118761551593620) (lf 3244301)) (node (lf 11476967587) (lf 292768064666533936) (lf 139103322218701) (lf 3309933))) (node (node (lf 368669) (lf 368677) (lf 128106595147973) (lf 7047258185)) (node (lf 18143619768329) (lf 270245118056103956) (lf 16040845519) (lf 508967238012370992)) (node (lf 4228112411) (lf 68723570860077) (lf 1794139) (lf 3211543)) (node (lf 99517413499043) (lf 141300197630113) (lf 123160269275294) (lf 123155503644696))) (node (node (lf 1543675923) (lf 7449600047) (lf 58829979639883) (lf 7449960491)) (node (lf 7969822190145161576584) (lf 104465954029718) (lf 132506252353743) (lf 6577340466)) (node (lf 1318945) (lf 103916399665309) (lf 1810525) (lf 3309863)) (node (lf 11745435815) (lf 13624713411) (lf 123710025113761) (lf 125356405981236))) (node (node (lf 29139004465171) (lf 62126769446957) (lf 1679437) (lf 7181475885)) (node (lf 120407194820755) (lf 12953526441) (lf 6107586579) (lf 141304157569216)) (node (lf 123708011454621) (lf 9298023808193998979228) (lf 68725718556701) (lf 3227973)) (node (lf 128105521225897) (lf 117111747289283) (lf 6778806307) (lf 116561655005256)))) (node (node (node (node (lf 1597587) (lf 128658162139236) (lf 1597587) (lf 1597587)) (lf 129204361715875) (lf 581699) (lf 57181181886502)) (node (lf 954848893111279762) (lf 3557187603) (lf 6375989323) (lf 132507192090831)) (node (lf 12684894365) (lf 104466222637210) (lf 6308905030) (lf 3162383)) (node (lf 29139809902627) (lf 292766964886405152) (lf 9298167940976408625308) (lf 3285391))) (node (node (lf 1679517) (lf 12684992683) (lf 128107132035269) (lf 7584161833)) (node (lf 252219172996694024) (lf 103366442524836) (lf 62127843434569) (lf 141303419314385)) (node (lf 6375858207) (lf 68723839311925) (lf 414381199000682522) (lf 3195163)) (node (lf 125905692598437) (lf 9445602264933595480224) (lf 53332690051105) (lf 138548666662936))) (node (node (lf 1812127763) (lf 16040468655) (lf 12175328519692063703115) (lf 131407411765419)) (node (lf 50031738724379) (lf 4362543157) (lf 132506252353737) (lf 141304224522429)) (node (lf 53330676293663) (lf 106115557138605) (lf 53332555816989) (lf 3309867)) (node (lf 26940786663433) (lf 55530236715075) (lf 123709890896033) (lf 1474612))) (node (node (lf 46731190542357) (lf 11216124835161333678124) (lf 663629) (lf 7584129101)) (node (lf 981886983952629915) (lf 106115288703129) (lf 46734814781461) (lf 3187075)) (node (lf 1008911880453079196) (lf 1432179870104240158) (lf 123709890978005) (lf 3342667)) (node (lf 8560118009301034123400) (lf 125907840344261) (lf 7181459523) (lf 138551887888456)))) (node (node (node (node (lf 40134926082057) (lf 131957099724906) (lf 40134926082057) (lf 40134926082057)) (lf 1053937981860438178) (lf 13826056386) (lf 860261)) (node (lf 2080579607) (lf 1482805) (lf 14027448523) (lf 131957436039342)) (node (lf 14832607389) (lf 1548349) (lf 123709622493385) (lf 3293455)) (node (lf 55528357437477) (lf 141300197744825) (lf 53332690034719) (lf 3187075))) (node (node (lf 647199) (lf 846773498580123812) (lf 8560262142083443769540) (lf 132506789388457)) (node (lf 101715631349909) (lf 846777897163456660) (lf 62128917192781) (lf 1153054011731804336)) (node (lf 14966595743) (lf 68723570810909) (lf 121510733373595) (lf 3244321)) (node (lf 1026915284316102818) (lf 4765294659) (lf 436900847076114464) (lf 105564391079976))) (node (node (lf 5570256915) (lf 12819226791) (lf 120410282221763) (lf 15772237994)) (node (lf 10404368998033204142098) (lf 35737953443865) (lf 696403) (lf 140754468700348)) (node (lf 53330676293657) (lf 139101174472861) (lf 68725718605901) (lf 3309873)) (node (lf 3837174995301750325256) (lf 55531042054213) (lf 8302034753247350751392) (lf 125356808634426))) (node (node (lf 10182981046451145187346) (lf 106114751783081) (lf 14027432139) (lf 8389435469)) (node (lf 2214830101) (lf 1531963) (lf 46734747664404) (lf 3260675)) (node (lf 2885984291) (lf 106115691405471) (lf 121510733455565) (lf 3342673)) (node (lf 58827831894059) (lf 1026932878649893058) (lf 6778806309) (lf 125358553464916)))) (node (node (node (node (lf 110512261243017) (lf 1966192) (lf 110512261243017) (lf 110512261243017)) (lf 3020251173) (lf 468414498119122952) (lf 860233)) (node (lf 10671546515) (lf 33538661720085) (lf 14966972619) (lf 7584210993)) (node (lf 2214846487) (lf 68723839311931) (lf 123159866671304) (lf 3227925)) (node (lf 10773348923201055662114) (lf 141300197728441) (lf 6376087583) (lf 105563317338136))) (node (node (lf 1695903) (lf 3154468903) (lf 8560262142083443769480) (lf 131957033566376)) (node (lf 6789122479188201341064) (lf 12819161239) (lf 12396716473473078771788) (lf 1153054011328954544)) (node (lf 12819095703) (lf 106115557187757) (lf 122060556427418) (lf 3309861)) (node (lf 3154436131) (lf 5570617411) (lf 141302345490653) (lf 131952670539816))) (node (node (lf 84672462880915) (lf 1450033) (lf 129207314800843) (lf 7584178253)) (node (lf 102814874558611) (lf 11511056563710483300376) (lf 745555) (lf 141304224686273)) (node (lf 106113677910169) (lf 9298023808194401697964) (lf 53332555767837) (lf 3211583)) (node (lf 128104447402149) (lf 11953940565911115702338) (lf 9445746396616225063072) (lf 128655746220096))) (node (node (lf 99516339626131) (lf 132503030833321) (lf 14832771277) (lf 13429788190295175299116)) (node (lf 6241361941) (lf 279256166205636634) (lf 121510330671253) (lf 3211529)) (node (lf 3422871587) (lf 12819325087) (lf 139103053766813) (lf 3318163)) (node (lf 10994736881380318609451) (lf 1630279) (lf 15571132612) (lf 1736788))))) (node (node (node (node (node (lf 548899) (lf 131956428636256) (lf 548899) (lf 548899)) (lf 129204227498147) (lf 598087) (lf 7449665575)) (node (lf 117110136316053) (lf 1080969475564880044) (lf 5436465223) (lf 7449960527)) (node (lf 12684861595) (lf 103916399583387) (lf 120960574849172) (lf 3260685)) (node (lf 11476983971) (lf 292768064666533920) (lf 139103322218653) (lf 3342701))) (node (node (lf 630813) (lf 499757) (lf 128107668906183) (lf 7047258153)) (node (lf 18143619751945) (lf 270246767524872212) (lf 8781650092566125297862) (lf 141303419363561)) (node (lf 6375596059) (lf 68723570860061) (lf 51133398278171) (lf 3227927)) (node (lf 125905692565667) (lf 7121298999747529801888) (lf 122610177917086) (lf 125354526933016))) (node (node (lf 1812111379) (lf 4058562945784431853606) (lf 58829979607107) (lf 7181459531)) (node (lf 7969822190145161560200) (lf 1515577) (lf 123709085556937) (lf 2072701)) (node (lf 53328528793629) (lf 139100906021045) (lf 53332555817045) (lf 3162411)) (node (lf 11745419427) (lf 111063963566275) (lf 141302345490593) (lf 128654940913716))) (node (node (lf 46731190509587) (lf 62126769446953) (lf 630859) (lf 8389484621)) (node (lf 120409073901723) (lf 12953526425) (lf 1744981) (lf 141304157438144)) (node (lf 123708011454617) (lf 1564735) (lf 105180088500219139439820828) (lf 3342661)) (node (lf 6789194545579406164104) (lf 125907840311491) (lf 876643) (lf 123158724870216)))) (node (node (node (node (lf 1597603) (lf 131956697071716) (lf 1597603) (lf 1597603)) (lf 129205167055019) (lf 647239) (lf 60480119423014)) (node (lf 954862087519248530) (lf 3959840803) (lf 6375989319) (lf 132507192090799)) (node (lf 14832378013) (lf 855787295844155546) (lf 6308904982) (lf 3211535)) (node (lf 55528088969251) (lf 106115691421873) (lf 1826911) (lf 3309935))) (node (node (lf 1679533) (lf 11879686309) (lf 128107668906181) (lf 62129453998121)) (node (lf 252219172996677640) (lf 103366442524820) (lf 62128917192783) (lf 141303419314353)) (node (lf 10805829787) (lf 68723839311917) (lf 423388398255423514) (lf 3244315)) (node (lf 125906229469349) (lf 9445602264933327044768) (lf 53332555735073) (lf 1245208))) (node (node (lf 3422740499) (lf 11745452199) (lf 113813212455107) (lf 15973834954)) (node (lf 50029859659795) (lf 31339638497305) (lf 1008921229322191048) (lf 17181941980)) (node (lf 35736342732825) (lf 106115557138589) (lf 51133398294605) (lf 3178801)) (node (lf 26940786647049) (lf 46734412128323) (lf 141302345441489) (lf 105565599039546))) (node (node (lf 46732801155093) (lf 97318524526761) (lf 6241755205) (lf 7584129069)) (node (lf 1286173) (lf 101716973658265) (lf 51132995510293) (lf 3195139)) (node (lf 1008911880453079192) (lf 1432179320012783646) (lf 123709890977997) (lf 3178833)) (node (lf 8560118009301034107016) (lf 125908377215173) (lf 7181459491) (lf 1638472)))) (node (node (node (node (lf 145138219417609) (lf 138554169589866) (lf 145138219417609) (lf 145138219417609)) (lf 1053944579064430763) (lf 1646665) (lf 7047258185)) (node (lf 1252017190694215698) (lf 31339638579221) (lf 14027448519) (lf 131407344681134)) (node (lf 8117414157133615939732) (lf 35738222026805) (lf 123709622493337) (lf 3326223)) (node (lf 55528894308389) (lf 141300197744817) (lf 6510338127) (lf 3219847))) (node (node (lf 647215) (lf 3288719399) (lf 7969930299079227113608) (lf 128108474212521)) (node (lf 119307817394325) (lf 12819308695) (lf 62128917192777) (lf 1085498367650955440)) (node (lf 10671579287) (lf 95507501207548606221221916) (lf 122610245001371) (lf 3277089)) (node (lf 1368103) (lf 5033730115) (lf 53332622835744) (lf 109962437656616))) (node (node (lf 10134659219) (lf 16040452263) (lf 129206375243971) (lf 130857655943338)) (node (lf 87421711769747) (lf 4362543145) (lf 6107603027) (lf 16980345020)) (node (lf 10625612834976808796184) (lf 139100905971885) (lf 68725718605853) (lf 3277107)) (node (lf 3837174995301750308872) (lf 55531042086981) (lf 9445746397716005191840) (lf 1523770))) (node (node (lf 86321931657363) (lf 132503030849705) (lf 13758980293) (lf 8389435437)) (node (lf 4093911069) (lf 34638710399027) (lf 50583239688212) (lf 3326211)) (node (lf 3422855203) (lf 12953575599) (lf 139103053766869) (lf 3277149)) (node (lf 58827831861283) (lf 1026937276696404162) (lf 6778560549) (lf 128657088397396)))) (node (node (node (node (lf 11275534473) (lf 2064508) (lf 11275534473) (lf 11275534473)) (lf 368683) (lf 468418346611163144) (lf 860201)) (node (lf 86871620378770) (lf 270246767524986916) (lf 16040714443) (lf 62129856716849)) (node (lf 4228128799) (lf 33539064504365) (lf 123159866671256) (lf 3277077)) (node (lf 95119098552483) (lf 106115557105825) (lf 12913153249393756454942) (lf 109961363914776))) (node (node (lf 1695919) (lf 4228243499) (lf 8560262142083443753096) (lf 128108407095464)) (node (lf 7969714099905612644488) (lf 1564839) (lf 114912858317001) (lf 811091)) (node (lf 14966579351) (lf 106115557187741) (lf 999920078253801626) (lf 3162407)) (node (lf 1324083581899038754) (lf 6644359235) (lf 123710025179345) (lf 1376296))) (node (node (lf 1220629) (lf 62125695688745) (lf 129207314768067) (lf 7584178221)) (node (lf 120407060603027) (lf 12953526453) (lf 680003) (lf 141304224555201)) (node (lf 123705863954585) (lf 9298023808194401697948) (lf 68725987057741) (lf 3309887)) (node (lf 128104984289447) (lf 112713432342723) (lf 827491) (lf 131954281152576))) (node (node (lf 117108525670547) (lf 132504104607917) (lf 14832738501) (lf 1957999)) (node (lf 6241624093) (lf 279256166205571098) (lf 120960776315076) (lf 3227913)) (node (lf 6644129827) (lf 864796144299262110) (lf 123709890928845) (lf 3342687)) (node (lf 10994736881380184383522) (lf 4899528771) (lf 15571132580) (lf 123159932829786))))) (node (node (node (node (node (lf 141841429446674) (lf 138553498501216) (lf 141841429446674) (lf 141841429446674)) (lf 129205167038635) (lf 5302181955) (lf 60480119652422)) (node (lf 117110136348821) (lf 3959857203) (lf 6376005711) (lf 7449960495)) (node (lf 14832345243) (lf 105015911211163) (lf 990910679573102740) (lf 3293453)) (node (lf 93469629776035) (lf 292768064666468384) (lf 139103053717709) (lf 3162479))) (node (node (lf 147339658756124) (lf 11879686315) (lf 119310502125705) (lf 57731139051561)) (node (lf 252219172996694036) (lf 103916265447573) (lf 1712209) (lf 132507192074449)) (node (lf 4228112407) (lf 35738221977645) (lf 423388948615282762) (lf 3277079)) (node (lf 125906229436579) (lf 9445602264933595545776) (lf 1843297) (lf 128653061865496))) (node (node (lf 3422724115) (lf 11879702699) (lf 12175256455500821782594) (lf 7181459499)) (node (lf 1269787) (lf 35737953542185) (lf 132505178579145) (lf 8389369917)) (node (lf 35736342749209) (lf 139100906021037) (lf 53332555817037) (lf 3195179)) (node (lf 95668787273890) (lf 1613893) (lf 123709890961569) (lf 131953475846196))) (node (node (lf 46732801122323) (lf 11215908654132681343016) (lf 5436448837) (lf 8389484589)) (node (lf 120409073868947) (lf 12416524441) (lf 51132995625029) (lf 141303352131776)) (node (lf 864779649745649816) (lf 35738356244527) (lf 105181121531399715726917660) (lf 3162443)) (node (lf 8560118009301034123428) (lf 125908377182403) (lf 811075) (lf 125357748158536)))) (node (node (node (node (lf 13020446866) (lf 138553766936676) (lf 13020446866) (lf 13020446866)) (lf 129205167022243) (lf 113812943986883) (lf 60479716769830)) (node (lf 1237015) (lf 3959840787) (lf 7449731143) (lf 131957436268750)) (node (lf 12684861589) (lf 103366643761306) (lf 5503500310) (lf 3244303)) (node (lf 55528894275619) (lf 106115691421857) (lf 6510338139) (lf 3342703))) (node (node (lf 13691617436) (lf 12685025453) (lf 128106595131529) (lf 7047028777)) (node (lf 88520954929301) (lf 101167217803412) (lf 53331750395977) (lf 132506789224625)) (node (lf 10805829783) (lf 68723839311901) (lf 122610379350219) (lf 3277083)) (node (lf 125906229502117) (lf 9445602263833815416992) (lf 53332622934096) (lf 98967321215016))) (node (node (lf 5570224147) (lf 12819226795) (lf 120410416455883) (lf 15973834922)) (node (lf 50031738707987) (lf 3825639465) (lf 1080978823360118984) (lf 17181941948)) (node (lf 53328528777241) (lf 139101174472885) (lf 68725718605909) (lf 3211569)) (node (lf 57727649128485) (lf 55531042021443) (lf 141302345441441) (lf 116560715481146))) (node (node (lf 46732801187861) (lf 106114751783085) (lf 630853) (lf 8389533773)) (node (lf 1946378261) (lf 106115288604825) (lf 50583239802948) (lf 3219847)) (node (lf 1335331) (lf 12953575611) (lf 139103322218715) (lf 3211601)) (node (lf 1400875) (lf 125908377247941) (lf 1876069) (lf 119860995244116)))) (node (node (node (node (lf 145140366901257) (lf 1917034) (lf 145140366901257) (lf 145140366901257)) (lf 1053944579064422562) (lf 44535120453701) (lf 7047258153)) (node (lf 10268893331) (lf 33538661834773) (lf 14966989007) (lf 1974385)) (node (lf 1302559) (lf 35738222026797) (lf 119311307448473) (lf 3178773)) (node (lf 55528894341157) (lf 141300197744801) (lf 6510338079) (lf 92369177608216))) (node (node (lf 148439304618014) (lf 4228259887) (lf 8560226109437932765320) (lf 132506789159081)) (node (lf 119307280490633) (lf 1564857) (lf 12396644407632502292552) (lf 1153054011731607728)) (node (lf 12819095707) (lf 95509714816837451367415836) (lf 122060556427466) (lf 3178789)) (node (lf 2751782947) (lf 5570601027) (lf 53332488618016) (lf 125355600674856))) (node (node (lf 10403094675) (lf 16040583343) (lf 129207314784459) (lf 7584178277)) (node (lf 102815008792731) (lf 4362543129) (lf 5704933443) (lf 140754468700348)) (node (lf 10625756950164884652056) (lf 139100905971869) (lf 53332555767885) (lf 3211577)) (node (lf 97318121824421) (lf 11953868503918762827842) (lf 9445746397716005126304) (lf 116561118134336))) (node (node (lf 99516071190675) (lf 132504104607919) (lf 14832738507) (lf 13429734147099646853164)) (node (lf 6241394717) (lf 33539064487963) (lf 121510599237829) (lf 3350935)) (node (lf 6644080675) (lf 12953575583) (lf 121510733455517) (lf 3342685)) (node (lf 10994520702001000833058) (lf 1026937276964839618) (lf 468429893160960036) (lf 131955623329876)))) (node (node (node (lf 13423018121) (lf 401453) (lf 468418346611146760) (lf 7047028777)) (node (lf 1253401) (lf 270246767524986900) (lf 14966972615) (lf 7584161873)) (node (lf 6375612447) (lf 33539064504349) (lf 119311240331416) (lf 3326229)) (node (lf 99517145063587) (lf 141300197728433) (lf 123710025195727) (lf 116558433779736))) (node (node (lf 13825851550) (lf 4228243495) (lf 1663051) (lf 131957033337000)) (node (lf 7969822190145161576596) (lf 1564823) (lf 123709085573321) (lf 811059)) (node (lf 14966841503) (lf 139101174472891) (lf 120960977551514) (lf 3211559)) (node (lf 96218610196643) (lf 3615931174303144902723) (lf 141302345490649) (lf 102266661453876))) (node (node (lf 29138736029715) (lf 62126769446959) (lf 981897982156300482) (lf 8389484645)) (node (lf 120409073885339) (lf 12416622761) (lf 679955) (lf 141303419248833)) (node (lf 123708011454623) (lf 9298023808194401632412) (lf 68725987057693) (lf 3350935)) (node (lf 128104984289445) (lf 117111478853827) (lf 7181475939) (lf 138551351017536))) (node (node (lf 117110136283283) (lf 132504104607913) (lf 990906280989769924) (lf 7584211051)) (node (lf 3394471143134332141588) (lf 270248416591036442) (lf 990910679573102740) (lf 3178765)) (node (lf 3615787041520735256611) (lf 1581121) (lf 139103322218709) (lf 3178861)) (node (lf 102816082665643) (lf 4899528771) (lf 127558718357668) (lf 138553095848026))))))
set_option maxRecDepth 524288 in
private def p2434321 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ad24ebc087069a0ab24eac2d9002607524e9c8090a9220024e8c8110c4a1ef24e7c25104aa061a4e6c20f0c9d272e24d864c9393127c24d83c4938f127c20949c5827203a2441c8170cbe2042409c8831026197c40649c389461a4c4e0c0390b4526fe1f4843491b70f7c21a48838cb219a44054795844e193a3c5c0090f151d560c187548f27065442c47918a5e19323c5c07f0f030abc156823103651dee14382c7032a0a723afc15305a60e2a3aac22903611d1e36e88da8e8b0dbc44140278ebe009a003c75f000d1c7e3af871e806f1dec01b46f58f161bd2379c78b0de51bc63c886f08e731e4439c47258f221c9238dc7910e351bf63c886fc8e7b1e543c047218f2a1d1a38cc7950e311c4e3c987448e131e4c39e47058f261c82148c755052100de3898036804f1c2401347038e06009a37ac705004d001e37a80068de71bcc00346f18de2001a4dec6db11a525662ee8958917719fc45d495388ea254a4ddc5dd0bce17a4374c00703361ba43c987369373054c1648384936f1b6c44049b58036030a4d9c45b0a6d26c622d8652935f175c2e881650a3d26b635984990d7526ae00d843a9353116c25249a78b1a174a4d2c01b0189268e0d581ec934304041d4499f87c20f124cec1390615266e1038308933303ec364470b8e1600da4cbc47d0c0124ae202892a87b7107420f83b307b526562af899386661b224c8c0fb053d1c1e013877b0e0d263e26d850a931b15243f7498b8bf626261e38418930f0f942fd498584fe18dc35946ed8dda001a4c1c02707ae1c0c3b1c7910ec52606106830892ff006c05d497d8a861b524bdc185061125e611483088c070fac3014977897220d641a803692eb083c184497387c217ea4b8c12d020205a24b7c40512d325a4303496d878e129c21a49638fee258c3fc496b89b61fba4b4c6bd0a1d1ae636f84cb0d7121ee171833910f5259e1f585fa92cb093432749638cd21fca4b0c4050a2125262af89490d91213e1bd884e8b1316242c3802e8b0b160c2c2802e92bf16542da84850a152576015802d06b1256e09f837c92b3184c3054957845e0d624aac2490d6d1c2e3c9870a92a70f0c23047878f261e1a4a8c2870539253e1078652929b1b04278490f87f6243a4a5c6a50c99252607a85b0928f06b4300490f921e19324a2c2ef0749250e0a985b69283004c20d493f89b6239a49ec43f0c9924ee20284b5083124e63188822926f0a1c14f470f8e1e00da49ac4050a1d1c4601b87110f161c9c04a49338db61ada482c00b01ce2412498c3210d9124be04280c4925b19fc495c5e50c0d24a602e83c70a05249e0ca85f6924b01b41504923896a16ba490c4d311cd247e02e8908923b0c4c364491b832a0a9248cc1530b61245e269858d0a192456269850c856b02f415a80c49227134c27749118b1e16ba487c67d0c0d2436311885492170c4c36a490989a613c2483c1490b692416230854092071014305490185ba0eba47fc4dd0dd523f62ad88fb89ae136441c48f980ba0aba47bc5750d9923d6003873f0ddb1e5437648f382a21c06380803688cb1924232844691e301a414f48ef80da221a476c2cb11d70a1c18a829c8dff1bfc01348e989a6239241fc28b0dd71bac41f48e7880a142a472c06d09e1238e19586c891c301b414f47678f261d9a1aec3c308ea0fda1adc35d00520d6a46fc6db10fb1b3c43e886c91bb132435d486d86a621b246dc8db0b061b3246dc6cd0d9e161443648d990a2117a46bc47d07e1235623e83f691a71b3436783511085234600980ac908715ec42148cf85de059406148cd8a321762465c34f0559232613f83a6918f06842fe48c58b1e16c2461c231005d230618986ce917f050c06148bd86aa1b3a45dc5e50c3222e620286068da715bc36948b78aea1b5245ac1ad10dd21d61748874916715fc36647798f261de2458c33905551c56174827f07491bde01b86f70e2922be19082fa915b136c2c785289157039c2a048a98d8213ca453c3450da91b461a786d0914b00bc451c3ef0c0122862ee8606913f1774305489d84a600fa44dc4cb0c6e1aea44cc3e909f91ca63c987288e571e543954897889a0f1244ac27f0759224e154860091230cac152488f835a18d42fe488d8bca1822445c6d90d9922261f7802e910f134c279488586361b22441c33f0615220619f86ce90ff0f8c27e487d8b0e1b3243dc1ad055521e61a286ce90ef06b42fe487584fe0eba439c2df058521c62b5853a90df18cc2fe486d86a200ba435c3ed0c0521a62a486c890cf100c30348658bba17da3a0c7910e81218e206850b0922181a430c5e50d85217e26d859910bb1034285485b881a1794342860690b30a1c190829c90af11f4017485587a617da429c34b005d214623b86cc909f12844274655841e1952427c257007d213602e84f0908f1bfc423484b81ce14ea424c3d309dd211e3368026908b019c2784837800e065c41b48438af200ba386c49d0ca51c0638686ef804e1bbc38048418cfe182241fc6e9000d20f622e8652907701bc41cc007106f009c37487930dfd20d638587930ed920ce1a386d490630ce4185482f800e00dc37687950e1920b6386803690570f0c326482985ce030a413c1890c0120961f3860090470fb42fd4821810a140a2ffc1ad0bfd207e30986191019) (q (ReplayFast.packedGroup 6 0x1fb42a380730e2e1bac494c3fd1565151e0a880fb0b61073e1678315146a2044143891902a628b4476829f11e216d41c2875f00ba017c234836706d2073c5008a6b14d213844af882c896720743de84b3157a1ef420386e71552277a259c7bd059e206c31584070dce20742728809050e12cc3d685471022065451a82a1063e2aec4008a8f0a86248c3f68517144224a406785e10bc627fa2a3c7bd10360dfc4048aa91002151c26d8a95153a14322a3c7bd15520b3c516880106fe1ef4404881b050e136c54a86c30a1a142c1de89ef0a8e1b54189829f14e629aa554c2cf050e15d436a8575062621b414f83ef00ba1412259c7bd059e206c3158a2d103a202414388f1096620440ca82a1151e150c2d885af029202944ec825d03a9209e32b8816896720243de82cf103618ac1438aa909660c4c413829c896720243de881b059e28b440e8abf11e20a1c36a85430b5e12b425980270ed6136c28586c30a4e0ef42f28448957f207445bc8b710012aa61e383ed15521fb255ec81113be2aee2ba8a8e9403150c272856908da11a42828a39140128860ca82a100ba29bc510880094df15d4280417d82fa29ba55cc47114ed2ade3348802956b11d429f42cd859a2382559c4dd0a152ac633487a4955f023c48a4aad87f62aae269850a94d30b344788a68940b0c545024aa9896a28e2549ca930a6d2a9e30087550ca52a962ad806f121122fe20a84b50042146c45f85b49547064427384b30b5d2a8627a84f30aae064254fc7070f0619ea54ac54b15292a762a18589043227be2d885af0236055425989ee95370c544dc4a9989ba17ac1fe83be952f0fb42904a8f859e2a3a54ac0cb0a512a4e09c853e952316d423485b095132a242824a8f8daa0c4c51a4a8d8206015c0444a8b8aea1404544c05d12160a7a543c287063e2642542c18b054123c6143831f11e12a0e1678a3e95030c8c10e82f8880f101c3e54a7f88e61332531c31b1417054c1c24407880e282c4e98930931b15644c6410d821a0312530c449004e1daa505c7bd059e29843de88090a46101c53f81188097048402580d2823324c41908287053e017450587fb146a20444ca85430aba141438183ed0e360bec3f68a63008a048408c8073002602aa53fca610f7a202453c840694fb04ac2ca882c94f7177430b85f694f324c44ca85430aba0c843fd8a3510220a1c4a88a0b053e062c381870700ba1c6c3a58505078e0fb43f6862f14f201cc535801308360ef41dd86c294f3011402482ff0d8608f45374a778aca1bd43ba49fb93f601ca508c55d142129d6288850b009e0252539c04309be1432538c00100e529be32381f894db0fb427e4a6b92a2282c0c5883894d3282c3774a6789be012c2864a6587ce13f2531c28714160a7c37a80450e5e034a530c40714b6202252fc287147e0a7c03380d2891f123c2854a5d8ce620e252dc5591261101e20387ca94b301ac05644079012101c40e4a57945e2394395c4d709b21bb21e6c70b105a1c3c37886ff145e0f3220bc1850421101e39584170f7a0a1c29182cf147e282c46987e1062a23b414f818b00ce29542038a4301a60bea203c2cf050e234c3f08315053e01b403388ed0316282c51f836706d229242ca84d30a1a142c04a84070e4d2956396872f0de21bd42ab83cc94a716a420c4a51818e14ea313c3d30c4e13bc35e8854949f08e412081d0949b0ee43614a4b8e1620b437f8a2f07aa13d2524c70b0e1e20b437f8a2f079a211437849ed850e065431284eb13d9211626c8844879b135c1e684ee948f13bc1e38600948b08143274a43862a29060a58384947f0a1c18f8a3d80de0a7a395c417146e2072390c72b0e4207e417f804501a528ee3aa864e9473004c20f4a3791ee1fea51ac19512a115a601387770ad128ce24d895294630f1c4134a2f8ab6155c3774a2d859e282e1438a0a89d70a8435e84eb0bed06460c5819111f528ae2a284d511c928a626b84d90dd5289e2ab8a10944b13542a288489447138c3784a218542017428089290a861af42944a1f8cf2009c3c24a1d8c5e1f9a494c5f712520a8250dc5eb143313843614a17837206dc4174a158e161d82509c547142312bc2d74a0f878e17ea506c2650705282e18e89f983220a7246cc8d913c3162436648d98d9e08c411586010c9e194c1f3849d11b1105e4f089f90bde277c40487fb1002105c3e54a0989b62182393c6f30e4d281e0c485fc940b0994163838293f3278440e87cb13be200426d850b13f223b40c484050c0228061f687ec93c3204417989e1103a28043e54a0389b61b0a500c7bd0ef627e24ffc0730de61c724fec0cf107127ee38d870293f321f43f04417850e134c2a286c30a16105c2d749f387b2001c3b247058e0a025220bc3bd09e213bc033841708ce27ca4fbc2870d8527d632b881893e70f643b085e90dd527c62a186cc93df1bd439a49ed850e1b0c15089510bc2178c0378067063a1bac37f89eb8aae27a61ea84ee93cf177436149e58b1e1fba4f1c545121127864ef881110121ef43ea87fb10021f2c0ca84db0a8a0b3c14384ef0d860f541e784f1053a14a42f1804501de0c7441c47af93c20b5416587ae93c31ecc16787c08ef70c543bd49df9012163c40049dd840219424edc497093e10ea4ecc4b3095a1c02214c429085a) (ReplayFast.packedGroup 6 0x1b445446d18db61b425d2c21f07052e8e0a383849743039c1874b9f8e3601c24ccc33313320a925cec76f09712e6e073853e973316344734a8585122a12148c6f305212e5e25c85b4972b02142804add88762b7421e4b9387ca193425083c497230dbc5c7810310612e3e16e82ac971b044446b8b8b8016022a5c4c2ab170f0d041a1802e970b1b2433783250dfd2e0e1858311022608ac0174a2389c2288a5c0c28d0d852dfe366858516fb0d1c3674b7b8996144c2e84b798d9216ac1c24b7789961b7c2ed4b75804e1e1433b4ae595ca14ea5b9c1510ab616c25b8c10f01112dbe21688d69697098c3804ab387662aca52bc06d02a62d445a580ad14ae1bec00c4b6d8a2e02225b5c51701792da623a845e850b08bc1424a0b85ae282a5b3c10501d12d9610b823296c708a41084b6185ba0e9a5afc34f16092b262438ac8906f0f541e7883696bb218c5adc40b08960efa5abc5dd0326293c5ab4b598a1e12342864b57942e20b40e8821f0ddd293e0dc8a4f0c112d56049850d023e029a0c9c193031a20e25a9c4d309e606545a883cf05420a941458afd0de208943814b51831e0a241504b4f84c21d7a5a6c13501392d2e193819705492d262028b4789b6163c2854b458126166c48a4b43865e15543644965838e09544b24b4187520e9435686e08bc30f2c2f085f6967f129c21b4b3d8df2005259dc6eb002a0ffc20d4b3989b6163c2864b378ab2244a59ac4d30d852cce2ac86c89663179c597c5e90de12cb629b8b2b89461932594c64305f12c9e0af85d2964b0b7c1574b238e7e06f258fc23f163d2c860bd817105392c7e11a8382963b16dc24384b896370d141584b198a9e1b2258bc4d50a9e13c258ac265162712d435149f9864e27e2588c32902a20e12587c55911c52c36106831096171ce40cd4a3d865228f2584c3130a861b22583c04501a12c1636d86ce8eb31bd43ac48c98db6232219ac6f50eb20cd2581c3390611290e1b48a4296031354278446988ce11a44894aff95fa0e14079c0f701e6242257ec0fd01f22422395c18f0e552bee0e1837505852be60cb832705392bde106864e8be31b0c2f884ee95eb0a842fa84f495e728a439b819895e317842f186ea95df09940e84aed8ac220e2575c0c5018204bc0b54ae980de2b9e1ea83cf10712b9624d853e95c702141564ae1881610344174adf86aa0d5c01748578d9e1b341aa835710ad230e36786cd0bfa044c46149e1868e278256ec3c108252b6e185822b062108ee09685d283ef08ec0bc81f695b3099431586a295af0cbc0a6838a95ab1afc14e4ad38266059a41bc18f106d2b462f18acf85121b0a566c2eb11612b2e2468ac9825620b21fec4dd07fa143a563c05f05160a7a562c5010a06044c4444ac393ae214a420c5e5108128d61678a34958313242ed4abf82ca0b940624abd89aa14a255dc055011122ce36c88b2955309f435b4a698db229a2369c6d90da52a8e0b9821b03f105de0bb819a9543023c2864a9f8c7e17f254ec25f07052a662f386c2952f108c1e083f2951f15ac2804a8b80ba14542804a838212176a53cc3d1083129a62b786cc94bf0c545064a558a2615ac5364a53880a291e30386bd0a1528862af8a11864a1b22500c94914221bfa0e9c2390482074a4ffc2d302a60e22031c0630f9527b62f481b70c1125f61e1847507e51c8629d8a8d0a0904662a1890a80c71ef408c8062880f19a440842cd8bd619da08cc93110120b3c52d854914f204620c8c4050831018e3de8809059e018c3fd819113da20420e7c5af023e16da0c8c81d10121ef403187fb145a0b3c20381cf03221b6c3f0831511da0b3439048bf89a61fea38cc9970e311c863fd818909a6291a166c5ab145e0e141b38a7c8323207403181cf10121ef43fd8a83145a0a1c20386e70322150c16684a989a62182166c5ef09a613bc2378a9e832320743de881b0c562a0c16782870daa0c4c436829d053e118c0c48067032229ac30086c3077a0f1c1f584ef14a61fb20e7c8090f7a1fec20381cf0db61f8416685430b6216bc0a58287059e0c5414f8067150628b4476818b14aa062425442cd8ff60a1c16786db0fc20c5414f8067150628b4476818b14aa062417986d512ba1c6440b82cd0b6216bc0a584a9948e23b40c58315150628b4167828709aa064452f84a905f60d9c52447198c0217f4352863110560fc2259c4d509dd0b362ab84e90e061b0c2f586f0839f1b9c1bf881b10121ef43fd81cf0f5a2a0c51682cf050e245404789ef0a861b54189886d07360a7445f81890fda0fac30041cf95060b3c143806d059a0a84189831515421f8436d881b154625f447240638f7a0b3c40e840709661b6c3f08315146a20440e789ff0f5a163436d87e1062a0a1c167829f00ba23b40c58189145a139440489df0a4615d454585370a76141436a8517087e11d40638105078e1fb4017822b0e42205c17d871906ce018c53e8a990dd91c8632786a50bf91c66063859705e60bec1b38a7d0e321c8403986410082254c01d80e893ff1f8418a82870f7a0b3c14f805d013e277c2ba8a8b152e14120e7c8090f7a207420384b30db61f8427281cf1402200418a82cf050e136c36188ed053e2a54285818b14e60ef44ff4a01862a0b3c14387ad09ca2024476829f031601745398a6f0a2e))) (q (ReplayFast.packedGroup 6 0x92412b803d198e315c35b86d90b45332e02b8cbc998f10ac23c83f884a700ac016835e842b094c10a8bfb18510c1e0d1823284a708545fd803f049e227412985f9030d094e5ee82530072331c2168009060d331e01c800d00120fcc01580e918f90c1e2808cbd18f9094e10a800d060e331c2fc8253007e039409f853912a6115c10783f10c9e18c4349425384a633261048186998f0c1c10a835d198e04fc6144cc78a7203946144307842a331c2fc830712a62f7401f813f17ba2fdc01f4bdd84ae2f72183c307199604fc6644ccb8a720364664c03f113a093c0c34cc7801a0fdc1ae802b060d331640e8cc3997e2042660c81d197f19a440d4cad8dbe1ada183c307194f04fc09b8538860f00246534215860e32b410a842d007600245728501197b040c074421580760c1c01e8009197a17e465f849b0946193410a4cbf936600ec01e8009042b2b940748029042a325265ec03b060e003400483f3005603a4572490392061fb265dc42d0a0122be14388ae995b0c1c01e803b001a0f1c656844f0926126c1f8842d06fa32e41cbcc9b0ba20e5c2e94cb185560ac41708bfc995f03040618109011932b61838caf007600f41be85f9078e32b429b859f0946193465883eb193632e643686d4996f214c65ac2dd055532ce26987ce996300341f88c2d030e00b410a4cad80760c1c657800d001218c465683f0995f0c1c01d835d001200341fb8cad8056329e074853e860f2b941838ca70bf232523dcc80b0bee197c3e281950f71329e57283030daa329c24d8cab929e328a654c2eb15c5329e57283030a6e116c652c6d51945325e40e87fb192e202262fc81d0fc21f2c3d78c5e924f249c3e54ca391062072650c5f71021249e3de89271021327e37286b6993b0aac15882e10115202e2ee85e51015326e40e8c9990122cdc3fd4c978ab213ba64ac2bd030d324e36a86cd067e1b9a648c2ab05620bb40454bef8bbe17da40ac7f30fea195c3fb47c797de1f1a409c8131029323e1a4802e97eb2e1c5fa4c8d805600b41b04c8b836a32263098bc0990f0ba41594149829216c409480aa990b06e4641c6870c112b0636f8ac099030dd41d64c7f87a619845f2c855108a13d45f284ee98fb2b944a9853e98f7141402e829e85031adc3588247044e18cc1404c7987ba10dc23983c4988300bc4298c4098ef081432948cd8996233263ac28f0d8531ce0d482b28ebb1bec00a436d8eba0db24fec0cb13f9283616a8a0c98e304e4188899d0456084a637c72901a131b617282c298d70f9c2fd4c69803e0792633c153065619a41344c658a0a02c427e4c638b7e16ec27e4c6181320b0a62fc32b070931760a9880898b70dbc1854c5990da1b5a62bcc57103516f62df85bd0d6d29660a68a5898af205c62ac6571021314e56f86d698a31ce43814c4f862621a2626c02f07de13f2625c2d9002602a2624c22d0505311e28a85810a0131160d382ae97ff06bc3004a798b422ffa234c46914f1310e269850e988302041564c3f8a9e14aa61ec6ad0465214e1a68852987714ec29b80df08ae00ba61cc347133530de3d382d70fb52b4e2ed8ad30ba130d636786cd0b0e2b7a619c19f0555082e105803e98631b541c886cc985f17944fb4c2d838218fa615c6ab0ba930a61bc803e984f0cf419d802e984b1b54611c34918430d1c017444188821c0260fc6cf068e16225bfc6d916fd2e961128ba4983b1a2c60dc68d007d3066326865304a21a2c01f4c17832e089414e4c158aee15cc0174c1385c2303e0428c0e98230b245634c0f95c60abc5618c0d8462044c1af40658eda1dbc3b8870b0dde06ec03286f0981700bc42184530a6d267609f899c98131404282851307e516062be8581005d301e2b9853e980b194c32682510421300e1278210980315e456f86ce97ff115c017857101b214ea4c6c13513192ff6084816697f704fc5fb4bf98c460f4c20c4bf7826e14ea5fac0df061d2fce103864e972718dc5c94beb827e2faa5f8c4d50be12fbe32c87c4960f14ac2938125160d29fe2498a7e8b87170c35b405180a203425f6c49f11392fae2cf803e97d319a43ec4be78fa606543d8498d80b203a23fec98d0fe2153c3fe4be589ae063c41d4be38b2e285a5f0c35d0a8214dc083847d0b152f7e087836297bb093c3274bdb803607b25c9c01b03d52d8e12a803e902b205440748e185a22382348c103005d1a3e347803d0d2127e62268b9293ab0b1c4fc49cb8946272a317c62f13a92bee1718afa82fb08740be4417849a105a4fac18316c5125621c8495087920564fa8814969b01645a648f3829623ca02fc05f05412f6600982d303a92f5e3aa8308811300240444bd5801603a22d4c4190b52239a5e9c08517a30bb41574bcf85d20aaa3acc18303650cde3ac8336979b0f4c0c484f500ba0aca134c385071608dc13448f591ea06f25e5c05d06260ab25e4c33f0da92f1e0058088978b087c112838a978711c423585b6978317743044bbf81ee0e12497c515125d2ef600480e89777049c2864b998dbe2e644d74bb98ac211bc4894bb7865e2ed62b186c897670314061805501192d2e12f8b4a976317ec30081e10c7d24f649e8526975f17c41ec477d8dee1df42ce4bad80da0a92247c491091d2eae0d382b09753117429b4ba78d26193a454c2d111c2) (q (ReplayFast.packedGroup 6 0x21c67a802e9a1b0fa429d8b7d0d22015c0078ca519eb068c0c38c8b102129ee1e38cf50fa7168468687b180c61f4c3d88be714f53446368863d085a34242808d0b08b60fa460d864f041601f4687c201007d01f6017807d001d3436043807f1117222c0174d0b8a6e33f429f4d0987ee0d74015802d0a6e341e29f89c51a0b00246024cf58a761a4402b888b948a003a40ac6eb14011b466518ac31116328c561881519ea18dc3088ac30da133f609c8cca8da320443de88090faa202c2c683c700c61b4436a87e115be0d5c231847507d214fc3fd8ca1138a2dcc020819309ba102c2854cf599462b0c40a821512fa0fcc1fa853f00561b5446f89c5131a257402b8cf38c7a0b7c5928c1383b60b0a5bec42d0856174240ac537102a0d725b7c97d07e62ca623e8536958715d446a49cb8ad6235240ac537156a00ec4a942bd8b3e129215ac36f0dcd085615a82bd042a0f9c1c744f79226205215ec2b507860af410a84f7182a26c410a8cf509ed26c6103865292ab129401f42b5857a085423e84f70aea305415a83010b762faa180c6330c6e0fca15ac2b509ee18ec1f6863e856b0af41b7821509ee0af427d895507da15ac2bb8301078e1844010837b02d60ad46724955857a0dbc10a847d07e610ac27b8c150aea15ac15e86e512aa0dec6518207136126a6653830e8b772f7410383958c9e194c22d869287272df442142bd842a0e4c5ee82bd13960e5215ec21509ee15ac15e45b98946168a27bc215071f150c1e3838d92261fea180c4f716dd0af61c9838d0bf208542dc83ed09f613dc60a8bdd06ca16ec65286331a0a33f41be82e304f20afc15e81e5003e003c05f805b071e031c11981ef0f961f5414383008b770adc15745b98bf211f41e388d70c6a18c42a18cb3196e26a43738c010b150e56005845d19e50e4e1c6839307ce0034609813f042a17e423e83c70b72210c2b785a3007a0df410b88d310da0e5411945b98016150c2dc8ac3165116e6005813f0c662b0c652859f0b7616e44aa803e9587150c4d48ac299ef15c40174ceb90ae32dc3734cdb89a61fe2609c2150726002c1e18cf296531f3c67889310f8d2b0e561808b05c20aac48e8cf095870ac448e881c935304444d44393871a0e4c675821507260e342fc86110c6615ac652847d158615d41f684fb08fa0d9459485750ad6150c1b28c1305620c4c66d4393871a17e410a847d0a860f1c46b86350c622fac2b78ced11a621b41c982ab1967018c3e7c7cf196613ba676c6e710ae12a264ac187001d26a608982b092670b84157438d926608544d4852f071a272a4d4c933042a11f454b8ced085a10bc2158cf70ad615dc27d8575182a0f7c4d48c951a0b00ec01c8d010d26291264ac6e1192a095c1be803f08b618ec2a0827905c626340608971075e340e115865299fb08144d8c9b1007d32565ee8cfc935330542ba856b0c6e26a4346868b192a33e61bb803e992b33e46808205192a068c65249a9935229146808cf906ea00fa680c13b026e33fe02d800e8f830c8418d87c099fb26a401f4cfb90a60ab267cc37d0dca255612b8954926724cc10a8cf58aea328a676c47d12fa33d41f94ab7956e201a66dc6c9100e1f7c50587aa926708541ae8cc711aa002c6768ca30a8204fc4218cdb007e0df42518c5704fa24ca66dc56f027e336a3f9c9130fe533de46a835d19eb002c679cced0a8133c648987f899db041c09b80e897ef2e1c158412182421c0210ac21517ba2fdc4e5c9cb197704fc01f4bf7842a2f745fb89b3936600fa1c8cce907220fc255ac5370a7625f46658cba872f1f5449b87ca872300b4602438d84ae193210ac391042a1b54181834706922ad40174215842a0e341c8839707ce31f663e8ca781ce003a1cbc21507220e5c653837919d933be007803f09362e6a676c3c7007e335e2cf8c9a98632e6c00743979096337429b439199ae30c41c68397072233ae1f688bb902e1fb445d881a87230e34319839707de335c65385f906ea0e4456187d5007e167c0314ac385ba2b0c1554391842a335c1ba8217071a0e5c1f785f90a6e31f44a9849d0926337406e802f155209f41c8823299cb1fb43de8ce50f592ca63ea8817103a1fb43e58287064217942028b290c0d2fae178881c872f335c1e3837517d60e5c29b4beb97d6326a1cbc3c712a6124c674842d072d33a623a83c307e1335e653838d0bf20df401e895319ae33a4366853f1996168c15b85bf055e29bc2544ce9994e0df401e8953042a0924127838d0bf233a41f383ef001e33b415b853f055e03746754ced80fe01f4675c35b046600ba674cca706fa00f44a9838d0bf20adc29f8ccb055e12a2673c9210fd93396202894099af329c66b837c99c71f6c670c6590fb9329e01d8953194d12a63fd87d5102e1f2c14384a8994b018c3ea42f1902e196440d40bd817a0bc21c6c38d194a31f266fc6e50d6e18e266ec3c3001d0e361c68bfb19461b5463e86cd19960e44537842d12fa14dc2df837d19b700f42d14be797ce1efa66cc2dd0f01335e01e89530a6d335602c809c99a7133464f4cd185da0ab2266c42b08f21332666c811102e177c493438d871a0d7429f8ca5860632921c6c35d194e331c6668ca306fa00fc29b84a318ae1b6c499838d0dad333e5b386d4999b00e41ae8ca30a6e) (ReplayFast.packedGroup 6 0x17e41e3861106020fbc29e839b0faa20743de87ed101204d43f0840506360b543648419083616b40e5838a8a7b148c30883c70bf218c431983ef0a7a1f5440e87bd0f960c8414382cf053e2a2c672453d8b4e139465b853c8b8314545ca453d8faa205c40e87bd0fda1f84202831b05aa04d433286670d92106c53b81cb099b03dc1c54301878e326c10881590c620fc423c80590bf20f1c254830100ba0e8e3fd88bf09e50c06499851f060108065fe85d482b301645f54135902e179448140e3827a04d429c40598422056408080590bf2038c1008c1b0c9e29ec1d185a30a7508060808c1b04010e8e55a8d0f114908060808a7b0c9e00fc0078cd9048e080428085bd114a037429d40e38422056408083ef00b218cc2fc820b099a038c1cdccb71949038e10586310c221b9407182810c9d038e549867d0c96038c29d858d1385038e071800f030e06d41c8cac30fd9082e2d0853b01b204b435286a70bad056610880590c6233a41c8864d0ca61a2c549820a8203116c59640b384de08ca02cc39b042217e410a83a30c7e14f402c82e307de02cc3708b41074e09cc13c802f13420564572803e816718fc5578c9518d2003c616820b030d016605983a3073608442fc82150c7e14f43e883ef020213e402c85c10b461ec622d8b2a8b8300ec01c8133027a04e4349805b022a222a02cc53b0a6e116c3d8852105ce00fc0e182c300b2003c4e78a7a8203140402e881d0202059e3e582cb0fc104063ea87cb0f8224da059c6e307460e6c10885f9042a18fc29e83ef155e325426780b309f2145408085c1007e2dac29a8115005e0804136823282031b8c29d85d70202059a059c5010bb62ff40598079015e0b0c616800e8fa30b7c15543a3873608442fc83c7085a10ac1f6863507d62d8c65b87fb103a0e8c03187d10ab232ca1d1c63507d617e465b83ed0ff610ac2168215078e2c9c1d1858d0b3e134c48984f304761584539850b0a1a023c4d982c5058600fc0e2896493671f543e5832113950e8e215842d164e0fac2fc8b7d0ba6058c1d1802f046608044d94b6399361b8c2ed85d10b4232c43fd881d122615843d784d30b1a245428584f30476010c3ea87c113971f543e587bd081629aa4e1ca530fd914f667483f1072219343298b6b0056002429e803b0d250e6e4e582110bf208541cd8d090c7e0b8c5d38c8d1a2e2d8c22d864d138614da68bc03b00721ec4349853b0c9e04f411584170585342618983ed0c6a0fac42987fb00c6207459987d08737272c10885f9073618fc5d38c8d155e32545b1cb6318d30b8c01f81c315f609cc04b8c68992b2abc2d087b10a752e9e4298b2508ea342a1cdc9cb04220fb43fd83c7155e134c279805d07352abe22d859f0a6d0e6e269842d08562c9c31a85f916c6002401f896516d60e6c06e853b00b61634557439b842a2a8429a898d16fa0e6c1614aa18a76016c2c68aa096c72d8c105800e96c7193c5b18c94964f168459349cb86b6094c10885f91a12345c1f8863f164a342c087807f08b60d7c11589cb174d345e1e383ed193534261ad82530dc608442fc8d0907e218fc59284f91a16043c042845b099e2b4a684c35b0bf20854216842b16fa176c2d0859f02160d7c569822b12660b8432780af16c60b0a683c2f91a0b048c069421f843e1a8a5b0c2ff05f608f40fc4ac3880a18324d0c10513412ad606e800e951f0e9c1d582ef12e110be6288198847713cc07d84ee84232d845618211085e00ec549895308ae25f436a886d085a10ac36686e70b4208ec29d442f96c22b0c1088d071a12341436a86cd156a0c4c2df859f151e0174685810f08ae25f40178adf085e08bc118822b0c76193c5b181e5058a0e5a682cd0716c22b0c1fb835d005600b429f8d0501d134266838b611586084431c8d0907d234563668cb90dcd344602a800e9a132b0c6844d078422315a29ec0e90416128c29e4cd996d6115c53d864f040201f25b5c64d04a2194a5b0c2111989272e100800f037e061a4e2c1c304b11f263fc87c911de1eaa3e9cb6b01820bbc0b547b180721a4c06c479580721a4a368c1a90555059e37185d7025a059a1ccc49d12a50c0615782b104a60e6c1cc85da842308541088ac30da20c0431b802b08ea0fd45b7853f1a161b5446f89c500b233cc4ae46d18da218f4216821115861b344de86d50d4a1e541f48a6f15be043c1ac822b0c9d08463688215078e08443e9847d11aa13ec60a89cb060209f43d8885319b21a945b04cd98f62291466c47d384221b441e38d071526115c1ae897d060210b43e986a90c96344c3d88d110a01344e0af8b769a23021c03f8853005e3436183800e8fa71b446838a9312fa10b422b830106ba0f1c06c853b0fa61402683c6d11a220c0431b802b005a11d46838b6e99eb1f5440e87cb19a70c8417f4a7b8416193a3cac35d0c99084636883c7042211f446a84fb182a272c1f98301085629ec3ca8cd30a66192c3d88cf5001e026c02d4cf58346061c15c82ae99a731dc00780e30a8204f402d47958dca1e5253dc6e5183a1e563ca86b684231b4453d83010c6e00ac016847507ea2dbc29f8d0b152627140048c1d0ca20844280803d04ea16f466940d981b2038c4454a7b8da218f42168d0907d214046858d1114f619f432586a51a1a1684652807f001e)))) (q (q (ReplayFast.packedGroup 6 0x85402c8ca3134f305410389a68f83013c2ba89370ad630541c782150f820f0c1ef85410c7a328c13e883d129608ac54747c1809e305423e821500b2309c185830901ce1f0249bc04f0aea150c10a83e700b224dc40e891d0611269e60a8653134314cc56d493787ce305423e8203194e2e0a186cc2706190e3e027838f126e013c2ba89a107ce328a49bc9a1001a013c297847d078e20f43d88b6b126e269c4d78c05005208ac2c587cd1383252c36749af840e210c64d49a7809e14bc3d887cd1342013c2978b6b0f6200fc2ba883d182a08a4113822b040e0f7c1f384fb0266150c10a894b0c7a0eac180cb25060220724d0c04f0a6211f410a8b8300b125a61018310926f167c2d0803e820317e41f280b3984e02cc017404f809e0f0c0808536857330ac2e94101809e0f0c00582b9020214fc5498cce906722fc47344a984ea2712080c04f05720f0c08084a91945206613b803e8a7b09fc17183a489530f9c2fc800b078614fc5498b671a160ac425442b98572013c1e188330a7e037c40c83dd0a7a18e246ac6d507c6308229ec04f07860ae454983c70c2220cc1ee83e30a7a2dfc2d147418e8206f229ec59f0a7920ce02783c30a7e037c41982b890330f9441940b383fe02ca15cc2b9009e0f0c0808813009e0f0c08082b90d1e14fc06f8a93042a0f1c1f083e707ca18fc66b802f007e09b40ff89c483b707fc0ed82328573013c1e1853f1526040415c804f0786040465142b981be0ec41e386110bf20f841f3863307ca00bc66b8219007e07fc1388233170e1f2c09a881d07461fec3de81b7122601bc0338aec82032a4c0808936809f013c02c8215057223540278059042a25d415c8059042a25a21fac81907e925a64b48c3092f71f344b4c535061523561fa8475103314d40f183f50a6a0c4440c8207027a003c017810f00b520661fa85350622083467743f58a7e0c1432942b9809e016461d82070a76039429b845b042a0c244258231001e27344e7803e809f20644d7816f0572202c071861111aa25a44bd81c90c6e0fd436a88df06261f840b3804e837f06fc12c404f8fda163448189611252239c58f804f11e925ee15c80e30c220f1c66649698572328a46ac059135e0ae410a89c104060c241a38ca290330ae440986d5042a016415c89af12d228cc549853f10261a3c31d83051926167c01f81bf11aa20624b4c9a713810ae602c80e3078e18442fc89af0012272c3198631004225a45bf86d5068e0d244528ce90a7e0c140c3851b05720b046578ce492d317e44d789cb0c62016410a8611134228cc29f8a9312d2080c184822f0676206424b84a30b3e327a4b4c0df078e229466b896912f60c145028186934327044d08a05836a04d24e5c059135e17e45f58c930daa0d1c4e0859f0b4220624e1c6351175270629b853b08ea26ce06f802e935f31f402c4833906600ba4d3c20306120d1c40947d98cae1f624d0c203030d25e61958ce083b7076c12c48d583be096234ec6df135d0826101802e83c7083c18840e380b2085434e80e308fa13ec60a81dd970e25e45fb40e380b21a740ee842d09f2078c4be8b9b01c6082238ac3391951082631e8209033e003a104c63d17a21482071c69d03ba10b402c84f903c625f45cd82150b82038c67941e38bf20fbc5fb41dd8d3a140403f800f00b21a7410a88a7172a1404043807f136623544d084750a6e301c4b883e9003e18f45498479134e067c10484a301c6077438a82ab03c6337a0eec63d06720a9c66f81dd058523562fc83ef114a2e1c46a49a7934e270a4d9c69d00b2085428089b300fe2e544e589c112fa18f400f8b6f1526167c0078209833e00fc10481bf04ea0c2415381e49383140403f80871381272e4d9807f010e270e31c89c187d226824d9c07f010e269e1f789a1970e00bc46ac3090f83080c007469d80b2085434e847d11aa235c5c3830b01ce1f02445c2b101720aaa34ec88b00b2085434e8b9b001e229c6554969999200fa49bcb6b007d222e02c88a7078e222c64d480597362012445c059042a1a745cd85f90a6e167c2d0800f103300fc10481c5030d20164a7800e8f9b19345b586928f8317e41f58b870616037c64e469d88ea0d745c385f906120c2c5fb80e70d22080c66e40e381c602722d6c03d13810e6e67387fa842300ec6654159956e201202cc2110bf201640ac857511ae18d4318856f0aea150c1e38cb30ade11f4675415980b211f410885f902b218c431988d709f6150c2b5839b103a0c0448e82b082b301642a182110bf208541e386110b5a235c31f8c150ad61b8434e827902b2247417183a68d3b056448e87d1060116b62a183c707da0e322d4c9130fad0c0636487c10f7e238c3e641599032201c49d87ea80b3084402c86cd0daa0c040ac83ef15be21b43738633194905660ac83c70c2214f63f688090a171fec45f8913080a16a2180c21100b21b3436a815906260f1c30886d90dba18fc28583ef15be0c02285c5f919d20fc44ae8d0b16490c063ea881b0fda1f2c0b387e1080a0a1c14f805d14de106c20c85150f5a0294050838b0d3a25a20acc313078e10b421583ed0c6a0fac3188adf10da1b9c3d787fb0faa206c3de88bf0f961f8450284f312a209941b4836700ce062c1c58ae10286269c285405984220564319863100b2) (q (ReplayFast.packedGroup 6 0xbc15e803e89a311741e2864d09421f3212ac94f041e061c22d864f04aa1a4a223c0a917d510ae60a8504884706ac30043f981ce212c56d830b0a823054138811307ef11dc2c54363982a14145b684fc8603175c21885d48153002c30886330c6202a41368291007e1fb407283010b1a04fc2d081e3080a291c473867d117e193c3c882070c02041c0d8430184da0a4401f830104da0a441b1803e871f0bac62043018c0206bc18042bd82760af21b1c60101ca1d541b181b106f6078a1b1c231061d0c060728c3b0a82115c1bd8b82857b044402d42b989a624d2148c68d15ed09c62b68cf684db116c345864c817b2a3418840a98c621fb431987bd102e02a42c68611017a04d42028961036a023c523892911ce1a1426f8a170236024c09387ad042e1f8462f82d5070a0b841898ae2842f0dbc63640bd8b1a20ca059c56b09f902a631886330016184405980a9103a04d40da80bd042e1f2a05ec7bd059e02f427e85050a42017405c8c6505860dbc30087e10312224205ec543182a238c36487e1062602f210bc10717fe3052083c4fd0a0a021429040a9816618c43198697001618442d3856b09fa141428a805d102e1ef43f687ad0bca101416c8013083a106c3038c85015212242338093106a12ea059c6310c2202cc083821706720dbc16e8b9110620c2445882ad1682039c0d781a7011602bc109824d849a0b0a10bc81d0ff6202409a87ed0f9622fc2ac836f036a101428788e5011e31b43d64215851205fe0db817e820f02cc318863305e6184408382930ff6205c3de81350fda326c2f281b7080a2cd41e48c43009a0a42083c81d0ff620243e58b0f0fc102ce05986310c66002c083869d0992309c05e89b30a7507de0b282b883b72aa40174107816618c4319800b0c22212c30085370a76037c08381af034e00bc229800e820f06243aa810706120d943d787fb102e1ef43f6881d0f9622fc62f85e510c6266452788e7080a11a408f86670e01041e1188362816715b42b8802f0c66002c0598c27017b18041b781af17ad02ce005856d0ae200bc2a18601035e20743e588e30fc1016601f80e50a81013e3f688091626206a005c30100b20d74027847d07ee0e3c05985410af6002c2a183c7017a03a401d81070f9a13da083c30100b20d74027847d07ee0e3c0598541001615ec05e80e9007215bc4218543020e20f411589c0820f0fe431b83f7001a0f1c308880b042e32cc42b8adf187a06242fb87f2817b0c0402c835d009e11f41c780b30a82210c6638a97042a0d1c4d880e5017a18ec34784a5007e09b40ed40bd860201641ae804f08fa0e3c059854101ca210c1a38cc7152e085436786a50f820c22059c04f08fa0c0402c83f7071e2f842b8835d0a82002c1fc842d198e150c1e380b301d200ec09685d9017a252c3e640bd90261b7c0fb40b3809e11f41808059071e2f842b8802f06ba26c4409804f08fa0c0402c835d071e2f842b8802f13620fe42a18215078e184431b80b3184e09f436f83a705ba33c43dc87f281670c04027847d00b20fe431b835d07ee0e3c5f08571005e26c40058543042a0f1c30880b3170e0c241148c9c816733c42d487b911c61f0a02cc0b300b2002c02781070af60f0c1c7854101d200e401d856f10860f8400685f9060211f413880bd0f9a33b205ec301009e041c2b780b300b20f8428d847d0bf200341e18843001615ec1c7854101d200ec01c8271025a263410a86330042071c16182bd011a02f215ecadf193909c64de886d0c7e1f3413c8b64820f02cc02c83c3071e1504005804f020e03a401c803b08fa00bc18083e1001a17e42a183c704e218fc3e6821719e21f3c44285a904f21aba138c0b300b20f0c1c785410016013c08380e9025a0c0423e802f001a17e42a18215078e09c438c882b107a1aa411583ab03ed09c62a0810701d204b401c847d0b1600bc2a183c7042e07dc36f827d075a08cc42982e5123a1f220fbccf10f9e22142d440e38e0e009c3a587830ed607dc33d84470c9102ce13885f906020e3c027847d042a038c421857b0ade0d1c36786e701661344211842b135e1a3c15e83e1120a1722268cce907e213444d883c10d1e1504252810181ca00fa071c04f08fa0854071802f01be2e0a071c271071e013c10a8101084610ac4d7868f01c60af64d084a481c70854027827102020f844d780e300520c042fc838f08fa150c1e3890519e20af405985c9807e03944b4800e82030c04027847d0052162c138838f0a8608541e38ce907e218fc4d8800b0d1e2b6c3e280e502020af46784101878200a423e8c27020209e401f84a50b92172c1d542bd8d921f1c4bc82bc84e317e4180838f009e11f43188ce907e20f042a0810701ca00bc13883470d9e1aac35287c118791f162fc8b8719390af63e288e30fb509c6180863119d2013c23e838f07e21504083802f136217e42a183c70c2233c4138867d057a24ac48987e2857b244c3fa42718602013c23e838f0a82041c2c5802f01ca0f042a18271057a00fc0ff86af923a08ca15ec4c3057909c6357827112a9269e2ee88b8926f17943054301809e15d410a8301126e18e41ef8059134e204a4d7c9a113611f060ff89548603013c2ba8937182a13ec2a187c1135e0f7c31e8ca3078620f44d88229060126be0278575126e) (ReplayFast.packedGroup 6 0x162349cbf5005d1a3e1a0827b040e06a4119465b96e616bc37784850ede16ca324c0270dde1dcc41684b9120d16ce41684b9029616ca183c205060d111e613836f088d190e22b84c707d215cc23f45d5843200ba2e4c53b175204d428280d9197916ee24286068b5312142d7458b88ae131c2bc847e89ef111c61c8c8e89a32b7c36a44a5984e2602240c5631421111e185830901be0e6a215c1531785100e238891287fb06342fa84f509de03e447d439580160e521ddc4b90b6d0e6e103802e872b115c2b6847e87230cbc5df86c8863f25d41368291061e04dc01f42fd88ae11fa133c333176902ce28980b284ab1bbc19b8a411059087e1148758842b158c57e86c883f705442db41ef8dbe059446641b1859e19e43bf87830e0e01bc542883f054105160378329054903263b283d6815315ac5bd40658ab2265442287070e061d2c37881fb0429015616a82d70f2d010602a800b0082234c36e80650152180406e8ca5035606844218c0508ae32e2032c055008207bc02a8041137a206c40b867f11a61b74404837f0c221f2c05487d5194a0a1c0e486350fda12d432d804f043e24b44208403046a099c3a6874f0e161bbc18f80c9028a0bec09585b48083015400587e1008202a430087d50312037447687ca8083002c0328947008104d603f85048083019431a87ed0392205c2f2804110361f8430887cb02ce24b442083ff01521f5447689f7050e0c540b8829f163e012447a4065902e0194020881b0cfe1f843de80a90faa18fc20a85e500aa18440d8831315be118c2bc86cd0dce169c56c8c85125a283424284b706d220d2032c7e10082206c3de82d50c7e105440b85e50cfe015430887cb15b224b4420846b090a197405481b10faa329418989f7050e297c2d38a5507760a7c1b484b700ca1fea020c055001618cc53480a9194a04d431987bd0c2218c43f68a691012329400588170bca095436686d50d562b7c23f84530c02240c0d382a91256003c282868500821fec285839b07922f8a12ac00b17fe210a0f7c2dd069e0aac0d788430da906c636a86cf0ade1b9a09ac60101bb06bc0d38843180a1b5422b8ade80ab002c06e894701ba18d440e80a90faa015440d800b0c221f2c5f582870ce224c43378543176204d433e86830d02193c0f78cf50242048c0788700826b1fb42028391148e25bc0da858d011e0b0c1b28a51115d037640e80a90faa015440d863f0f7a2fac17e80dd0cfa1a0c3408135058a0b7417087e10f5a0c6c1328ad7070619c433783690e0104d600584d10c0204d4327864d035e069c4fa8c0308ae00e412a82c3005e33540478d1103620ab43fd8113122e14ea06ec7bd0faa206c308852301ba0b1416e82e10fc21eb418d826515ae0e0c3af86a30cde27b41b383690ce2221437f86ef14ee1c2c5148ac910b9037600584d10c0206bc0d38c05001e115c01781b100f6037445f82ad02262a8217ec7bd103a1f5440d87cb00c60a1c1678321053e29543fd806f00ce24c433784e9153229aa17ac5630ac21bfa15ac09115c109ae28b882084ab13443008135034e0b0c0e2c097001d06162f38606826b259409a81c507290156054800b0c6201543f682550c0206bc0d38c0508ae1174017800f0362037403d81850ff5096604782b884ab20743ea863300161f2c14383210c021ef43e582cf03120a720c2c405030a016a0d8c0870855027637b8773013906160478c42826b06144b2412186420a1c17c40ab85b2004c0498511023e02aa04ec41b083a119c25d4055836202a431886330d2e18443ea881d102e1ef43f68135037224ac3428055013a1b2423886670c860be417e86c101e2048449a409d880a0c4c191831b064a1f8416e82ab055a06240d7805d013a09543d68ae30ff622fc621812911cd09560498c4a813b1f8441680370dde1d4c231826b188218bc3d64055837206d43ea836500aa1b242388667013a023c09382c3105a0b1417086ef0f5a03ec07b88d0813b101428783fd12c2137c0958a1680ab0d940da831306360bd43f0886105ba22fc26e84df05860ab45718a1700aa045c04e41b1815218cc29187d5194a207440b87bd0f960a1c19085a7059e0a7c4308931145a13a45438ab8834b309c62d40e3982a14ea054c00b0152038c30082bd0202069426881b110861b541a4802f08ae20120d8c2310b7626bc36a41a58c661a9451d410187261b32071c101138602a40058601057a205c080881b0cfe1794308863f0f7a1d544208607081a102c0718c93108608c436782b50611038e15e87cb059e062436282f30bde148c2b78a550daa1fec1898349068e0a94017806f08c619740714101815218cc0058601057a1d5440b85e5036206940c088430d9a1b5435586a50d5a0d24017847f089e0fd408041b18c2202a45bf86330016180415e87cb0c621fb440487bd0eaa06c411886d50d9e2e842a185750d561a9400787fb108a09544e4825884ab09541fac37b185109661d8848108b212941fd860b117e285c2cb88e682030c4412c8100857b229c0d7884284ab06c41188bd68153002c054844704aa134400782bd0f620fd45ee8cba87f32e1c1854255929e083c12a845708b6193c0d2802f0d26037c5ee81e287eb1ec43e6845d0a5e115c1fa897a857b039c1fc884b0a8216ec5ee845708b6))) (q (q (ReplayFast.packedGroup 6 0xad43fd805b0faa207402c80411022184429183010c6e1fb41e984a70d390c0636f87fb10221774308863d060205943d688bf0d8619cc33a828d060a0e3448483cf00d60c7c37f43058bba1b0c146828f0ce6158c37f8767060a1bac32f8b5c856b016c3ea881d0a860ad449887ca856b150c3fd805b0faa207402c80411022177415a86c9037f0c4c1ad863705d206fa1adc8090ff6184451088110bba19cc19186ff0f7a0ff465083cf063e0a3426985f0863f28a463a86ea856b0164020856d10a60ad42e58ca2856b0164138827d0ada214c36f804110221774308863d099624040b285c7003a002c21a83fb0c0e19f4656405b903a016402082b51106212c02d8ba9184e1abc00742b58a86207448e881d00b2010440885dd0c22002c32f881706de316c4ba80e70416003a032c8110c22197c2ee86730f9619d43dc87ed0c6e1ef44938195079e293c03242058bba184460a800b0cbe205c1058207063e0c3a0dfc7ed179a243202cc0411022177402c8205037e0c0c3ea8313056a1f2c0b38287146a0a7c3de805d0016305c28287d50fc21f2c30888ed0c6e1fb43fd8a69101212bc2ab8758856b010440885dd00b208140df830306261f843088a6906aa0d5c4048c0b00160d6c29d8505026a263402e808519960a9c00787ad022e2fec0b782d702a6029c1c58385046e0b0c0da82b5113d0d6e102805915be010440885dd037e0c0c00586cd0d5611fc21f84630f8e205c534880905261f5418987e10c221fec1ad8363901218443fd88110bba18dc3de82d50cc632141dd855b145e1bfc381871b060a32840c68a2909e61b0c147819300e20efc0a98409070a0da44164305879e139c361828f051a1baa181c5430aea15e4421856f15be086425741bf840a0164020850b00b208141a483471816210c425800f1846002c1a280410a760d8c29b86cd060a0c0c072863d089e1a9435681bf007d142e6118349068e302c421884b001e1abc1a281670fc2142c5bf8808840b016436982050daa0fde3ea88090fc2010440885dd0a8615d442187fb043212bc2e486610c960eee3088697082a18dc3de82d5190a0fdc1dd8151063216dc2d9838487771bfc377870b0ede052c1dd44af901218443fd87d50fc21f2c0b38ca5062a0a1c422877b11da28fc31b88e1106e063c3f6872b095e1ec22e4c2190faa1b143f085c90c971ebc31e45c9901218443fd85431022177434b84150c6e1ef416a85c907aa10ac65084f50f5a062402e89328b93150c50f8b7302a20c642db8385090e0d9c2d9c36912ed081602c820501fe1b52285c6111022205c33187fb0cc205142ad870304aa18dc1adc7ed07a6142a12ac7cb10221ef46668195079e13b454282a103bb0a2c3784145902e184440886610f96198c2ee8697028903fe40b87e1008220442ee86970c22150c2ba8579108615ec2b787fb0432202433080ff0f96059c0a2c84518fe1fb431b87bd199a065464283cf07ee05143778b570ede165c2d940ff8ff60104408866104320bcc362829306b603fc185830f06ca08a45c482c5070a054c17087ac81ff010440882f30ff60864330829306b6177406380e701fe1e5c31e40ff8526184410c82f30d2e105431b87bd05aa32141fb825502a203fc1c2805d06ca077212ac6ff0dde0954385876f025616ca1fbc6850c0e123432d435b95fa0cda102c05b10861fd435286ce80b30104408881d00b20c4c32f8817040a094c1fb835b0d92150c5d485370016172428281350cfa192c154800f1916061a18fc53301ce31dc0074205840a207432f88171752212c007820f0f0603941bd8310840b2c2440e4059903a1f84020881100b20c7c3ea831b0cbe220c339867507ee139429d80c7040a202451086ff0e061bbc389871b0e9e1a2c3e58167146a0a1c14f8c6714e22d82345c53708ae14ec5d4800b0b921aa43258505026a34343484205801608143c843f78082204440e87e10faa19d4339865f0ff62edc1fb86fe88970004146817305f20bfc1b480d287ef1d9c3fd85dd0c22148c45f8b3510c60a3c146844b0dd60f3c20583be863f010402c881d1106016e4258ba9001e083c18f4059903a1f842a18ca3110a1f54345805900b61e0c402800f08b622aa02dc0e500b6038c09dc207061d016e072830b061e04ec107800f00b6150408883f6900b1e0c01f800f041a2e82345c2710fea081c345868d007e039418747f5840e016452289a8849f093c18545bd8b7a13f23f9c68d19591f8e13b868d0b85172e13f85cb046507de28a81f686c30e544388c2710a604141028360894f129c0c847db8d1a27723e7cc2706e20eaa275c4eb0d851d66143818f0f7223f436144af895e1bec3ac47c780161f1c26847c984561b523e3c45708fe1aac36647c582a601c2395c6c30e5617da3e1c29909e50e5626483948f830ce45e747b987a62f923d8c4f509de01bc47d47af83521f423cbc1a919211e4660a80e30a6e115c34885048f0709b401f868d14f508ce36f88748417117448783c4826f015c28240d98a762ea413d8029005a002c074800f01b204dc096819d0d4a0d6c1d682ef16e21412102c02d0ad621c45d4820b199630220cec19d040a08ca3acc015083d172e0af85cb183a32b23a6c2ef02ca0eba38cc6df02be21d2357c457129d016622e826d0522) (ReplayFast.packedGroup 6 0x28a42fa84f284eb206c4218219101218443fd87cb0a86211404f837f1022177445f84ef09e20f3c037886304aa27ac37786ff0b2e073c375882d03762f0212ac9ef1229073e3418699039e20b20e5c0b30082016407386390c761b9c3f0810902ce002c0e5423780ce20da0e5c1090f96202440884150392072c3d68a57146d072e0e587fb0aea07da0e5c8110d9a206c08487cb0a86210c1c9884504321f5451f88ed106e063c09bc66b0f6102ce020881100b2206c07386390166095441340b38082204402c881b104e010402c80e70c72206c3f0856f001604dc26887cb02ce02cc3fd85a710221b1429182370faa0a1c18a88ed147e305c1cb8067106e19ac01387770ace244a0a2c0e70082016431c863b03960512135c4c50869095636e856f001604dc62c42378ade002c09b8c24845f1b0451e42058aea14146498cb908ae342a0cec207107a09e40ce8205001d082e3df82d10f3108161038ba083ef145c27e41cd846208bc0f241458212051437341cb869e1b542bc8843036306a465b41458ade002c36a856f15be04de26282fc826b1b9c084cc010d9903fe0d4802e81cf010402c8cc481b30a642fb4065804e1ddc2b3405b8212042c156405980b626f406c86370fda016c02c858d00ca15d436a83130016039c3e5816718f61b0447340e780b601942ba88f700161b6406c8637020d01963f080d90c6e1fb40e4805b00b2163402088110bba18443fd83d314d220244868b73144e088c37f87030dfa01943e5818f145213cc033806d1675019602088110bba036431b87ed0ff6016402d8a6910121634513890d04461f845b987030e721bfc39481c90a460a4c03281990faa039c485844a81b3016c4de804100b2016c31e8a69101210543de858d1022177430887e105aa002c06c84e50aea141436a84fd00ba0c4c28b87ad02a6282c3af8a910b6a02b40538127046e07340e585f70c122acc2448a1507ad036602088110f7a1f8402d863d14d2002c06c87d5194a1dec07387c70daa205c1898adf0cc20d8c263843f08fd039e02d80411022177418183f681b31f84020805900b618f453488090f7a0b54308858d0ff62dcc40885dd00161b1434b80650f96249c0ca846f079e039c32080d903620d945d240e790221ef42ee8611124e11bc16a8817028a198c12a870281b3162c27b406580b601641a288a7108614bc4d880fe80b701642c68041102217743088523103a019431b87ed00b6202400580d901ce1fec09a87d5129204dc3e582870cea1b0c50087291206258449484df00961bac0bc8cd2826f0ad40834135902217743f6858d120625840da808f01d30b8c1b782c281cf15641e9890d0d9213d40c4831300ba0a6c64387ca81b3019431b87ed0082204440e85dd00b62024339800b039201642c687e101b2139407387d512920c6c44285430cea1c0c377871b0e9e041c3e58167050e319c361829f009201ca073c6110082204402c858d00ca18dc3f6805b101220742ee87e10016039c3e58167065619d448188e712522c8426f881481cf20442c686370fda207433987e101b2041c60a868f19450366404881d0ff615645b983d311c6246433a8703192e13d438d80a989b201c202dc06500b2167c2d0803f04ea18dc3f684050b1a0104308805b148e002c473867d0b7a22fa032c81d00b2010440885dd0c2218f403287d501520c0403180d903ee002c07485051946021c321820b10a600bc007827d060d036640487d50ff615641ad86c8815301943ea881d008218f420a87bd00b2163440885dd0d2e18443f0831b146a1b243e58675001602a4404813701b209ac3d640a981661f5429187fb117e0c12032c0410c7a10543de881d00b2163440885dd0c2202a41b0880900ca139407387cb032a0b3c33986750bee2acc4cc898281cf20442ee861106722674102800b026a168c24d84a31106082c32a800e80cb0bcc02c80411022177430887fb0ab2002c32f881701ce1f2c167806481cf0ce44ce838d01ce082c3c1800e871b0ce462d43618152010431e881d00b20c062cf85a1099600fc13b87f3110502a6020863d082a1ef440e80590b1a20442ee86970c221f8416a800b0cea02a4404813701b21eb413585170f960cac0ca82a500ba06fe471854309fd036648c81530aba157c06c85b4826f16342ee87fb0ce615645b985af01b31bbc3b784b9091216ea054c7e1103a02cc2cf85a1007e20442ee86110ff6220c1ca80d9170e02a206cc8110ce61ef416a87cb124e238c2768b5281530e54106830f0d2614d43ed405b8b3e168401f852f04e21f6c651405980b226f4020881d00b61f540df80a900160c043e589311106150c3c880d9026e14ea180c041102202a400581bf00b6207402c82b50cbe205c345834b0f210ad61748c1506961b42054c0a9037e016c3ea8059008218f403181f71946190c429868a8467145c5ca41f78082018c40e88110bba184460a827d0696002c32f8817041603a4183800e81d30b743c540a9837e016c3ea881d00b2010440886df0ad602a431e80e90f9608cc0fb87ac84670a1c19085dd05a21b0c3398c17158e23c442c86ff031e23fa074c81d01d20d8444140e98e3208cc0b1856b001604d40748870837f016c3ea881d00b2010440885dd0ff60ad4404855912621b240df87ca856b)) (q (ReplayFast.packedGroup 6 0xe864b1815909a613c415fc559103906c631b804103610aee04b801b05de02ec13985c5055213da0cec2ef00361ec40ce802e8363056415f83a113c9067600d84c7086e0f7400740b1812e11b4058815b036102c615d801b01620674020843904f200bc25e844f165210f221cc09700360bbc060804100ee02c40f584f70302003c0d4840f18f200ba0cec19d012e11b40a1801b05de030403b808500ba233c28485d910ee10e22ecc2ef003609fc26081eb09ee10ec0c0840f001d142631a863708731d3c0ac82bf07421fbc2848b468577067404b801b05de0304042805d0576276c24f84970c6a18dc35d8434857f0e842d887fd0ff10aee00d809708da056c46785a2833b006c1778097018201dc04280b106ba003c236815b033a103c0d8cafb007d067600d82ef012e030403b808501620d74007834f033a06c4017419d87ba10d423d86d481630bbc04080af82c2269204bc2bb0c6e18d41778099012e06743d9805d010202bc15f85d9087202c435dc3c7110e258a21cc4bf098a00fc1ba86ba8163006c17780b10576025c0ce87b3010202bc15f86370c6a023c21a83fb08710afe1a78c9d03be0afc1d245d9833a0aec02086370c6a023c2ec47b3833a0aec02086370c6a02c404782ef0036269429a814302ca1d3a0cec0b1010a140c0ce847d04651d3e0ac874f16721fba3a7c15918862ce41fd87ff0ffa2cdc4b685b68bb3258c4ef89148873310c4b143a189a61764278435d833e0d3c64842bb813202c4177801b05760e8421c803f081e025c1ae443985de006c3a742bb81620bbc00d8077010202bc3d98d11057610e4207803f0e9f09cc3a747b3801a0d7215dcd1107ba214c017827905751aee4298145005d102625e8436856715142c7840881630bbc05883010a2e14643d986bb05660c4c1a7896302b22ccc40e47b384fe18dc27b86bb835a02c43d986bb19891ece05885348d7718dc16045d98ffa15143ff42bb83d60aec1d245c5807a00e413981eb113a0e921d0c2ef0036269421d843902c211e41cec85318e600ba1aec00f0697067c0e081e885830bbc00d82ad055e06740cf82c103d609cc1ce80bb013200fc04b800f081e31e2160c2ef00360d2c16080ba86970bbc15781d7033e0ab41a6834b067206744658877003605940ad83a1058217140e18417007e12f41ae8437094217621aec35d180a1aec40945d98c9e1acc409405f85a20a2c02f440992262d1c2d783c70811126624c84a30bb111de30081af034e301423b802e86c71fec1b188108d23199433387028c2f1ecc16c879a80b3056c02c431d8d2213ba17ac67105ea185a0f8c6eb0de21bfc39681f1063a034c17f47e98452084a3f1c1ad05da0aaa3efc40d0b2a2aaa3eec05d16351f6e1e887008f2b1e5440686230fd11e5631087948f7721dc3dd47218bfa06ac01743fd835a0ff43e8446d85de26d20fbc1f70e41119e23684670b5d1f6600e84368fa7091c4fa47c78c2a200a3e2cd0505fd1ee613c89a28f6309ec0d481ec8f33184c30d87e68f2f00bc36a82310bf91e2e165878a8f2b18a43f3479384f61ad23c8c15b1289189631186250f691e2e195829e8f072fdc1a08229061d1aa63ee8be90fbd0c4635483108cb7196c3fd477b92ce00ba3bbc3eb18451d8661383a88ebf1d7c3d5424b8496091c327426f84de1f3a3afcab10f511d6603682a28e9f070c0f5424f849e0c3a26bc4d709ea009c3b283d88e571cdc0cd47198daa11fc61146d3835e17f2357c4c7086d1ab65c38b89055a06bc040802e857b0af4355c601001617f2354cadb0425061620581848d3b1bac3b084ec8d27156c0a7c14f0b6107ee0fd86ee8d2308dc14e468d96e61f142d8468b8d8624741dd467f8dbe09dc34686b28cb723a43d6465584f206ac27b464b8a32132c4d542c78dfe1c0c375873900ce0a7c15182c70335190e037855b09e118ee03784f08c2f19c45c245c5803617122e1c13f0b85185630a89a68c07135461f45cb91ee23622e4c6d9117a161436645c78c2e2d5a14dc66d0535171628b87d28b8700e463845bd8b8a170a253c5e9094d16ee2e287e28b671794642458b85962c422b3c28719a514d616e88ca8a5f13ec5c6450b87862da227fc6ef0dfe20b425386ea89ef0bbc5ed44ed88de0f62273c369148113662cb84af829616c2253c68303761822225c683163e182221fc681105910c60228b6088130fec59f43fd8c062b7a1fbc1ad0fa10efe26f88fe82db069c2fe41318bfa17ec674810396d627d4329408b822a04c40b6405780ae040c04543bb8d822134156439788f61aea1cac03b0f290e4e33f8816871b069c300436387a61fb21b0c18911f10d6e155818910a90c160c0800e846f01bc11b4303893a1182180c1ad16490bf61aa87ae856b1f643ee4275862a0a7a0e5c64f04560d7a0cec2e919f5051613c83a481cf0b3c3c940b382c6175a02cc2ef07590106020805918ae072c05980e700b2002c10281450f96072c05980591036010440880e70c761fec13a87ad00da0b440ce8c930faa0e5c14388f1063a0a6e335829b0dfd06763e587ad05a21fec0368b510a8615e442188e509ea21b410c819d14520f543ea88f10dfd09d60a281cb0166010407380590c7218ec469827505de006c0058cb90daa00ac17e83a108622eca14dcb510542) (ReplayFast.packedGroup 6 0x1b3c284811310021fec0b58313184618443e5816708c6214423e84ef108a13c43268aa70c0201bc33e86350312013c14e82630512233a469c6e713e2206c41087fb020205ac43c84ef0f9613c4037884510020bcc3678c2308c6197446785ed159d234643c87ca919f1bd4381872f0de20ed458348cb8b5e12b4530852691870b34364881c917b03d407c80ac915708c4087802e81c706840d5802f156a038a454c4c5113b0fac21e450b8bfa040c2fd850b07d60f8401e89f51129226e28084fd0106235241fc085107d1cce3998156912f057c3a748958c9e194c24e845e87eb0fd4184482f81260244417462d8c5a1fd205ac0b50bed0cc6198822315a920fe15781af158a0ab2218c073000210c227dc58906aa16240d782b10b1206bc27d86008c971554381443f8d0610fa286c4db0b36024c28643c185da20fa1a5c55f0d91030600d834b09961464325843d078201dc0e280c08483182c120860691230b84571484780f2030217bc58f0a921b2411284db0a1a211c2d886c30a52046c02686ff05ee31ba445c55513251a5635989ad0d29000e2a78002911314645bb437586ea33e2340c6df10a60ea41d3816304fa00ba0fdc5af0b6211ac47941cf8d021a640fd81ce8bff059436f85fe899f0cac58c4497921213bc4228ae88403133c01d849704010b260c782c915a1221e23889e890eb15d468a4871892208e4385485d89aa14a4293830501a200cc224485783561612401c56302b1000e0018b1689d70dd41bb89ad007d0b2635e86c109d5035604d80d519fd01fe1648802801f01fc00740db81b6003a06ac0d5001d0386070800e80eb01d4007407980f2003a03bc077001d0b4e1698aee8f431e7c3d08b190f5512be2a284ae9053006c41443af80ba2c5a06bc0d703c509261d782490751201615f880884e309c4402484d82da212e03d82ac8ba7059428c85d284930924624484781ea03f42d84843810a24ca41fc08515d520f60a885b49067043c11882a906b120c627e83ef1849208660f86cc8fb709743ed8a388fe71fcc3fd44418886110240fc4db100120563ea82870f95026e04d800e9027059436f83ae850718c44b34227808217ea046c3a5011a089c184408d8506091c1844009821e023400481c6901f09dc640480d8bd21b0c0bd860a8fa71614453410d8102043223bc08105c20ab2089c8790d9a1b3c42b811308ed01ee03d800e8d4f214423e8aa68ca30b9c63045d18d621acc261850b0fa61942099c6a70d4a176c09985d0900b29e4549429b80da0b44336880509e622a4360829a900b01b41688b510bea017c15280fd15cd1c36386864e90070cac5d647ff88fa140a3fec37916191fd658a87e086fb00ec01e837c89bb099431684dc8fe715144004169867e0c2202dc05b02d11fbe107830e81671b7c05947b38bce28623d8c58118991ebe2fe85fb035e22221b9c373007d1e460ef83ae8f0b0ba44eb8853057511ce239864c8ecb0d8c64c474f984e0dcc1d5446d82ca11b214dc0fd053511b628c846c8da3089c14146bb8a2629b2216c519003610b235cca8315a519de04286458a2a0e82301c18f00022d4414e80f913f517fe17788948bb318d441145098d9a17ec23e88c289ef1a6c1c544dd97b228c451c448b8026027221cc34507ed10b626586370875109613f86370d71102613f86df11350f7626289be874315fc280436189ba17ac361435d8a2a299215fc2bf0ff5056603584f0827b044c300847d0786340c017400389aa2c64277822501f211bc37f86f5004e1c743b2878506ba000c0388297027a056436140038006011c5d7435d89aa13bc23783d3079219dc09e8071008e011436186450c0504f6277846f108a04f43754305800601143018abd09161122166c9d310390b063f583d3101d05ae269896a825b2b6c5ef830a8217042c096816a85771b44017427995e209ce335884683af06bc01741b183120a920a7c54b029d06763fe87ff100e15143fc415995e20b3209ecad1051219dc2f686c2816b0d8427940b1827a168a04bc5d90162145c04b8159069e06742168425016a1ebc01740b585de232c57d807706ba003c05a834f05de32740ef83a506ee225c01f419d82b20d3c2ec80b10a2e025c177801b033a09e4139802f036201dc1ae800f0576222c0eb8377058506c617788ca833b056429a85d909ee06a401782ef003607ac0ac834f016201dc05a83050b8a142415d4159812e0bbc0ce805d12fe050c18080b10a2e14640d886370082056416087f90ffe151446242c18ffa277c2d842bb87ba00fc20784088363067402e82c0833b223c04b801b05de06c40a180bb00ee02c428b851905760fec1d085d905de09fc31b8b93033a13dc0068304857706c405885170a320bbc21c81b5057609fc5c942bb92c6056426984f10b562aaa0d8c0b10a2e146417781b107f60aec18083a104fe2e4c0da8439887210863098810857702c40d88421084a0fec28c82ef003601dc05a82bb0bfe1aec0cf82a9001e103c01f850903d609fc3708377075114260eb85088d770bbc00d81e909ee06d413f881f0873227c40841b1911e02c435d80b500ee176428b851905de006c0d8843903d613dc0c082a9033a1b8448046bb8162145c28c830103620b022ecc09705de02040b0897e8a130ddc3c8443984fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1b2407d895109d201241dc821d15020bfc091852501a61cb438d83bc8773012427480fb08e21bd438e83bc844f0a1c19082a30d9203ec4a8822709d201241dc83bd85a201ca1dcc3210d9211c438e86f50cea2042113c32112a20b4414388830c820c84151881106421b2407d8471050e19d456886f50e0e1cbc38e874b08622d842a78226847b206c0bbc321050e1b2432c867108e20ee427283db0aaa05dc4a882a30dea1c1c38e874b05a210c20bbc3db0642196433886c908e21554383874b047a033c292873b0dea1c741dc84e50cd20a1c14986c302ee07240318135102218ac535829f077a073c02e843103f625043f643db8772139419086c908e219c414983db03920b3c0318a87088f169c53b43db87b619a419086c90ce2196422343b9877212b43fd4447888e03c42b3823d02e62c2c3a444478cd20c8436484710ce2196414386f50e0e0924397873b0e961b0c0cd823d00a6111a256c3db0cd20c8436484710ce21964143826705ea1c1c39487130e7608f4113829f059e066c000844782e6341a113c26706421b2414384e900ce1b0c0698123044d0f6e19086c908e219c432c828712a20a8c16880fb0dea1c1c381871d0e9610c4274806716621b0a113c121115e089c0be43b986420ed658c87fa859b0c84364855508e20a1c16683b4876f2a8c090423d86420a1c17d8567047a2a8a1dac2490d850ece19086c90aaa1a442388321050e0a5c16686c2852f17b43338296863b0b8c0f642979436191c14b42cd8a4a288c0b98566852f27f417f4249844631440bb42278062034a0bbc5f302ed07ee1f685130a05073e1db8a4c83231b7443e41558f9e00fa0a7c61d0f7904d616787bc82030a5c4a640f5829e024427f400b90362074334881b1022002c07a882300820b34400881d1012277c40f89490ce2196433782f70bce232a07ac00b1022207440d86710cde20243fd880501ea18640e78041100205ac4618b170b2613bc07c87030dde1d8c21f813481eb202440d87fb100a013c40e800b0ce219bc2d785b10d3e1a640a180f50f9604043d686930e061d8c64c8135882a13b41dc83b30c0d0406027881d00162044370809705d632641e385fb0c0201041248313118503d640487fb082a03d4133837f04a903d603684f104ce135a071c3b50891002e40487ed103612d4314804f0dc2207408083c7083e2044338866f06fe002c36389230b6e163408f80f50dea1cd40aa8013014a1ef427a87fb07ce0fbc4ef80e30d55002e40e881111861aac00588050d91002e40e82f11012206c3f688c31022013c3708101001612d431483c7083e19c433783e707de07ec3d68191026a1bec3e589950ddd07ee0c480130f7a21dc0d581a10f9600bc1688859156a06943ea4191809e1eb400a81c9026a111c652413585d61ebc1a68ae28203204440e86710cde040411382cc820320243f684b50c52204440e837f124616dc0a1811f0d920c4c07a87030dea1d8c39a8155026a1fec31485fb0c02062408087bd002618bc20e848d0fb504d640884e507b617ec30080130f7a04060f08790809f0404027881b103a19a440886710cde1fb43f08135032201040e7c5fb078e32620c8c8050ff620743f0880102d61b24277831b065e1bfc3818b170e521d8c58383b507b104d640e8669102219c4337880907da176441186010f7a1844020818905aa099440082cd0d920cbc0e881cf03722b6425689d90b2607ea080c04f103a1f8440d8809020220443378671026a1f2c0c886ab059a14220c8c81d0ce219bc4048629096a1f840d681af0f7a1fd426e87ad063a064440281ce863b2074338866f10120b340e74191810a305428283c7032104d64048415103a0b2c195813503120a9414e899911c6017414587030a8620142ac871b00e6140404f8520826b207419586ab11850406660804f8dce206c4048101009e1fb418e85ef0b961fec1b181350213042440045cb8dce30d4080431d9022044c18e83930c5a251c3de431d821220041e381350ff613ec1f78c52826b1514259404f8202013c3ea86e71036202420a8135063a204408988170b961fec3f9816b0c3217941c984ef0d86181c146828f07661a722e5c3ed09f6141444986d6863b0404373831d186a1fea18ec04f0faa04d4400810105261f84404854509aa13bc1e784f104f20c7435f828f063e1c5c2c7868c895f164c257431d826a2024400854517e109e62f18b80826b04d4080c04f0faa1f84373881b0f9632940b3881502021fec476831d0d9e172c4ae881110ea1f844048315053e277c400854709b629cc13c86c28a13277c491431d902e013c37387cb194a059c40a81010ff61f543f0881b18aa07242f788f71002205c18a83930c3230bc27184e10cba223459086e8820307243ea87e1062a206c27288ed053e0624033810110221864415831d102e30bc32e8a290e550c7636785090c021b3409e831c905720440c485e902e2210430488170cfa142430086cd10560c7631a88d682031f843ea8a3f11da206c336818f106e27c409b404f8dce0404410816b0ff627c4027881b102213c44608879063a011c2f848c190421fec03788d090f321e40b3431d8202208440888c102d61fec27888d10cda0c74360828915ce13ba027c8d3102e1b9c4f882f30fc2206c36681010b96) (q (ReplayFast.packedGroup 6 0x52e3818ae70e36172a067c14b024e0e1200bc627019e005c1c081d487a71b5418482070b1104de1e985dd0c2612d44868195032e063c09b841f053628bc3ae461f8cca199c37741b38c9a29fc35a406f86720ac415682e90365008e1658023065228f403782a50d820a2414584f309e20f4c1e480f70dd60e2c39b82650335185e0d487d28c130a3c378460782521df2093c127025624522f9c3eb0c6a17ea2f6c6630cc21bfa2f5cb8707de18041548504813b1c2c59e809c81cf1454170883e80fb039c03e446d81ce11b22edc4df0d8505ae13f816a86e70dc41b943a584fe0ba41d3434b8ce61bba097c05718b5016e45e834a80730b741ba83a500b604bc01c81810585174e43f846c8a7b059428a821d10a632a225ec5d70b1a24820f5c9710a79043628b810d046502be28b80af03d6056c25e433581f20cd22e8c185137618240b888f48b9713cc11d807083ef16344ef8c1503ed01f627e850107d201f210dc21b09f218021b6c03706d905260a484dc8b8b177444f824109ad133628084fd01060fbc3cb405580aa185a08ec69b087e0e0c08e838a865f0cbc266408d82ca0b8419c836f07521b7c04645b7806e1d4a2c9cc230daa215c2fe456785ba132426183750d01159613f874c8a4b1bc43b441118222176a285c15d0132030a077c71b0e1d034602280ef01a1080635c847904010386070830a8a130f542a689128a0f1c2c0a68272892b12dc013877289271bac13941818302071a1e1c3c30bf510f6033883a8783124c3c942e78ffa00fa102c69917f106463e387e4819303240c888df103620243f6893b16920f1c10288008193237c30880c90f2902be04180ae819306442fe85fb07de0f9c4368875112a1b541148588800f1afc144828b0bee001c06440af85de02ba086c01b05da04341e041bf86560a9456a805d0bee0f1c0df41eb80360b9c24a803f038607ac01783e9087a11ec27e44bd813220a224ac01b05ce12f4017849507be07ac0e081c5108d07ae0f4822d03d512f61f484bd087913b61e38912818318dc06044eb995a130c2648897007d13a6385827289bb1c2c1db44d78e821c3a25fc13f17d912b60cf8b2488db003c28044478afe1b520ebc1d7196d07360e081cc886320cc30044098a2e141a1edc19f0f810ef65c3824e87733224408426d8462068c170826c876f199c33286fe8767069c5664321972a1c5404287ff181d0c7622a864c85f70aa415381ec859b1bcc39742bd984e0e9a151c61f11710a5e3128a1d0f6d09c628c87d884db01dc1564247848e1b42124c247074908f60b28888844f15844f4421d8afa2b0210dc4fb0a0a0fbc56f82b0834309fc1778b92833b153c489418b90a2308a0bbc515188e020c3d8417382ca0b8c28c863508da006c4d28655013222a4017810f0222171401f84bf13b6174a0b5c63311b904860428bd30352311a078c34f1969039e1ef84fc81bb17f406e86d30bf6040c285847519d2162426840dd857a0372069c22b0b09033e58e85b0817f0bac409405380a615542a9870680a71b2419786730e0d01260178581113101062f2881680630c84143829300621ef409a806301ce0a7c408805d00a601044788a3f0f5a1fec28a81fb00422afa020c05306420a1c01887bd01ce2044024818b145a0a4c0318177008202fc3818a230d860a5c5ba40bf8a4604d414f805d08de154c23580bf0ff605ac27740bf8f7a07ec30e87ed004228e43d68515157d010601887bd01ce20444008041140e0122029c2930062018c2d38321050e04d414f80490f7a062c51680e702ee1f84364847101f61bd45ba87750766014c2b285eb058d00c614981c901e200c40678167017d00c607881c900920c84143880910d21b2411184710dea092439786c301a600c400081730f89033e0bb881b04fe03c402482870dbe068416887ad0bfe0dd41b289ad024222bc020817304362004067819c834305dc40d804903120684437881083430c84024817710360a1c14f821d008a1b7c13f80f1032e063c0ce81a10f5a13ac2ff41a1850e01240bb881b01e2063c190829f043a01140cb819d0312102413f809f03410876190828701e205dc40d804905f6159c1b28173043617fc3d68ac7033a10241b285ff04fe06240d0c01f063906760208633100220443d98a5c8247144c5bb40f182ee206c190828705261b2451080f1150e202417d82d102ce0d942ff87ac81a70c843648049024222bc0b985250061014e02483210d9211c411186ff050e0a4c1d986c300c628a422340318092088c19086c908e21c1c3a587030e721bd439782870336197c5b0805301a600c409183b6817f0a1c02483210d9211c412486c30446169c14f84e914ee012411183210d9211c4166864a813702ec05f851900410126143804902ee0c8436484710546089c2f780fb013621845ba409b850e0c843648a8101361d642ac84e50cce0864113823d12a21b1416788ed0f7a18cc0ce87a30f4e1e843cd826d0cfe09c401f419d86ca06742ff87e0833b1564404409b850e0c84151821d05fe01140638a8102460d9433382270d9203ec11e805d12a21b1416788ed05a21ef403987170e52034c291886901361e7c3eb85ff0339026e31982f30bfa17ec0d083e719fe071404d87a30f4e1e6c60e86df0ba1012614383210546) (ReplayFast.packedGroup 6 0x10cc56f8587019607a404282b5068a210c1be810a82df2d24404410b88662b7c2c380cb03d205bc0858199901205d62c784db11ce1fb2085c0cb05c2210c0b7843315be161c0f48085056a0d5c1a2879b033214141cc84590a6e042c4c685ad12b602ec16181d9004104e629f8139183105be33b80ca81d705d421740cb8fc205bc065843315be084420a8463068a0c4c07581f90f5a30d437387d510121a5c1b384e709b6163c0a9895f12ee16d20b7c0cb08662b7c10883e90b0e0ad41a2831301d6141402e82a70852115c229800f02de1f840fc836510221eb43ea881710120d9c27381530c26029c047809105862b840da89368423032c2198adf0b0e0d1418980eb0a42174c0cc87e102de07e43d687d50fda20241b3858f168e2ce44948401105d07e63d68c5d070906662c38211050a1402065c43306ae0d5402485c908662b7c2c382b508c60d1418980eb052613ec23a8c570c821f843ca881b0f5a138440887d50fda0da41b384db0e1600dc38782790e6e1d2c283838b04c609945a5819903f2032c2f0860905fd11d623a843289f710cc56f8463062603ac23a881b0f5a13840a6c7e107060e140a3814c89c31fb42008599131d11d645d8adf0b0e0d1422b842908e90846108850088eb161c3c88c348867224436a857f0865116629f8a330a7510ce2a18575086320243f087ad0b1e2462108c429042213f2204c4590e9107a604281e886fb14144be8102856b2b7c1a283ef08621412142c4570851070e27d84d108661b54015802d05522292075c0eb033f13843f040eb8f6e161c0e1802b058a210c042869b1122086c0cf850508ea0f8c0e28cff021602ec0ec82c31a020df407585a30a6d086e3f082d50f7907a61f48408838719dc22383450b9215fc3db8055038620cc0d6879d0a0a0b5c23a82b5020630da0e1c7b7005600b416280550092111c2e481c304361ec20e1c01f0c721e8c0f481c305091e762e487a90f6e00ac016805500921e743148447068a15fc0c48833035a14143d283c710c91ede1628adf11220ab41558087005e06a402a41df8d621adc0ef863c8f47007c31c81ec8f43114c007479b8cee1b9c61a421d82ca145410e40a580ba029432287ac8f2f04ac5dd414d829a2d2a3c9c791151a14fc29d847518c51e4628085050b7e11d429b41b183621802109c86d0b0e1a7201ec45b0a6d0036006803d13f2084a3c7c9e3100d0446017838f055a147c08841e783ca079c31b801e8f0730cc007477b88ae194a35cc557139a18aa2abc45d0c990c36386820713620dcc299830c828b155c35c407582ca1d741b980750676051203ac16509da1dd422b8c2700ea00ba3bacb6b007e167c29b475d88b626c43a747538ea619323acc64d17e61d4e22b802e8ea331ac46386dc80eb037c3f7811500ea117429f474f89da1d3622d87498ae214da3a0c4570a6d1cd61a9877a8e57037c29f40f58b1e03d2390c52f0d751c761c9881a8def0dcc18546f38a862c042b646e9825a33fa36ec62b0a751b5e063830e8da30b84356469597020c7a276c56b0ade00ba250c4ed04e110ee21d84a115b9127600f87b9005d02ce36f84c3093a02cc0ed416b8dbe05aa128c27704a21ada298c4c30ae2175a230c56d114d0f0e31986df04fe057c46e874e83eb0a0c3698c4082ff07d40bf42578c661a54359825704a20c221e0c5310c561b544c38c22860718cc463830301be18ac1e185fb096a11f429b43038c6614ec2a0857b0af20f0c2308303078200ba35cc46f09e91aae2bd86aa898f131c44e46ab8af200ba127c30f049e060a34fc6db0ab71b3c366857910d905662ad8158885314dc67e853e842328cc4a982110a750e66519847512fa0e6429d84d1085204144ab469d8a2e2262188c3110b5a14ea34dc34511211a662058aaa8d271b0c55e828d13f91a360308ae68cff150c36583ba8cab179458f8c828c97179434288668c8f153c26a893c8c5f17ec30086350ea9082e14982d1041600c43d5462d88d61a8a305c56d0d99135e305824109ae00043884603841a0fd22d2c2890c05014636080508a47148c2d2445f8a46117a075c52301d514fe29f88008a7714ec400462b994e20022d0cab51001116622c88008ae715cc40045778aee20022bdc57b100114ce29988008a6314c440040df81be2002072c0e5100115d62ba880088a7114c40045798af220022cfc5a1100115c62cf88008adf15c4400456d8ade20022b5c56d100114be2b5880088b7116c400444f889e200222ec45d1001115e22b8800850f153c42e41f1850e07c2100c52f04010c162a783048093144c02444b58c661c82219c4fb09690c86175832084e309c421940c185c20302313c02d0f050aee17082ba8c4b18d432a439d85d20e721eec51307b909be016826e8a6f14dc40045398a7220022a0c5411001049623b894280a3149c295812500a1176e205818504821a22271c6890dee1e3a270c2d70f5912a610683790951071e27784f100d62b9a0c1c1830fd1065e10681c680e71a5c0cb818f032a279c26a8a2309c2138c3a886f30e3a1f543f0831504d20a7c0a9815100e5172e329864f093a0fd2165c2cb15f10e062d7883d070112d628283ef09a111de3778b9c8503193c49c864d14fe0a0220fcae10516176a15dcadf08ee0aea1c0c4710dfd))) (q (ReplayFast.packedGroup 6 0x206c31087fb117e1f8400a84150b4e00641b48aff023e1ef42ee8185174a09d416f81f90169047e310826504d1006631084150b4e047c51f823b15fe03cc3e583c706ce099438787bd0dfa006452c88a10f5a0fec28c82bb003609aa08fc66b03d9020e3ea806910361fec45f87e1002a123c341818f0f7a099407984e906d20e2408f808281e70c64079838a831f1f542ee87fb117e063c1b48aff174a09cc13ac815166909ce2ee862105be02d4102c3cf03f30f5434a86fe831f072434187fb117e123c33e84150e1e1c2c37e818f003208141e38273147e29643e587ad0a320aec00d8583098a0c7423f843503c3114420940d981b2059c13a821a81b30bcc0348811103618843fd88bf0fc2005420a85a703f20ee42ee88630cda03643de8265037207740f0828481b3188433685dd117e218c20a85a704ea1f2c06c825f163e0ca40ee41f985e61fec45f848f0d0607e43e5846104ea1ef413280b7050b1c2c1b6818e83f31a0c2ee8621117e123c33680d98ff622fc59a8ad103f203641d14275868a185c3e840b7824e02dc1c442698cda077631681dc84c711bc201423588ae11fa115c17b037907e61e7828b03622b9c38781e1824e2bfa050c58d1559008e36187c310a9005603487fb10361fb431487e10b4e22fc49082b9080a04a42348023074613bc11d84190836010c050854309561b545a583130e0a1be4398801502ae0b541c5402380460d9403487fb0fda07e415c808f078e18042fd863f03c2304a011c0690ff6206c3f686291176101423482b9124204a445f87e10b4e008c1e38ce9074613bc11d84190836193402180a10a8612ac33e86d5169622e40c283130bd20e1c3788732804701a43fd881b0fda18a445d81f9080a11a415c892102521f8430085fb031218fc0d684230f96059c2c2802311da1b543ea8313023608ac1c141f980d220443fd881b0fda07e430a422b89c22d2a102c2430ff622fc11d812709d107e6202820483ef037c01741f18b3e00fa0f6cb4b0cda077624a86a2831f2bfc1394187835a18fa08dc75d0ada032c3ba84571845032e2b686d4816f166c041c11b122901ce45385850de606bc3ee40698fc2061c05b80730106032c03487d5194a23b43198a06830f01cc0418939030e05d40c741b1851207720c7c0691011061e05b80730196059c2ba86d50626308c1f7850500ba06c205bc0cb0f9502961b38a9c811305442a588c480e702940448811019620540b387cb0faa1f8418a8069053e017416588ed009e1a5c65281c9101201cc521831509ca1b142ba85010a2e1eb40a98a9b11e202dc13483670b2a16da044c0cb00d2204402788090fc21f2c05284150112136c5a3858f030e205c42f840b0bba01a4065804f0d2e20243f087cb082a2b4436181ed0516098c37687ad0ede054c2158b96830f2d1c26d86971022177c56886c30516217c20586630dda1bac3b783810cc212e2044c06910121f8406587cb09ca1b142ba818704c61eb40a9808906ca162c0c789b883db20842a185890d9614a410386d6831f0c9c05b4089831e15d406588b718460d241f4869d0a0a2a340448310831f15d441086e70daa04ac61141878aea032c36a834718460fa40fb414d847e0ee205cc38916221bfc438870b046a0ee205bc5b1152215a2052c0cb00d2020c05280b70f961f840b388150faa2044404831500e6254205bc0a500d2032c2ba80b70f961f840b388150faa205c4088809062a177c2738c7b0d860a7c1b0897d09be23b429b818f0cc216342a381f0816f15d4052808300d2032c36686d5062604141ac8957045608c4108850509fa017429080b70172193c35281ed00c62f9c3df81670549029603480a5033215d2052c08300d2029436a8c23033204ae22b853f02171ae40728c1c814b01a406581670f961f8440b881110121fb42ef86230cc6042c2c78a131672136c5018929009a2b4437887030652151c052410b902e032c3e5806902ce20443f686230cc6177c40487e109ca1b541898c2308c6029402e85010a0a14844be809f0a6e16942c689290a8e29cc41c40a590222d4414f891b0d82239c20288630b2e1712041c04f00d322cc06580690106144c1d0805d0f961f840b3881504ea1f52041c57f0a2613f41f48c2480d3042c2bf80690a2a0d7432284cd09fa01e404185f9185a1ec43e4818680d315fc0a686d50626032c3e587e102ce206c3f687ad102a31ec30c8405053e0f1c034841b0832029405084ab09620e141c5851102562d2a0a6c10b0afe053428a8830829b042c2bf80cb11761b541a38c2306920fbc3d8814d0a09042e08585150afe032c32284fd010607e462b86d506b208ac10841f98afe042c28a84fd12fa191445d889b03f1042e08580cb0afe111c189895d050a30241d887cb0fc2059c40d88110f5a20543ea829d1822063c4788492850b032c085844712ba043c5e383f3021615fc06587cb0fc2059c40a87d5062a31ea082c10f020a14144be853e829b20842bf85cf0b9a16fc142410b81960bcc085857f0daa0c4c61184630f2a1f840b3881b10221eb4270850d0bba112c1b6814c850b1b541a48c23151a13e455d87fd0e32114401f814186f60502085c57f02161b520a6c81b029a1eb2131c69d184908464be865283f3253c03c410b8afe308c3c989e08197) (q (ReplayFast.packedGroup 6 0xd9c0128b730272150c0ac81510b5e1224450402582321f541b383690526204430986410d2e1b142c680d30af615e40178219016a22842468acb02a21cf40128678816b124427140a9902201342ee821b05ae02d43d6858d027a0aea051c1090ff604643ea80d1174a028c05485430d9624643d682e1123e0ab2054c6410d2e1b1405b84d0814720443098ba502321f5406882930c821a5c362858d01520ee4450848d01a6165c0a881b90376028a054c58d021219f42ab80d30af615e4365802f015208e41c481530f5a0b8413682aa815312441498597015104e609c84d082b32dcc2a185a902a315ec2bc85d5015104e622b8139027902a6385871714961bfc443842b015104f62bc80d381a6134208cc10b023215e409541198ffa308c185830f06f6081c01f802f08b615ec39540ff81a614ec077c57b005d028e05189eb143d03460a883190709028e2ee8a2915e61dfc2fb83d50cf10136051804d002a01a406887e10ff6205c404854509aa1f5427884af00ba179443089f7102a0a3c18087bd0c3a16cc2c789190a4e2a54038844301dd034605180690ff60054404854509aa205c3f082f3009a218425780d10f96163c26a8527019e11140d8872c81a313542a284f100ba12bc40b886105e610e41a283bb16361ef412782e10c3a031c3d685b3157a14ac0ac84410b2209841b689fe819f135406840a3902e179407f804d023601a445f80a30faa033c45a8274819f005440487e104361ef459a861d051e0a342d98119019e2b8455541198b2e16540f0850f0e2205641e68317169d028e07f801510121f8408d804d027a059c3e580a30fbe05ec555892108161fb40c787bd0c3a16cc067882d0e1e06c44ea8a2f0dde119c48940cf89b20464067418f8c62231c18185c30782168c2dc84c109361ad429f827b0d5505ee3ef80a305e616342cb83030f7a18742d9836d166a0a24145841f1492310c1938a0b0e21055e35586d4827b229c2a1857b0af200bc0d7891f163503fe03487fa809b01a43fd80151012204440b85df0fc2046c02684d50a8a289428486c309e203fc0b387cb0146184c09e40ff808e20243f0854509aa1a5c14980b916e6246429381570b5d02e62c78808809b01a400a88091022205c3f080b9009a03fc3e5413d8bda198c2ef82c9031d03fe3fd8b730cc2198c38185df117e2aac20581b10d85013605c8811102e177c02680b580d21fec40887e102360b1410d82d70f5a0aec30988bf016a2aac1e3836307f618dc00d86ae809b02e440b80690ff6204433082930fc200544048b730bbe22fc3618915009a03fc3ea81ed04f2024c331814a81ff005403487fb1556102c48a804d10121f7c408866105261f845b986c505e605ec3d680ff0f7a198c09e85c682f7024c0bd418f94521b0c1458ae709e60a645f740b98172205a07fc34505da334445382ab010215e407f40b980d21fec40886130cc2005440485df0fc222fc36185970fbe07b40bd81670f960b240798663092e16ac05c417b8faa01a43fd801510121f7c3f086c5052604240c7821b05ae05ec3d641ed8bbe184c3ef86c3051e0a340f08c4304821c444168663145e071a0f0c40b15c21bc40f986870ed211920c7c8110c2619840798ba515fe0cdc37f86550e1505ee176867f114d055e22184b900e21c7c3b940d189e2034455e414d85c20b0a09ec337019d046e00a804e81a715e43a040a3845e190a032c64f0c9a1d546748600802b034c00a80a3102217243e5816700d21fec3f086410d2e1b1403287d5102a28fc1658263143d03ce3cb836d04860532051c6d90146182a069c0690ff6005436c860b09aa2dfc40b80d3102a218204ec129013903661458ae70f8617da069c5c90029032e26a85510c7502de2318a1e8147172436c8b7f0d9e1b3405b895d0146161205bc6d90d9a034c36740a384621c34329813d08bd01ce072859f0a7501965bf8014803323943d64015802a00640328167043618d41fe40658032005420a85a700d21f843fd881b00e61f5406c861900ca217c06587bd04ca028c07980b715b218b40ee8ba5096e0d9c41a40cb8c6a223c2fe87cb031223aa051c68310be186413280f3016e1c2c39880cb062e0e2c111815703aa0b4c05186051885032e13186fe80cb1f542d386c50ada032c08f831315be20543e58a3d053a06242fe86010c6a0f1c3de8913145a098c03240d980e61f5403487fb117e206c3f08015082a169c40b871d0bca1864420886110c6061432e828d051e063c376825f04ca2c8a039c0690ff622fc40d87e1003217bc00a84150b4e1b1408d817b0c8201cc06c87cb0c32217c33e818503c21ef41328ad90c5a12dc3b787710e7a06c44ea867a83c318d44b3859282f71fec45f811b103610542d388170e3a186443081851082217c32e817b031d046e40d84150b4e046c40b871d0bca18640c2884110c619740c7817b10c1063e31686a303ba12dc57f876d024e08fc385417b82f6097c13287bd045610e439f87cb05161bb208fc4c507d608d206ccbf30c9e161431787770da9006662b801500d21f843fd881b102222fc3108019058a059c10d82d70f5a146400d82bb0b0613142ee80b5078e11fc21a845503c1006603488111036188445f80190bba218a041c485090e2aaa00ccc571022036404187d500d2) (ReplayFast.packedGroup 6 0x1eb42ee861304fe1b7c0e484db15a2218c28685c505c6101404087ed183a109206eccad09d6132425240d98a7614fc2de857108ae0552069c6df0aca087461340c78a2610946898c1c800f1f2c00d80b913a2169c01184e50cea1ef42ee81950ce619a400387e10656238c0df829d019e144c3608a770fda217c06340078f7a19a440d89d100621f5432084e5000e14bc069807301b1001e0ca86690bba293c339867509b6222c36186ff000e1e1c42f868881b318f436f8c1d0d621acc261881881a71b7c297807316f6048c2b885bb007d001e2ee82a3030a001a068c0e1007d033e07d80fd054900f60b1803c81971b7c17281650a2a203c298850b007d018e00a800a804720440118cbf0171008e3fd88110046018c3e580b9101203242ee88bf0d8503262ac82951299018e3fd881100c61f2a063c6130d862b4414580270dfe1dcc37584bb07960ffc20c402380461fea062c10b18b502de19989910d91008e011881080b30cc45ba40238f9602dc3cc80230bba1e6402c84d315a1008e00a8cdb0fd60b042ee8022816f1f2c05b80c500c702e43098062818b059c09a81ef085a068425f85fe8173005440e40b78f96005440e87ad0c260b44031c2c90bba016633a82670ce61bfc51480d90d8501162fb822301d500f619e803c8037328c00ac0150e8e006c0228b5f0029011600d8059008a005436d80b700c6205c40a8a08808b005436d80450d9e1b34353886c816f220400a4059802a006c46f80cb136e136c40888090ff620542a285f0808b005400d80450c66031a022c0450036005413f82e31022184c06586db09b6016440580b9069e02dc1d287fb06ea03244d686370fd902e600d80b909b620543614059802a09fc36d88df16be03143fd87cb101230742a2837700b20062065c0630035032600a834f06b5031e13f80150db6031c43683970d99031e5828014818b011400a827f0db61adc4c28a7f0c9902e600a82e3067e0dbc46440b791be0052040c15f06ee0eb2031c69f002900f61b983aa80370054022880900360d3c01e80630ff614d4078805d035e278c0ab406985d6058404080c480c700f40e1801a807b005400d834f008a206c408853500ba00f43fd86d50a86242201ec01501e20d3c4488657102e1b542c482fd045200e6116870d0071006e02280630036329407f801b008a329400a8745018e0cfc40486d50a8622b200dc0630f96011400a801b00d202dc07287d50172189435588bf007a30bc40b40b9808a018c00d87cb1036202430c80690ff602dc07288150faa1eb406982d100da24944708817147e21840a2822110821bfc0b88a28816f03bc45d406981a2176445d401b808a20243e5806300d21fb431a85d90ff613542a288e50f5a006c1594069808a05ba033c3e70b41018e62b8045101202dc3fd801500ce329403487450a8a018a033c81b1022011440480b70ff60054033809f0f960dfc05c81370fda006c45f80c90a8601a400a82e50ab6037436a40c98c421f7c33685dd13d62a9442284ef04aa0f3c2cb84fe8173027c1bf80cb0a8a163c3368254816f206c408882700ce005405b85750226032205bc045002a019c4048b39011e02dc652833f06de02e410b8975032d02de0228809002a032428b82130daa20a42a181431189019e62b804510121f2c3d680670ff628ac168881b102201a440a810880cf315c3e587ad05a2011440488111036005405b881501ea15d403380cf0da9019e2ba852100cd03d63e587ad05a2188433584db0a1a2d1c59c85dd182e218c20580f482271a7465c410980da0a6c57a40ef80d203bc01ec0150daa21b41a8835308ae1d4c3e683950b7200f2068c575002a034436a886d07de115c55340ff81fe039600a87450172039464986ab0a6607fc101803f0c56103c4cf40ff81721d5454f40d380d2005417180ff0c6a17f40d586ab01a503fe00a855b003e037436a80ef8d5615ec2bc842319d20fc432687cd072a128c5ea854081bb00544368351073e1dec22b841702060792069c7350da9034600a85d90191033e43683e9151102e600a836f02d102de00a836f067e0f4a05ac03d0a76039401f406980d200542bd8579005e02a6103830c80d32f2400a406789fa0196280897d08510136387882d0de21bbc2a68844808b1d1c00a40258f662cbc3614015808a0054012811b009a01a43fd880909aa151427783c700ce17ec30086310c661d546528aa700ca1c34352818b07e9019e3fd88090f9613542a284ef13c6019c3f084af102208dc47680b909aa13bc1e78ad1059a033a022c02500d21fec00a88090a8a135408d84ef078e01142fd863102e9011601280690ff60054404854509aa13bc4f1804d0c8220444f583cf01521f5413c858f0a4e2af42d784830892011429240a980d2005401287fb1012278c02e8545068a0ab4170843080c7031c4564025809a046c00a8069004a046405480b700c602d205bc1190c66231c09885fd0bf60a0c08181ab07c212d422d857b0b421b5407f88ab01aa168a05ac11b009a04643ea40a982260374318894b08ae33a42688bff01dd028e3938094804b1f8408d804d0232190434b801500d21b143fd8809102200940b388150f960b2c51e8a1f117e27aa012c015101201a43fd804d1022184c08d81190faa0a4c05480a306d2)))) (q (q (ReplayFast.packedGroup 6 0x163433e8a4680f319c433782670ddd01d6039874d007d01b6004881a80bf0bbc03a40318e0e1c0c39d819b00be1bc2011c64f040e008c2b983ef08ae11cc23f402383ee0692005c06300131f2c0188009026a059c01186df04fe0b14005816b02860dbc15e400b80120b4409a816700461e9416880f1058a1b7c09a827f0102050c32f836f0f4e307400540238dbe09fc2ff816506ea26b426186330046145424c8cac80631f2c00482d10f5a00c4004813500f201fc00482c502ce04d4018806d00f2146c04a863304fe0dbc0d98c1d0132056c32880c303b217f204ac03100da002409a80790c6604c2036c00902ce01b4018407f817220243fd88bf102e0324430406d826a18cc03c869701721fec04a813f00da17ea03cc079012900c6004813505a2059c011803100fe1eb2018c0b910121fb40188b490faa034c00d407f8c6e02ba02ccc1d0d6900f62a487f0806f101406b40198026036a004c03d000e002400c80b90f9617bc34b87e10fda0cac26d861b080a1b242a9855510be239c2cd80590e1e20b401b870b0dde1e341db833101c90166195865500b2090200cc009007a001c3e5893901721f8426787fa8013032c01e80b10b4e001c34b86df0f96136c00c811707861ef430e807f0fda0084202885f126a023c06b87ad02a2002203fc4db0172132c31889390ff6153c48988e5078e1eb413880a103dd006626d80b900321fb430d885f126a239c047859b01a21fec2a789090cb601740b2807f015103463f684050b4e1a5c06881610f5a1ef406bc48b002606e40e9860c8033136c05c89390ff6153c00c80b912721fec2a78631099607bc03f8523093e1282068c6df02a102a6172809a812b056405c407f8dbe05ac613856480db0fac1f08c27034a051406f82090c5500f6065803d0162169c00385ef0ff602e43e5806d0fc222fc5dc88e30a86158c05488170bca199c34883b710c21c9439c877905120a2c0d8840b1556143c09480950b3a01fc431861d033502a62f786970c821d743ba829116ea115c22e803f04322e942cf802f06ca035c36e406d8ff6169c2f780a9102e046c2f287bd0c3a22fc4308289051616cc431806d0fda24843be8129126901b645f80b90ff6169c20a80d10f5a196c03688ef0ac22d544f9877d156502ee3fe803f0b3e057404c814080130dbc36f816505ca085c40780bb00120ea2068c6df03de059411e85710b3e13b4137803e81531d741b980d1183a01cc2b580a909d9032e05980b8807b00f40588007127213942d380b90f961f843f6832b0c361b2401887d508e2055c40b86550c96199c53b80b707221b043cb836c817b187430d87b4807b02e40588007023200f4059c1590f9500f649c80210dbe02cc2978073007e09dc01e80cb06de1b7c0a484c907de094405e85048293309c01781ff07e902ce29785710a6e113c059411981620464003411b84fe05ac36f8c2704ad046613f863302d614bc49c82e3023205940b1849c82331b7c2988375075904065e28b74816302c400385ef0ff602e440481190f96296c47187d50fc2099c36482250626040408d8817117e218208dc6970c822dd4235846f0b5e13bc2c684d5023504fe2a788e90005034608581e30c9e19343ac8557041a116c19e80d08237042c2a0845b0ded02c600380b1023602e440487cb0fc21ef4195861d0d92150c2af855d027e205c2d983b702921fb4202864b126e1c2c0db8597077e239a0a4c3ed0c6221ac282818900ba0a9209fc0b901ea17bc34b864105022dd449c867d066222e43f6411b8162001c05c88090f961ef465289950c3a046c40b85b312721fb4202864b126e06d426e84050b2e02ac4b087ad011e085a08dc9390fda2d2406940db8a920522058c7cb01b6001c31980b910121f8401888e30faa150c2a48751118e31ac315853f0936168c058813f023633fa06dc7cb0172001c0b0815880f318cc4638c6b038a01e467f85fb01b60fbc25a41618c6617ec4638c6b07de12d406d81a482b300c43ea41578a5e0556039810b0e9a0b9a0a8c36f02ca087417287608247144c2658d13047a2dec00e8523093e236c091414586de0c22091c6df0a262dec26581231a2608f44e38163183a00741ee81da802b00543c74143802a082a09ec015064104e600a8c0c826f0054402412d802a1d7a095c0150d51046e00a812c8233005415f4113802a072a084c01504a503fe00a86e281fb005437040f5802a1b92078c0150f5503be00a87f881d700541af40dd8cea0d2a05ac52f01ba02d422b84a481bb14bc29b400b8dbe0372003c811002a001c005801501d6001c40e87cb10121f8401888e319461f542a18549021614fc29d845d08b603bc01f80b1027e078c37440ef802a207401887fd0fa903ae00a8007004602e433a87cb006220243ea89950ce6328c383878d0e06184c2ee86970c82039426d80d281cb1b0c43185db0361038622d854081b31b1c14f40d382160694063c5730255001e05c8cbf002a02e400380c70f961f840188ca311c61f542a180d3021601cc29d8c1d0ae212a401f40d38ce619d40e4888b00a61c0c3a186130bba136c56886c30362102c4ac82410379031e05c800700461b7c13f801b0f96034c29780c70fda00c43ea861500e6042c33e80d881a71f2c00d80070172008c01887d501a6) (q (ReplayFast.packedGroup 6 0x2f43f68885126a11c42b1808f16ea2e94130822306ca07445ec81b5029a1eb202cc8770001008e00084cb0c62008c2fd86d30bfa0f8401781a700f61d3c06a803f04960162040c0430056019e3ea87e1026e2212021c0010d2e002402185a70e4214bc2e087ed0f5a186c20288b50f7a004c055841d01ae12242438a46808700ac00480010faa1f8418d8809116a1ef430e88850abe139c02188170b66187c416840d0b2a1a1452340439012157c2ae87e101ea1a5c2f7864105022dd449c867d178a1fb42d58a52805702e40048067008600ac03fc7fb00932c641898010805700ac03140438002019c03f87fb09aa153c00488b50f7a187434b87d50bde01242d380990fda244c48484050792203442f898f0572166c02180d7014501fe0048067012a01b6404893902e9019e000806d10361f5430c80630b4e002403387fb05ea1de403f8415080a248415c88bb025200942ce885301060fdc31f898a80ff002403680670ff6018c40d87d5090219c433787030ec601fc01282f080ff00042f7885303ae32dc5c781a700ba01ec1d183b107b1019e00080630e42019c45d802503ad01b60008009116a1ef434b87d50bde00ec024806d0ace020445f87ed03ae15ac5cc404980021fec16e81370d920c4c1928323171e0aac1dd805d031213d4278846f039e1af437f8b7502fe0c7a01dc07f006d00ae00082dd13ae075c1f7802d0092029a012c56b0056009422b87cd007615c45de853881530fbc053c0010f5e061c30040a1800200ac0148163069a044204cc0010ace0b7445a86310072007404c802b069a213434083e106ea103c21b4099800218c44b381d6812b000436f82dd0ace275c0eb83ef0afa0e34282847f001e1134300837505520ea41d3815f1031019e000852f02c60d3404381150a0a2eac033408180021b7c16e802b02c615bc340853106e901fe000856705ba275c29781d707de0e3423f87a10a0901a600080690002075c16e802508ae0e34622847d085101f631880390a3a007426380010c620b7442981d712e62132036c00105ba18c40b686d30bf60a0c01783e110a6212a01cc00105ba18c40fa403780020b744eb81d707de15cc49c8106804b00b422b8c04802300041d78b8e801302e401287d510221f842ee8613110a11c4334865f0cea002445f87fb04f2158c43180dd0dfe1e242ed831e8013204401286130bba19d43ea87e10cbe220c334888508e20024008805309b6217c2aa878d0d8609e42ed86ff051e1baa008c0010b4e13943f08669103619d4238854314ee17043a680ed072203ec07b832f0f5a0d9405680a704b6004404780370fda1014009889f0f7a06d443940378002170401b84cb0a2601241838ad315ba1a940894009800220443098675110a11c42a1831b1012002451084e701ba1bfc391803914c62de43d68a75046610143f640398e5217741b38a7d105a1034431889f0a221b041df804b0071009601280b8807305e417f40378002144c23640259022001c3ea85dd0c2619d401288bf0ff609e4361867309020a3c37f8ae710c6052c3b386950cbe01b45ad40258c26177432f8817007201f465f800105ba1b7c2b3853d0f5a143442f8025000214f43d686df0d2e169c13f827d0f7a160409180370fd901f632f8817197e0004297874d06ea0b7403e86808073000416e865f102e275c404867305ee01f44298785196e00bc448821f007101f6000857308ae10a408182ae80f3001c58c8335162d01b626a854f162e09e403081c6801700042b386df05ba02040058882804b0204005cc1d0d6d002636485491011001e14980018016002400080b902ce1f2c40d87e10cd2186419586c90ce219bc02680070ff6158c3818185012a06c44f682c6800f00040b3800910361f843e580b90656186436486710cde013400380b7065e033c145826504be1742003c0010fc21f2c004881b0c32059c05c832b0d9219c4337804d030a139400385a70e0629dc0d884db0f16009402e804303f601fa026c4f7023a03dc37740338676266a018c56b08ae1d743ba40238ad6047a000c0b90f9601b430c80010016002409a82cf05a2008c0ac87ad09b619a4408817311761fb4202893f126a19c4445885f101a166c04784d701d2179c0da860d0cfa1a0c5f9804d02ee1fea011c00105a204d4005800902b21eb4011805f02e622ea011c40700d900063e580b300da002c011837f0b4e0bcc44586190cde19c426d86ef0dfe1c0c3ad87130ece00043de8031030a27b40d886f110c207f4019836b00f21664416825d0372091203cc619127e217c416825d03b900ce26d80330b360334224852c806319f41c9843f139a166c327893f0c8e081c3f687fb0b02144c03e4001911619c430c866f000e1c1c39d87030dde136c2f781c900f206140d880250002066c01882a10f5a010c0b9807f926a1fb203cc67d072610fc2cd893f0c8e1fb42ec87fa804701fc3de806d0ce2186405980070016008c3fd82670cde01e4381809913da06140d886f1087a036442240998cfa0e4c21f8af7022e193c01f82070e9d01fe005806d000e02cc0e486710c3217bc01187fb0cde01fc0c28215012b1c1c381873b03622cd42f4843d03360a8203fc67d07262bdc02f80750a86196a011c36f0016002429786bb11761fb405a8023080a) (ReplayFast.packedGroup 6 0x3e008800f002a019c04c4011802a003c34b809f001200440008843112208c41a18082802b00240078883021602ec2b880e0801f1a5c04f80150022003c0128001010a210c448821f06261b242a188830422141200ac697001e009414b8015001a027c40887bd0fc2086c00b4015801e0004042800905c21e0400a8882804b003c0068697013e002420a881113a21ef43f0821b101219cc00b80250a92163c33a891109b60224293848308ed005e4048673026e1fec33a86c9176e037437f86fb0ede005c2fa818d145213ba012c001010a145c11985030aee15cc1ef802f17ee068c3158626801f02e4000800f0d2e027c012812100210096012800d01ea003c34b809f00220004004884311220c4c5c380410d9215240ef867d03210096000800f001a043434b8021813e0042007c0b9001e0024441801f80021a3c08584ed0a7e01d422b83bc802b00040858014801f003c00487650002021444884ad170e031c2b9850508b20f8c3154015841e1fbc3bd8b86801f0004006810d0ff6001c04f8811026e22fc10a86750be224241138703008e2e7a006c00105d6002419c800f055a01743f18715003e03bc006801500490036000801f00121c54077800f05d60ce4156805d0fc6003400ac08d0029007e00080090672003c3f1808d0002007c010402580020bac0048339001e0ab41d980770d5a00940b2856b00e610241b9803f04922c0a012c0010043002419c800f0fc6008200fc00100121c5404f8697002200360078009007200041d982eb06720ab4356802d00ee0f9422983c5028a0034208400f80020024007808d003d008607e800105d60ce41b783a7048e0512007c0b90002003c04b80090e2a1fec1bf809f004201342a784d500120bcc33484ef0fce0f4433880788043220c004805f003f003c031401b8002002419c80c48023000c3fd400f8002002438a83390ff61a5c04f80b90006316c08588828013002400d821b0002006c010800f00220c041fb8109021e2e2c00f83f1128d007e000888f0021003e0008009003600841628011035a0c0444783f7104a021c00f800f039a03aa008c00900360084008812b05ae04b2010c001004202740d6830100ba18041e383a28043000400d80110242013a00dc00900fe019405c809d0042006c03f801101361f543de87fb103600d417a802900920092014c393102e27b40c285e5063d008600081d700520e3a00dc00900fe019403f8009058a006c010809b00020594497407f81720004050809d07ee214c04d85f3002201fc01288ba8143000404e83f710a60d3400885d9015102760088cc30171023e000874d08b615bc2b5808f0a81026e00880628083000423d8479020d004600880090082086a033c001010a22444218231188d01060088009033e000403381c900821a5c04f80c100461e642d388110fda22fc3fd840505721774473886304820272033c001001200440208121033d01060048011043602e403380410022000404d8809189e2242020c04100cf0044033409b833e0022020c0010022002445a819f000204344488843021204e40d48105005d004600880b88037000428b813c8023010400480650002006c2b380a300821b7c00482c50a7a059405280990142075c3f687fb097a11f430080110552096404d40a58002028c00d853d09b6059436f88cd007216343ea88110ff6177434c823d0a86059436f88cd0b1a19d433986928147010400d8009058a019400085670dbe059440780690bae15ac276885304fa02fa034c57103e101963de82d90f59010600088b504fe002c00dc01b008200dc02581988083000400d88b5006f202440885dd0ce60bda00dc00100120b1403287bd05b21eb400d8037007222fc09b87fb0042146c03480410d15006e40487d50f7a288400482d90f5a204400d85dd0cea22fc3fd82051931006e00088911086214c10f877b003501964048001116a002416288110faa288433a80a300ca1eb445f81370ff6326413c868d1211028e00381c906fe027c16d834b0ead019600087850ae6028c2908065020d028e00087850ae609fc31b83e90a0a13f405182a905f6079c21381c1001e114c1e240a380021e142b983e90a0a1e0c229842881331fec1b1819c807b153c01e408f80ae0e72041c0010b0207a4017408181ce000203ecbcb121101ee4478000809b000c3fb404b927201f2021c40510be143406b402b80061e7a00cc64b0b660062004c0090171008e45a80008013000401580090046010c3ea87e100c6206c18d88850cde15542a787fb0ce2029407386ff0f5a01ec42f870a8087008c01580090faa1f8418d83b500020c6c34b85ef116a1ef430e88850a92154c2aa880901ce24e43d687ed002601ec0218b750dde1954325882c8087098411181d4804700ac00480230faa1f84031881b0636169c30c88850ce20294337804d030a010c3fd88bf0ac60bd439487130d2a05f435f85e905f20bfc37581270096299c5ac877c8087206c33780630b4e13943908a770fda03b41978405014e1a844c440358002184430e86190f75008e0158009008602043ea87fb0b4e008c40b85e5117e2cd41468481076e1c243bc869508162aac28781290b3a00d424788630c1e18740de407b86d22e8a011c0010fc21fec34b85ef0c8222d401188bf0f7a))) (q (q (ReplayFast.packedGroup 5 0x1eb2002c0050171002e00b8025021604ec00b40078e9a180c03a40059106330c003800b000600143fd87bd10221eb4032854f122624242ee83d5079e01ac0308193149e2d1442f80dd1059002e004810b0036055400584ec8037006c002800300aa001c3fd87bd10221eb440487e1026e32644848bb70bba1f7c26c842b166a0f3c02385c68017009409d40078012001c002800b0d2e000c02a80370b4e007401386c90626008400f8581040e172a013c009000e001400586970006015401b85a7003a150c00f802180061ef43d680430fd9007e28984cb012e273460e81330875002e063810b00ce0c3c185821f056e00d2003c005001200540a2821f010500164418cc30016001c32086970ff6007c001800905e61f8426d854f162e2c640158bb7065a13bc030846f119e2dd401386f5000a20342f8876b0e5e0a1c2468020803f001c00580030d2e1fec004801f117e20443d687e1026e202464c84f1100619d411388490d1a178c431812480431124028400b910600240078003000e1fec1bf800b0036018c03a806909da023c1b98032801f0dc41068088801713542a7800905e61b24277822508de01e2003c4071986000c003800b033d001e010800b0fc2220c004864109ca072400182f310221eb426d86750ce61774029885f0a1a1b0c3c680f30bb60e4406e8703000e20b43b183d7080a0902005c883001201cc0018015001e09fc046807f00de026c1f18455063a0f144278c5b001607aa010c88319860024001801f00e6031c085806700fe00bc18580390aee022a001c003017100361c887008007020402280090132118c00180210cb219c43fd854f09b600a436440038012011404c800d000600c41784081808a020400640458006330a014c09f09e203e401387030ed61c6c1828028801b0034001804e800f001c022400187ee000204dc783000102663688000812f11b4000406f80de0002046c3db000102265818000810f2e3c000408597560002041ccb5000101fe3c2800080fb0fe4000407786020002039c68f000101c64a3800080cf2e1c000405f97120002026c87b00010126458800080830b740004039810e000201ac2ab000100b615880008053001c03840258682000200ac339000100460d68000801f0ba40004003817200040078697013e0094008800301ce1fea008c025001e008c00a80bd0fda1ef400080110ff6169c00486d10062205c49082b90b66192c3034025802a1fb44048009001e00a45a480248053000417087fb026e01f4364402580021b4444885730bd5005e2768154802b003c004800105061b42007c00f01710046000852f0b81) (ReplayFast.packedGroup 4 0x18c45f881b0fc22edc33786710dfe1ca43b3800d0a9e2c5c42f84b301c62c1a006c009006200341bc837b0eba00fa003c00b05e2002c00280030012006c02787e10f5a1fec40d85a7000e136c42f850d0ce22d0c3378b4b0dfe1bbc381870b087e129c0c281dd0de2024449a400d80ce0c2c18480df0735001e018852f00ce001a005c00b001a000c2728017000a1eb440b88bf0fc22edc42d801d09ba2d14009401d8b6619543de83130001004e00480030f5a00140a38093024e2d541c2891518860ae402e83130b2e0fec3f68077010a00b440486310996093c13883e10c55002e00280230c82003427280170d2e00243f08bb70026169c00580210a9e18c450784b28027000c3d680050bde202464c815308de0402006c7fb000a008c00e80170d2e000c3d687bd102e1f8442d800d12721fb420280ab01ad003642d85b300120bcc0a98665178a0034009840500b602ac380400d803e165c1b6800c803f2524324401d8ff6001401180170d2e002449c801d00da169c010401d8216002c06380f5050201f41bd8c1c802f005c272801980120054001812f010d005e0048005009a00743fd803b002e025402587bd10121fb4009805b0032205a00ec00500370024026800f8012003c00a8003010601041b78c5b03022d3416140178006)) (q (ReplayFast.packedGroup 2 0x1b22006c0050006008c02a40098006006402a80770012015c162801100be008c0068c3719c6196416b87a8801b115c4cb853e8017001c002800b058a0014001800900aa0044451805e801700241628003002a0134024836f18b605140078b4d049a060a003c00b05e2001c272800b000a002417986410036) (ReplayFast.packedGroup 1 0x1814f0001000e00180010c220162001c421000302e40058007000a000c00c80550012003407f800500020c4c03b800300e201ec28f8201007a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2434321 : (runProg 6 (evenMask 217) (s2434321,get4 s2434321 0) p2434321).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h43 h44 h51 h54 h58 h59 h61 h63 h64 h91 h122 h123 h188
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u107 := (R u43 Z2170 43)
  have u115 := (R u51 Z2594 51)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have u60 := (R (R (R Z4166 u63 63) u124 124) u127 127)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2434321 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4139 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1034,(R u43 Z1751 43),(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨Z459,(R Z1210 u72 72),Z1958,(R u51 Z2812 51)⟩,⟨(R u70 Z661 70),(R (R Z1454 u61 61) u157 157),(R (R Z2166 u105 105) u122 122),Z3373⟩,⟨(R u65 Z821 65),Z1601,Z2368,Z3811⟩⟩,⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u6 Z1074 6),Z1827,(R u60 Z2658 60)⟩,⟨Z529,(R (R Z1293 u58 58) u154 154),(R u71 Z2003 71),(R u54 Z2875 54)⟩,⟨(R u7 Z697 7),Z1488,(R (R Z2274 u107 107) u124 124),Z3422⟩,⟨Z875,Z1629,Z2412,Z4023⟩⟩,⟨⟨Z368,(R u7 Z1129 7),Z1860,Z2700⟩,⟨Z577,(R u123 (R u91 Z1368 91) 123),Z2043,(R u57 Z2928 57)⟩,⟨Z735,Z1512,(R (R Z2328 u105 105) u125 125),Z3501⟩,⟨(R u91 Z926 91),(R u65 Z1670 65),Z2468,Z4050⟩⟩,⟨⟨Z425,Z1174,(R Z1901 u69 69),(R u54 Z2759 54)⟩,⟨Z618,(R u91 Z1404 91),(R u57 Z2081 57),(R (R Z3311 u124 124) u127 127)⟩,⟨Z777,Z1532,Z2346,Z3632⟩,⟨Z992,Z1722,(R u57 Z2496 57),(R (R Z4101 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4146 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1041,(R u51 Z1758 51),(R (R (R u51 Z2616 51) u59 59) u179 179)⟩,⟨(R Z468 u66 66),(R u57 Z1225 57),(R u7 Z1968 7),(R Z2830 u63 63)⟩,⟨(R u70 Z670 70),(R (R Z1476 u89 89) u125 125),(R u43 Z2188 43),Z3380⟩,⟨Z845,(R (R Z1612 u64 64) u160 160),Z2374,Z3820⟩⟩,⟨⟨(R u70 Z277 70),(R u70 Z1089 70),Z1836,(R u60 Z2664 60)⟩,⟨(R (R Z551 u44 44) u140 140),Z1312,Z2013,Z2892⟩,⟨(R u7 Z704 7),Z1493,(R (R Z2299 u61 61) u173 173),Z3441⟩,⟨Z882,Z1636,Z2437,Z4028⟩⟩,⟨⟨(R u1 Z377 1),(R u71 Z1144 71),(R Z1875 u5 5),(R (R Z2726 u61 61) u181 181)⟩,⟨Z583,Z1387,Z2051,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z746,Z1517,Z2332,Z3521⟩,⟨Z951,Z1695,Z2475,Z4061⟩⟩,⟨⟨Z433,(R Z1186 u8 8),(R u6 Z1920 6),(R u54 Z2764 54)⟩,⟨(R Z627 u69 69),Z1412,Z2124,Z3317⟩,⟨(R Z787 u72 72),Z1537,Z2354,Z3665⟩,⟨Z1001,Z1730,(R u57 (R u51 Z2503 51) 57),Z4109⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z4152 u63 63) u127 127),Z141,Z141⟩,(R Z1051 u69 69),(R (R (R Z1797 u67 67) u107 107) u115 115),Z2647⟩,⟨(R u43 Z478 43),(R Z1237 u27 27),(R u7 Z1978 7),(R (R Z2854 u115 115) u127 127)⟩,⟨(R u70 Z677 70),(R (R Z1480 u89 89) u125 125),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3386⟩,⟨Z856,Z1617,Z2384,Z3854⟩⟩,⟨⟨(R u7 Z295 7),(R u70 Z1100 70),Z1842,Z2685⟩,⟨Z557,(R (R Z1320 u89 89) u122 122),Z2023,(R Z2906 u118 118)⟩,⟨(R u71 Z720 71),Z1499,Z2306,Z3469⟩,⟨(R Z892 u66 66),Z1640,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4034⟩⟩,⟨⟨(R u1 Z385 1),(R u71 Z1152 71),Z1881,(R (R Z2750 u118 118) u125 125)⟩,⟨(R Z601 u5 5),(R u60 Z1391 60),(R Z2063 u72 72),(R (R Z3207 u122 122) u125 125)⟩,⟨Z755,Z1522,Z2336,Z3547⟩,⟨(R Z973 u148 148),Z1704,Z2482,Z4082⟩⟩,⟨⟨(R Z442 u2 2),Z1193,(R u54 (R u6 Z1925 6) 54),(R u54 Z2768 54)⟩,⟨(R u6 Z642 6),(R Z1427 u124 124),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3321⟩,⟨(R u1 Z795 1),Z1562,Z2359,Z3691⟩,⟨Z1013,(R Z1741 u66 66),(R u54 Z2547 54),Z4115⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4163,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1057,(R (R Z1820 u44 44) u164 164),(R u60 (R u51 Z2652 51) 60)⟩,⟨(R u91 Z506 91),Z1277,(R u71 Z1994 71),(R u54 Z2862 54)⟩,⟨(R u7 Z688 7),Z1484,Z2267,Z3413⟩,⟨(R Z866 u2 2),Z1625,(R u43 Z2393 43),Z4018⟩⟩,⟨⟨(R u71 Z311 71),(R u7 Z1120 7),Z1849,(R (R Z2694 u115 115) u124 124)⟩,⟨Z569,(R u123 (R u91 Z1357 91) 123),(R Z2034 u8 8),Z2910⟩,⟨(R u71 Z727 71),Z1508,(R Z2324 u105 105),Z3491⟩,⟨(R u51 Z905 51),(R u1 Z1650 1),Z2463,Z4043⟩⟩,⟨⟨(R u65 Z405 65),Z1158,Z1889,(R u54 Z2755 54)⟩,⟨Z610,(R u60 Z1395 60),(R u57 Z2074 57),Z3304⟩,⟨Z768,Z1528,Z2341,Z3602⟩,⟨Z980,(R Z1716 u2 2),Z2486,Z4095⟩⟩,⟨⟨Z451,Z1200,(R u70 Z1944 70),(R u54 Z2777 54)⟩,⟨(R u6 Z650 6),(R (R Z1450 u61 61) u157 157),Z2158,Z3351⟩,⟨(R u1 Z804 1),(R u91 Z1571 91),Z2363,Z3750⟩,⟨(R Z1027 u5 5),(R Z1745 u66 66),Z2583,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4140,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1035,(R u51 Z1752 51),(R (R Z2593 u118 118) u122 122)⟩,⟨Z460,(R Z1212 u72 72),(R u7 Z1962 7),(R u51 Z2813 51)⟩,⟨(R u70 Z664 70),Z1457,(R (R Z2167 u105 105) u122 122),Z3375⟩,⟨(R u65 Z824 65),(R (R Z1609 u64 64) u160 160),Z2369,Z3816⟩⟩,⟨⟨(R u6 Z261 6),(R u54 (R u6 Z1076 6) 54),Z1828,(R u60 Z2661 60)⟩,⟨Z532,(R (R Z1294 u58 58) u154 154),(R u71 Z2004 71),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u7 Z700 7),Z1490,Z2276,Z3424⟩,⟨Z876,Z1633,(R (R Z2433 u107 107) u127 127),Z4024⟩⟩,⟨⟨(R u1 Z370 1),(R u7 Z1130 7),Z1866,(R u54 Z2704 54)⟩,⟨Z578,(R u91 (R Z1369 u89 89) 91),Z2045,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z739,Z1513,Z2329,Z3505⟩,⟨(R u91 Z929 91),(R u65 Z1673 65),Z2470,Z4056⟩⟩,⟨⟨Z427,Z1178,Z1905,(R u54 Z2760 54)⟩,⟨Z619,(R u91 Z1406 91),(R u57 Z2083 57),(R (R Z3312 u124 124) u127 127)⟩,⟨Z781,Z1533,Z2348,Z3635⟩,⟨Z995,Z1724,(R u57 Z2497 57),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4148,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1043,(R u51 (R u43 Z1760 43) 51),(R (R (R u51 Z2618 51) u59 59) u179 179)⟩,⟨(R Z469 u66 66),(R u57 Z1226 57),(R u7 Z1973 7),Z2835⟩,⟨(R u70 Z673 70),(R (R Z1477 u89 89) u125 125),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3382⟩,⟨Z847,(R (R Z1613 u64 64) u160 160),Z2381,Z3823⟩⟩,⟨⟨(R u70 Z278 70),(R u70 Z1091 70),Z1837,(R u60 Z2665 60)⟩,⟨(R (R Z552 u44 44) u140 140),(R (R Z1317 u89 89) u122 122),Z2017,Z2902⟩,⟨(R u7 Z706 7),Z1494,(R (R Z2301 u61 61) u173 173),Z3443⟩,⟨Z884,Z1637,Z2439,Z4030⟩⟩,⟨⟨(R u1 Z379 1),(R u71 Z1146 71),(R Z1876 u5 5),Z2742⟩,⟨Z590,(R u60 Z1388 60),Z2054,Z3200⟩,⟨Z749,Z1518,Z2333,Z3524⟩,⟨Z957,Z1696,Z2476,(R (R Z4062 u63 63) u127 127)⟩⟩,⟨⟨Z434,(R Z1187 u8 8),(R u54 (R u6 Z1921 6) 54),(R u54 Z2765 54)⟩,⟨(R Z630 u69 69),Z1413,Z2126,Z3318⟩,⟨(R Z789 u72 72),(R (R Z1557 u27 27) u63 63),Z2356,Z3670⟩,⟨Z1002,Z1731,(R u57 Z2505 57),Z4111⟩⟩⟩,⟨⟨⟨⟨Z161,Z4158,Z161,Z161⟩,(R Z1053 u69 69),(R (R (R Z1798 u67 67) u107 107) u115 115),(R u60 (R u51 Z2649 51) 60)⟩,⟨(R u43 Z481 43),Z1269,(R u71 Z1988 71),(R (R Z2857 u115 115) u127 127)⟩,⟨(R u70 Z679 70),Z1481,Z2260,Z3388⟩,⟨Z858,Z1620,Z2386,Z3866⟩⟩,⟨⟨(R u7 Z296 7),(R Z1105 u118 118),Z1846,Z2686⟩,⟨Z565,(R Z1321 u122 122),Z2025,(R Z2907 u118 118)⟩,⟨(R u71 Z721 71),Z1500,Z2311,Z3471⟩,⟨(R Z894 u66 66),(R u1 Z1644 1),(R (R Z2459 u64 64) u176 176),Z4035⟩⟩,⟨⟨(R u1 Z386 1),(R u71 Z1153 71),Z1883,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨(R Z602 u5 5),Z1392,(R u57 (R u43 Z2067 43) 57),(R (R Z3208 u118 118) u125 125)⟩,⟨Z758,Z1523,Z2337,Z3550⟩,⟨(R Z976 u148 148),Z1707,Z2483,Z4083⟩⟩,⟨⟨(R Z443 u2 2),Z1194,(R u70 Z1935 70),(R u54 Z2770 54)⟩,⟨(R u6 Z644 6),Z1428,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3323⟩,⟨(R u1 Z798 1),Z1563,Z2360,Z3696⟩,⟨Z1019,(R Z1742 u66 66),(R u54 Z2548 54),Z4116⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z4164 u63 63) u127 127),Z187,Z187⟩,(R u6 Z1063 6),(R (R Z1823 u44 44) u164 164),(R u60 (R u51 Z2655 51) 60)⟩,⟨(R u91 Z512 91),Z1286,(R u71 Z1999 71),(R u54 Z2863 54)⟩,⟨(R u7 Z691 7),Z1485,(R (R Z2270 u107 107) u124 124),Z3415⟩,⟨(R Z868 u2 2),Z1626,(R u43 Z2395 43),Z4019⟩⟩,⟨⟨(R u71 Z312 71),(R u7 Z1122 7),Z1850,(R (R Z2695 u115 115) u124 124)⟩,⟨Z574,(R u91 Z1365 91),(R Z2035 u8 8),(R Z2911 u118 118)⟩,⟨(R u71 Z729 71),Z1509,(R (R Z2325 u105 105) u125 125),Z3495⟩,⟨(R u51 Z911 51),(R u1 Z1655 1),Z2464,Z4044⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1163,Z1892,(R u54 Z2756 54)⟩,⟨Z612,(R Z1396 u27 27),(R u57 (R u43 Z2076 43) 57),Z3305⟩,⟨Z771,Z1529,Z2342,Z3608⟩,⟨Z981,(R Z1718 u2 2),Z2487,Z4097⟩⟩,⟨⟨Z453,Z1202,(R u70 Z1946 70),(R u54 Z2778 54)⟩,⟨(R u6 Z651 6),(R (R Z1451 u61 61) u157 157),Z2161,Z3352⟩,⟨(R u1 Z806 1),(R u91 Z1572 91),Z2365,Z3756⟩,⟨(R Z1028 u5 5),Z1746,(R (R (R Z2588 u113 113) u118 118) u122 122),(R (R Z4122 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4143,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1037,(R u51 (R u43 Z1754 43) 51),(R u51 Z2613 51)⟩,⟨Z463,(R Z1213 u72 72),(R u7 Z1965 7),(R u51 Z2818 51)⟩,⟨(R u70 Z667 70),Z1462,(R (R Z2168 u105 105) u122 122),Z3376⟩,⟨(R u65 Z830 65),(R (R Z1610 u64 64) u160 160),Z2371,Z3817⟩⟩,⟨⟨(R u6 Z262 6),(R u54 (R u6 Z1077 6) 54),Z1833,(R u60 Z2662 60)⟩,⟨Z538,(R (R Z1295 u58 58) u154 154),Z2005,Z2890⟩,⟨(R u7 Z701 7),Z1491,Z2283,Z3425⟩,⟨Z878,Z1634,(R (R Z2434 u107 107) u127 127),Z4025⟩⟩,⟨⟨(R u1 Z373 1),(R Z1132 u151 151),Z1869,(R u54 Z2706 54)⟩,⟨Z579,Z1375,Z2048,Z3158⟩,⟨Z743,Z1514,Z2330,Z3517⟩,⟨(R u91 Z935 91),(R (R Z1687 u105 105) u113 113),Z2471,Z4058⟩⟩,⟨⟨Z428,Z1181,(R u54 (R u6 Z1915 6) 54),(R u54 Z2761 54)⟩,⟨Z622,(R u91 Z1407 91),Z2117,(R (R Z3313 u124 124) u127 127)⟩,⟨Z784,Z1534,Z2351,Z3641⟩,⟨Z998,Z1725,(R u57 (R u51 Z2499 51) 57),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4149,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1045,(R u51 (R u43 Z1763 43) 51),(R (R (R u51 Z2619 51) u59 59) u179 179)⟩,⟨(R Z472 u66 66),(R u57 Z1234 57),(R u7 Z1976 7),Z2836⟩,⟨(R u70 Z674 70),(R Z1478 u125 125),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3384⟩,⟨Z849,Z1615,Z2382,Z3824⟩⟩,⟨⟨(R u70 Z279 70),(R u70 Z1095 70),Z1839,Z2666⟩,⟨(R (R Z553 u44 44) u140 140),(R (R Z1318 u89 89) u122 122),Z2019,Z2903⟩,⟨(R u71 Z714 71),Z1496,(R (R Z2302 u61 61) u173 173),Z3445⟩,⟨Z886,Z1638,Z2450,(R (R Z4031 u63 63) u127 127)⟩⟩,⟨⟨(R u1 Z382 1),(R u71 Z1148 71),Z1879,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨Z593,Z1389,(R Z2059 u72 72),(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨Z751,Z1519,Z2334,Z3545⟩,⟨Z963,Z1698,Z2478,Z4077⟩⟩,⟨⟨Z437,Z1190,(R u6 Z1923 6),(R u54 Z2766 54)⟩,⟨Z633,Z1415,Z2135,Z3319⟩,⟨(R Z790 u72 72),(R (R Z1560 u27 27) u63 63),Z2357,Z3689⟩,⟨Z1003,Z1733,(R u57 Z2506 57),(R (R Z4112 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4160,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R Z1054 u69 69),Z1799,(R u51 Z2650 51)⟩,⟨(R (R Z495 u3 3) u27 27),Z1272,(R u71 Z1991 71),(R (R Z2858 u115 115) u127 127)⟩,⟨Z682,Z1482,Z2262,Z3390⟩,⟨Z860,Z1622,(R u43 Z2387 43),Z3868⟩⟩,⟨⟨(R u7 Z297 7),(R u7 Z1116 7),Z1847,Z2689⟩,⟨Z566,(R u91 Z1354 91),Z2028,(R Z2908 u118 118)⟩,⟨(R u71 Z723 71),Z1502,Z2317,Z3472⟩,⟨Z898,(R u1 Z1647 1),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4036⟩⟩,⟨⟨(R u65 Z396 65),(R u71 Z1155 71),Z1884,(R (R Z2752 u113 113) u125 125)⟩,⟨Z607,(R u60 Z1393 60),(R u57 Z2070 57),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨(R Z760 u8 8),Z1525,Z2339,Z3559⟩,⟨(R Z977 u148 148),Z1710,Z2484,(R (R Z4089 u63 63) u127 127)⟩⟩,⟨⟨Z448,Z1196,(R u70 Z1938 70),(R u54 Z2771 54)⟩,⟨(R u6 Z647 6),Z1429,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3327⟩,⟨(R u1 Z800 1),(R u91 Z1565 91),Z2361,Z3746⟩,⟨Z1022,(R Z1743 u66 66),(R u54 Z2560 54),Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z4167 u63 63) u127 127),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u54 (R u6 Z1067 6) 54),(R (R Z1824 u44 44) u164 164),(R u60 (R u51 Z2656 51) 60)⟩,⟨(R (R Z522 u67 67) u107 107),(R (R Z1291 u58 58) u154 154),(R u71 Z2000 71),Z2869⟩,⟨(R u7 Z694 7),Z1486,(R (R Z2272 u107 107) u124 124),Z3417⟩,⟨Z872,Z1627,(R Z2406 u63 63),Z4020⟩⟩,⟨⟨(R u71 Z313 71),(R u7 Z1124 7),Z1851,(R (R Z2697 u115 115) u124 124)⟩,⟨Z575,(R u123 (R u91 Z1366 91) 123),Z2038,(R u57 Z2926 57)⟩,⟨(R u71 Z730 71),Z1510,(R Z2326 u125 125),Z3498⟩,⟨(R (R Z919 u3 3) u27 27),(R u1 Z1656 1),Z2466,(R (R Z4047 u63 63) u127 127)⟩⟩,⟨⟨Z421,Z1170,Z1895,(R u54 Z2757 54)⟩,⟨Z613,(R u91 Z1402 91),(R u57 (R u43 Z2078 43) 57),Z3306⟩,⟨Z772,Z1530,Z2343,Z3611⟩,⟨Z984,Z1720,(R u57 (R u51 Z2490 51) 57),Z4098⟩⟩,⟨⟨Z454,Z1204,(R u70 Z1949 70),Z2806⟩,⟨(R u6 Z653 6),(R (R Z1452 u61 61) u157 157),(R (R Z2164 u105 105) u122 122),Z3353⟩,⟨(R u1 Z811 1),(R Z1584 u127 127),Z2366,Z3757⟩,⟨(R Z1029 u5 5),(R u43 Z1748 43),(R (R (R Z2589 u113 113) u118 118) u122 122),Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4145,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1039,(R u43 Z1757 43),(R (R (R u51 Z2615 51) u59 59) u179 179)⟩,⟨Z466,(R u57 Z1223 57),(R u7 Z1967 7),(R u51 Z2819 51)⟩,⟨(R u70 Z668 70),Z1468,(R Z2169 u122 122),Z3378⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z1611 u64 64) u160 160),Z2372,Z3818⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u70 Z1086 70),Z1834,Z2663⟩,⟨(R (R Z550 u44 44) u140 140),Z1307,Z2011,Z2891⟩,⟨(R u7 Z703 7),Z1492,(R (R Z2297 u61 61) u173 173),Z3427⟩,⟨Z880,Z1635,Z2435,Z4027⟩⟩,⟨⟨(R u1 Z376 1),(R u71 Z1139 71),(R Z1874 u5 5),(R u54 Z2707 54)⟩,⟨Z580,Z1386,Z2049,(R u54 Z3178 54)⟩,⟨Z745,Z1516,Z2331,Z3519⟩,⟨(R (R Z947 u67 67) u115 115),Z1693,Z2474,Z4059⟩⟩,⟨⟨Z431,(R Z1184 u8 8),(R u6 Z1918 6),(R u54 Z2762 54)⟩,⟨Z625,(R u91 Z1409 91),Z2122,(R (R Z3315 u124 124) u127 127)⟩,⟨(R Z786 u72 72),Z1536,Z2353,Z3661⟩,⟨Z999,Z1727,(R u57 (R u51 Z2502 51) 57),Z4106⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4151,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1048,Z1773,(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨Z474,(R u57 Z1235 57),(R u7 Z1977 7),(R (R Z2853 u115 115) u127 127)⟩,⟨(R u70 Z676 70),(R (R Z1479 u89 89) u125 125),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3385⟩,⟨Z854,Z1616,(R u43 Z2383 43),Z3825⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u70 Z1097 70),Z1841,(R u60 Z2667 60)⟩,⟨Z554,(R (R Z1319 u89 89) u122 122),Z2022,Z2904⟩,⟨(R u71 Z717 71),Z1497,Z2304,Z3446⟩,⟨Z889,Z1639,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4032⟩⟩,⟨⟨(R u1 Z383 1),(R u71 Z1150 71),Z1880,(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨Z599,(R u60 Z1390 60),(R Z2060 u72 72),(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨Z752,Z1520,Z2335,Z3546⟩,⟨Z964,Z1701,Z2480,Z4079⟩⟩,⟨⟨Z440,Z1191,(R u54 (R u6 Z1924 6) 54),(R u54 Z2767 54)⟩,⟨(R u6 Z638 6),Z1418,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3320⟩,⟨Z792,(R u91 Z1561 91),Z2358,Z3690⟩,⟨Z1004,Z1736,Z2541,Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R Z4161 u63 63) u127 127),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R Z1056 u69 69),Z1800,(R u51 Z2651 51)⟩,⟨(R u91 Z503 91),Z1275,(R u71 Z1993 71),Z2859⟩,⟨Z686,Z1483,Z2264,Z3412⟩,⟨Z863,Z1623,(R u43 Z2389 43),Z4015⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u7 Z1118 7),Z1848,Z2692⟩,⟨Z568,(R u123 (R u91 Z1355 91) 123),(R Z2033 u8 8),(R Z2909 u118 118)⟩,⟨(R u71 Z726 71),Z1506,(R (R Z2323 u105 105) u125 125),Z3488⟩,⟨(R u51 Z902 51),(R u1 Z1649 1),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4041⟩⟩,⟨⟨(R u65 Z399 65),(R u71 Z1156 71),Z1886,(R u54 Z2754 54)⟩,⟨Z609,(R u60 Z1394 60),(R u57 Z2072 57),(R (R Z3210 u118 118) u122 122)⟩,⟨(R Z761 u8 8),Z1526,Z2340,Z3582⟩,⟨Z978,(R Z1715 u2 2),Z2485,Z4091⟩⟩,⟨⟨Z450,Z1198,(R u70 Z1940 70),(R u54 Z2776 54)⟩,⟨(R u6 Z648 6),Z1434,Z2154,Z3328⟩,⟨(R u1 Z802 1),(R u91 Z1566 91),Z2362,Z3749⟩,⟨(R Z1025 u5 5),(R Z1744 u66 66),(R (R Z2565 u58 58) u178 178),Z4119⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u54 (R u6 Z1073 6) 54),(R (R Z1825 u44 44) u164 164),(R u51 Z2657 51)⟩,⟨Z527,(R (R Z1292 u58 58) u154 154),(R u71 Z2002 71),(R u54 Z2871 54)⟩,⟨(R u7 Z695 7),Z1487,(R (R Z2273 u107 107) u124 124),Z3420⟩,⟨Z873,Z1628,Z2410,Z4021⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u7 Z1127 7),Z1852,(R (R Z2698 u115 115) u124 124)⟩,⟨Z576,(R u123 (R u91 Z1367 91) 123),Z2042,(R u57 Z2927 57)⟩,⟨(R u71 Z732 71),Z1511,(R (R Z2327 u105 105) u125 125),Z3500⟩,⟨Z925,(R Z1661 u161 161),Z2467,Z4049⟩⟩,⟨⟨Z424,Z1172,(R Z1900 u69 69),(R u54 Z2758 54)⟩,⟨Z616,(R u91 Z1403 91),(R u57 (R u43 Z2080 43) 57),Z3310⟩,⟨Z775,Z1531,Z2345,Z3613⟩,⟨Z990,Z1721,(R u57 Z2493 57),Z4100⟩⟩,⟨⟨Z457,Z1207,(R Z1952 u118 118),(R u51 Z2807 51)⟩,⟨(R Z656 u142 142),(R (R Z1453 u61 61) u157 157),(R Z2165 u105 105),Z3372⟩,⟨(R Z814 u145 145),Z1587,Z2367,Z3810⟩,⟨Z1032,(R u51 Z1749 51),(R (R Z2591 u113 113) u122 122),Z4138⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2434321 ok2434321)
