import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s2313024 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 132507192107185) (lf 286727) (lf 286727)) (node (lf 6778331173) (lf 109961363914776) (lf 6778331173) (lf 6778331173)) (lf 4362592315) (lf 423388948615282714)) (node (node (lf 1302673) (lf 141304157634784) (lf 1302673) (lf 1302673)) (node (lf 25841543503907) (lf 138551887888456) (lf 25841543503907) (lf 25841543503907)) (lf 47834058006599) (lf 53332690051105)) (node (node (lf 118208171532435) (lf 3277119) (lf 118208171532435) (lf 118208171532435)) (lf 62126769446959) (lf 129206509461699) (lf 130857454854342)) (node (node (lf 12684894365) (lf 10200743943) (lf 12684894365) (lf 12684894365)) (lf 66524816023607) (lf 123709085556937) (lf 68727060930637))) (node (node (node (lf 1122437) (lf 9445818463007429755056) (lf 1122437) (lf 1122437)) (node (lf 56628540153895) (lf 123156577386536) (lf 56628540153895) (lf 56628540153895)) (lf 105015844126878) (lf 8389369947)) (node (node (lf 1319057) (lf 3178765) (lf 1319057) (lf 1319057)) (node (lf 1053937981860438178) (lf 125359358771296) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127007486173379) (lf 141302345474209)) (node (node (lf 101715094462601) (lf 3178833) (lf 101715094462601) (lf 101715094462601)) (lf 450611) (lf 14027432139) (lf 136905372803301)) (node (node (lf 10805829787) (lf 15033171975) (lf 10805829787) (lf 10805829787)) (lf 136901614297241) (lf 6241804357) (lf 139104396091621))) (node (node (node (lf 9740205143287027277830) (lf 141303956185305) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 127005875364007) (lf 131953610063926) (lf 127005875364007) (lf 127005875364007)) (lf 6644342851) (lf 139103053766813)) (node (node (lf 10403111059) (lf 3162395) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 136355146301546) (lf 15906218155) (lf 15906218155)) (lf 43985364615176) (lf 7181459491)) (node (node (lf 10404224882845128286226) (lf 3309933) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4093943829) (lf 6375989323) (lf 61030211084363)) (node (node (lf 53328528777241) (lf 11274616849) (lf 53328528777241) (lf 53328528777241)) (lf 105015911211163) (lf 51682885550102) (lf 62129856897071))) (node (node (node (lf 1286277) (lf 16980484317) (lf 1286277) (lf 1286277)) (node (lf 128104984289447) (lf 14630469696) (lf 128104984289447) (lf 128104984289447)) (lf 55530505183301) (lf 6376087583)) (node (node (lf 47830433718291) (lf 3326247) (lf 47830433718291) (lf 47830433718291)) (lf 7449468967) (lf 8560262138234951729288) (lf 15906676901)) (node (node (lf 1286173) (lf 12214902838) (lf 1286173) (lf 1286173)) (lf 105015777091751) (lf 1712209) (lf 1071986469458493610)) (node (node (lf 6644080675) (lf 15301640209) (lf 6644080675) (lf 6644080675)) (lf 4362575917) (lf 136904298930377) (lf 131407411994799)))) (node (node (node (node (lf 548899) (lf 141303419347177) (lf 548899) (lf 548899)) (node (lf 125905424130211) (lf 125354526933016) (lf 125905424130211) (lf 125905424130211)) (lf 4362592303) (lf 122610379350171)) (node (node (lf 1433735) (lf 3187075) (lf 1433735) (lf 1433735)) (node (lf 10994736874783114616866) (lf 126458199326806) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 56630687948871) (lf 53332622835744)) (node (node (lf 7895918115861830975622) (lf 3227973) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 62126769446953) (lf 1053955576194228418) (lf 1071984270166769830)) (node (node (lf 14832607389) (lf 12214255623) (lf 14832607389) (lf 14832607389)) (lf 4362543129) (lf 8265082710607389065360) (lf 110016382146554406048989228))) (node (node (node (lf 1105927) (lf 6577340466) (lf 1105927) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 131952670539816) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738356228145) (lf 6510321741)) (node (node (lf 1543675923) (lf 3293453) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 136354475212896) (lf 3020251173) (lf 3020251173)) (lf 8486430125394151096454) (lf 9445746397716005191840)) (node (node (lf 101715631349897) (lf 3277149) (lf 101715631349897) (lf 101715631349897)) (lf 3959873587) (lf 14027432133) (lf 128108474212521)) (node (node (lf 10671579287) (lf 15435874311) (lf 10671579287) (lf 10671579287)) (lf 136351858475160) (lf 6174687300) (lf 139104396091565))) (node (node (node (lf 7379382255801213173892) (lf 68726792364093) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1384489) (lf 109963645616186) (lf 1384489) (lf 1384489)) (lf 3615931174303144902723) (lf 1135028616763637916)) (node (node (lf 1677893651) (lf 3178785) (lf 1677893651) (lf 1677893651)) (node (lf 12684992677) (lf 138555109113976) (lf 12684992677) (lf 12684992677)) (lf 128107132035271) (lf 59930162520101)) (node (node (lf 87421711769747) (lf 3285391) (lf 87421711769747) (lf 87421711769747)) (lf 32988704571412) (lf 7449862223) (lf 61030076801067)) (node (node (lf 87046200935750735069642768) (lf 12482723857) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103366643761306) (lf 122609976533143) (lf 61030076833839))) (node (node (node (lf 1679517) (lf 1153060608667254972) (lf 1679517) (lf 1679517)) (node (lf 128104984289445) (lf 15704342592) (lf 128104984289445) (lf 128104984289445)) (lf 112713432342723) (lf 123710025195735)) (node (node (lf 47830836371475) (lf 3260715) (lf 47830836371475) (lf 47830836371475)) (lf 12819243183) (lf 58829979623499) (lf 61029808365639)) (node (node (lf 2214830101) (lf 14362386518) (lf 2214830101) (lf 2214830101)) (lf 104465954168998) (lf 62128917192783) (lf 62129722712165)) (node (node (lf 6644129827) (lf 15704342545) (lf 6644129827) (lf 6644129827)) (lf 68723839311901) (lf 1117015867454570696) (lf 1080995317645164718)))) (node (node (node (node (lf 1597573) (lf 141303419314385) (lf 1597573) (lf 1597573)) (node (lf 1026913085091496068) (lf 136349643374616) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 4228341791) (lf 999920078253801626)) (node (node (lf 1695919) (lf 3252619) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 138552827412566) (lf 102815948431523) (lf 102815948431523)) (lf 98531217821735768159698950) (lf 141302345490653)) (node (node (lf 18143619768329) (lf 3227975) (lf 18143619768329) (lf 18143619768329)) (lf 91882494649641645356941328) (lf 6241755211) (lf 128108608659657)) (node (node (lf 4228128799) (lf 524295) (lf 4228128799) (lf 4228128799)) (lf 8120639513) (lf 745555) (lf 139104396091627))) (node (node (node (lf 581639) (lf 16913465572) (lf 581639) (lf 581639)) (node (lf 100616656707747) (lf 12214337590) (lf 100616656707747) (lf 100616656707747)) (lf 292768064666533920) (lf 68725987057693)) (node (node (lf 1812127763) (lf 3244303) (lf 1812127763) (lf 1812127763)) (node (lf 4094042157) (lf 131956697071716) (lf 4094042157) (lf 4094042157)) (lf 1646665) (lf 6913040483)) (node (node (lf 7969822190145161576596) (lf 3244383) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959840787) (lf 15906480325) (lf 136904835670185)) (node (node (lf 14966579351) (lf 16107044871) (lf 14966579351) (lf 14966579351)) (lf 34638576115739) (lf 6174572564) (lf 9298240007367613317292))) (node (node (node (lf 630801) (lf 68726725247036) (lf 630801) (lf 630801)) (node (lf 252227970163589156) (lf 125356808634426) (lf 252227970163589156) (lf 252227970163589156)) (lf 111063963566275) (lf 53332690001999)) (node (node (lf 1946361877) (lf 3178789) (lf 1946361877) (lf 1946361877)) (lf 1433647) (lf 128107132035269) (lf 59380406698020)) (node (node (lf 120407060603027) (lf 3187075) (lf 120407060603027) (lf 120407060603027)) (lf 34638307680279) (lf 16040730831) (lf 486447590205374506)) (node (node (lf 123705863938201) (lf 13422362641) (lf 123705863938201) (lf 123705863938201)) (lf 35738222026797) (lf 999917878962077846) (lf 7449927727))) (node (node (node (lf 385041) (lf 770110) (lf 385041) (lf 385041)) (node (lf 128105521225897) (lf 117661166649416) (lf 128105521225897) (lf 128105521225897)) (lf 918844288368394372) (lf 123710025162911)) (node (node (lf 84023517438318590189256710) (lf 3244337) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16040452267) (lf 12175328519692063703115) (lf 60480052543526)) (node (node (lf 6241361941) (lf 15436128358) (lf 6241361941) (lf 6241361941)) (lf 104465886920854) (lf 62128917192777) (lf 68726792478821)) (node (node (lf 11476983971) (lf 16643981329) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 1117015867454455960) (lf 62129856946225)))) (node (node (node (node (lf 1335443) (lf 9445818464107210014896) (lf 1335443) (lf 1335443)) (node (lf 30239321546787) (lf 11274813480) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309487) (lf 1810525)) (node (node (lf 270353) (lf 3350935) (lf 270353) (lf 270353)) (node (lf 129204361715875) (lf 128657491050586) (lf 129204361715875) (lf 129204361715875)) (lf 118211393167559) (lf 123710025113761)) (node (node (lf 252219172996694024) (lf 3244363) (lf 252219172996694024) (lf 252219172996694024)) (lf 132503030833321) (lf 7315529805) (lf 132506789404841)) (node (node (lf 6375596059) (lf 14362001415) (lf 6375596059) (lf 6375596059)) (lf 66524279021593) (lf 5839151171) (lf 130307900350669))) (node (node (node (lf 1630343) (lf 17249018041) (lf 1630343) (lf 1630343)) (node (lf 127005875314855) (lf 123157516910646) (lf 127005875314855) (lf 127005875314855)) (lf 1597507) (lf 123709890977997)) (node (node (lf 5570256915) (lf 3162391) (lf 5570256915) (lf 5570256915)) (node (lf 7315365933) (lf 131956831289446) (lf 7315365933) (lf 7315365933)) (lf 44535120437257) (lf 7181492323)) (node (node (lf 1269787) (lf 3228003) (lf 1269787) (lf 1269787)) (lf 4094058517) (lf 5436465227) (lf 9150666052579047833768)) (node (node (lf 35736342749209) (lf 16912449543) (lf 35736342749209) (lf 35736342749209)) (lf 270248416591036442) (lf 52232641372183) (lf 62129856929871))) (node (node (node (lf 1207006484530167824) (lf 17249050813) (lf 1207006484530167824) (lf 1207006484530167824)) (node (lf 97318121824421) (lf 136351925076026) (lf 97318121824421) (lf 97318121824421)) (lf 5167947843) (lf 6510338079)) (node (node (lf 85771907383428) (lf 3162407) (lf 85771907383428) (lf 85771907383428)) (lf 3154468903) (lf 128107668906121) (lf 15906709733)) (node (node (lf 120409073901723) (lf 1089553) (lf 120409073901723) (lf 120409073901723)) (lf 279253966913945622) (lf 14966972615) (lf 130307900137643)) (node (node (lf 1335331) (lf 14630469649) (lf 1335331) (lf 1335331)) (lf 4094124061) (lf 123709622509721) (lf 132507192090799))) (node (node (node (lf 385055) (lf 141304224751841) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 126457259802696) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1026932878649892996) (lf 1008928926440472734)) (node (node (lf 118207768879251) (lf 3277117) (lf 118207768879251) (lf 118207768879251)) (lf 8781505959783715651750) (lf 120410282221763) (lf 131407277777095)) (node (node (lf 10537361557) (lf 16912523388) (lf 10537361557) (lf 10537361557)) (lf 3825655833) (lf 114912858317001) (lf 68726792478765)) (node (node (lf 55528088969251) (lf 92369177608216) (lf 55528088969251) (lf 55528088969251)) (lf 138551150198940) (lf 52233044189211) (lf 62129789599792))))) (node (node (node (node (node (lf 548871) (lf 141303419363561) (lf 548871) (lf 548871)) (node (lf 6778363941) (lf 117657945423896) (lf 6778363941) (lf 6778363941)) (lf 35738356211759) (lf 414381199000682522)) (node (node (lf 1433745) (lf 141304157569248) (lf 1433745) (lf 1433745)) (node (lf 58827831894059) (lf 119861129461846) (lf 58827831894059) (lf 58827831894059)) (lf 56630151028807) (lf 53332689952801)) (node (node (lf 118209782145171) (lf 3309887) (lf 118209782145171) (lf 118209782145171)) (lf 35737416605737) (lf 129207314800843) (lf 130857454854310)) (node (node (lf 14832378013) (lf 10201653272) (lf 14832378013) (lf 14832378013)) (lf 66524279136297) (lf 132505178579145) (lf 68727060930605))) (node (node (node (lf 1220741) (lf 811091) (lf 1220741) (lf 1220741)) (node (lf 56628003266595) (lf 125355600674856) (lf 56628003266595) (lf 56628003266595)) (lf 105015575691422) (lf 6241869853)) (node (node (lf 1450129) (lf 3195149) (lf 1450129) (lf 1450129)) (node (lf 1053944579064430763) (lf 126458870415456) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127008023044291) (lf 141302345375905)) (node (node (lf 119309428007063) (lf 3211601) (lf 119309428007063) (lf 119309428007063)) (lf 483379) (lf 13758980293) (lf 132506789388489)) (node (node (lf 10805829783) (lf 15033491552) (lf 10805829783) (lf 10805829783)) (lf 136901614182553) (lf 6241804309) (lf 132507057823949))) (node (node (node (lf 9740205152083120300038) (lf 141303956185273) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 6715398561535624495238) (lf 136351656640566) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5033746499) (lf 139103322218701)) (node (node (lf 84672462880915) (lf 3195163) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686309) (lf 138554169589866) (lf 11879686309) (lf 11879686309)) (lf 114912455614661) (lf 106993846205060452603936802)) (node (node (lf 10404368998033204142098) (lf 3342701) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 32989107339300) (lf 7449731147) (lf 61030211084331)) (node (node (lf 53330676293661) (lf 11275477032) (lf 53330676293661) (lf 53330676293661)) (lf 104466222637226) (lf 423386199232135190) (lf 7584211023))) (node (node (node (lf 1417349) (lf 16980484285) (lf 1417349) (lf 1417349)) (node (lf 128105521160359) (lf 15033172032) (lf 128105521160359) (lf 128105521160359)) (lf 6778593349) (lf 6376054863)) (node (node (lf 30238650343447) (lf 3162411) (lf 30238650343447) (lf 30238650343447)) (lf 7449600047) (lf 8560262142083443769480) (lf 130307497435301)) (node (node (lf 2214830107) (lf 12483338298) (lf 2214830107) (lf 2214830107)) (lf 105015777091735) (lf 44535523156041) (lf 129758144315562)) (node (node (lf 2886000675) (lf 15302008932) (lf 2886000675) (lf 2886000675)) (lf 4362575901) (lf 123709622395033) (lf 1080995317913796814)))) (node (node (node (node (lf 1161964990027153414) (lf 132507057856721) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 125905692565667) (lf 126454038577176) (lf 125905692565667) (lf 125905692565667)) (lf 4362592287) (lf 121510733373595)) (node (node (lf 1695879) (lf 3195139) (lf 1695879) (lf 1695879)) (node (lf 10994736881380318609451) (lf 128657222615126) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 98530627489893313900199942) (lf 53332488618016)) (node (node (lf 7896026205551422750854) (lf 3342661) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 91880723694654925561987088) (lf 1053962173398221003) (lf 130857387475110)) (node (node (lf 8117414157133615939732) (lf 12214919222) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8120705081) (lf 8855378520966094717072) (lf 110016824881924623630434348))) (node (node (node (lf 73735) (lf 2072825) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 136350717116456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356162593) (lf 8389402717)) (node (node (lf 1812111379) (lf 3326221) (lf 1812111379) (lf 1812111379)) (node (lf 4094009387) (lf 138553498501216) (lf 4094009387) (lf 4094009387)) (lf 8486466154191170060422) (lf 9445746397716005126304)) (node (node (lf 119309428072601) (lf 3342685) (lf 119309428072601) (lf 119309428072601)) (lf 3691405347) (lf 14832771277) (lf 136905372803273)) (node (node (lf 12819095707) (lf 15436144742) (lf 12819095707) (lf 12819095707)) (lf 136351858360472) (lf 6174687252) (lf 9298240007368016167116))) (node (node (node (lf 7379454313395251101828) (lf 8389492828) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786663461) (lf 117660227125306) (lf 26940786663461) (lf 26940786663461)) (lf 13356277955) (lf 1135030266232406172)) (node (node (lf 1946329107) (lf 3211553) (lf 1946329107) (lf 1946329107)) (lf 15906218149) (lf 114912455614601) (lf 55531981545509)) (node (node (lf 102815008792731) (lf 3309935) (lf 102815008792731) (lf 102815008792731)) (lf 32989107224596) (lf 14027448523) (lf 495455339820105802)) (node (node (lf 87046201075363972919820304) (lf 12483436602) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 104466155389082) (lf 122060287959238) (lf 7449960527))) (node (node (node (lf 1679533) (lf 7449862207) (lf 1679533) (lf 1679533)) (node (lf 101716168319113) (lf 16107044928) (lf 101716168319113) (lf 101716168319113)) (lf 125907571876035) (lf 123710025195727)) (node (node (lf 47832446984211) (lf 3309867) (lf 47832446984211) (lf 47832446984211)) (lf 16040468655) (lf 58829979607107) (lf 61029808365607)) (node (node (lf 4093911069) (lf 14630821978) (lf 4093911069) (lf 4093911069)) (lf 104465954168982) (lf 53331750395977) (lf 68727060930667)) (node (node (lf 3615787041520735256611) (lf 15704662122) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 8389107757) (lf 1117015867454570648) (lf 1076488969238724782)))) (node (node (node (node (lf 1204359) (lf 141303419314353) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 138548666662936) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 4228309039) (lf 122060556427418)) (node (node (lf 927837191354318982) (lf 3260675) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204227498147) (lf 123159932829786) (lf 129204227498147) (lf 129204227498147)) (lf 113812943986883) (lf 123710025179345)) (node (node (lf 18143619751945) (lf 3342663) (lf 18143619751945) (lf 18143619751945)) (lf 97318524526761) (lf 7315497035) (lf 128108608659625)) (node (node (lf 6375612447) (lf 1105984) (lf 6375612447) (lf 6375612447)) (lf 35737953443865) (lf 680003) (lf 132507057873101))) (node (node (node (lf 1122439) (lf 2039929) (lf 1122439) (lf 1122439)) (node (lf 127004935774371) (lf 109963377180726) (lf 127004935774371) (lf 127004935774371)) (lf 292768064666468384) (lf 8389369933)) (node (node (lf 3422740499) (lf 3260687) (lf 3422740499) (lf 3422740499)) (node (lf 7315267629) (lf 136354743648356) (lf 7315267629) (lf 7315267629)) (lf 44535120453701) (lf 7181475939)) (node (node (lf 7969822186296669536392) (lf 3277151) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3825623077) (lf 15906611405) (lf 9150666052579048063176)) (node (node (lf 14966841503) (lf 16107233392) (lf 14966841503) (lf 14966841503)) (lf 279256166205636650) (lf 1761367) (lf 1957999))) (node (node (node (lf 368669) (lf 68726725247036) (lf 368669) (lf 368669)) (node (lf 252224121671548936) (lf 126456320278586) (lf 252224121671548936) (lf 252224121671548936)) (lf 1613893) (lf 6510338135)) (node (node (lf 204821) (lf 3195173) (lf 204821) (lf 204821)) (lf 3288719399) (lf 128107668906181) (lf 55531914428452)) (node (node (lf 120409073885339) (lf 3219847) (lf 120409073885339) (lf 120409073885339)) (lf 30239992635415) (lf 13893198023) (lf 495454789460115498)) (node (node (lf 725166411895472272) (lf 13422960712) (lf 725166411895472272) (lf 725166411895472272)) (lf 35738222026781) (lf 122060220711062) (lf 110620845065368920025317422))) (node (node (node (lf 647185) (lf 7382745150) (lf 647185) (lf 647185)) (node (lf 6789194545579406164104) (lf 119860189937736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8412634141899923931268) (lf 122610245099727)) (node (node (lf 84023517546408279848181766) (lf 3309873) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 12819226791) (lf 113813212455107) (lf 56631426072614)) (node (node (lf 6241624093) (lf 15704563818) (lf 6241624093) (lf 6241624093)) (lf 1515577) (lf 101553310987325458780586000) (lf 59930565189709)) (node (node (lf 93469629776035) (lf 16644186232) (lf 93469629776035) (lf 93469629776035)) (lf 139100906021021) (lf 1794139) (lf 62129856716849)))) (node (node (node (node (lf 1597587) (lf 8892402629997261095088) (lf 1597587) (lf 1597587)) (node (lf 56627600613411) (lf 109962437656616) (lf 56627600613411) (lf 56627600613411)) (lf 105015911309471) (lf 6510321755)) (node (node (lf 401425) (lf 3178761) (lf 401425) (lf 401425)) (node (lf 129205167055019) (lf 131956025983066) (lf 129205167055019) (lf 129205167055019)) (lf 127007486189767) (lf 123709890961617)) (node (node (lf 252219172996677640) (lf 3260747) (lf 252219172996677640) (lf 252219172996677640)) (lf 797232803100295312) (lf 6241755205) (lf 136904835915977)) (node (node (lf 4228112407) (lf 14362402902) (lf 4228112407) (lf 4228112407)) (lf 94300641436780481776779288) (lf 5839151123) (lf 130307900350637))) (node (node (node (lf 1122313) (lf 16712016089) (lf 1122313) (lf 1122313)) (node (lf 100617059360931) (lf 125356540198966) (lf 100617059360931) (lf 100617059360931)) (lf 4765294659) (lf 139103322218715)) (node (node (lf 3025491222364862709779) (lf 3211543) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 11879686315) (lf 136354877866086) (lf 11879686315) (lf 11879686315)) (lf 43985364631620) (lf 6913024067)) (node (node (lf 32437539397651) (lf 3309923) (lf 32437539397651) (lf 32437539397651)) (lf 3422855189) (lf 5436465223) (lf 9150666052578913616040)) (node (node (lf 53328528793625) (lf 16912539772) (lf 53328528793625) (lf 53328528793625)) (lf 279255615845777434) (lf 51682885648454) (lf 62129856929839))) (node (node (node (lf 1286289) (lf 141304224653533) (lf 1286289) (lf 1286289)) (node (lf 128104447402149) (lf 138550948364346) (lf 128104447402149) (lf 128104447402149)) (lf 55530505150531) (lf 52232909938767)) (node (node (lf 85772108734596) (lf 3211559) (lf 85772108734596) (lf 85772108734596)) (lf 4228243499) (lf 8560262142083443769540) (lf 130307766132933)) (node (node (lf 120409073868947) (lf 1187973) (lf 120409073868947) (lf 120409073868947)) (lf 252231819058266134) (lf 16040714439) (lf 131407411765419)) (node (node (lf 2617548835) (lf 14630920282) (lf 2617548835) (lf 2617548835)) (lf 8389107771) (lf 136903762043081) (lf 132507192058063))) (node (node (node (lf 647199) (lf 141304224686305) (lf 647199) (lf 647199)) (node (lf 8560118009301034123400) (lf 128656283091016) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1630279) (lf 1004422578034032798)) (node (node (lf 100615985504407) (lf 3309885) (lf 100615985504407) (lf 100615985504407)) (lf 1450033) (lf 129206375243971) (lf 131407277777063)) (node (node (lf 12684861595) (lf 1187847) (lf 12684861595) (lf 12684861595)) (lf 8120639543) (lf 123709085573321) (lf 68727060930661)) (node (node (lf 6778298403) (lf 100065759117336) (lf 6778298403) (lf 6778298403)) (lf 138551150084252) (lf 51133398278171) (lf 62129655382064))))) (node (node (node (node (node (lf 286739) (lf 132507192074449) (lf 286739) (lf 286739)) (node (lf 10773348923201055662114) (lf 119856968712216) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 35738356211743) (lf 423388398255423514)) (node (node (lf 1695889) (lf 141303889133792) (lf 1695889) (lf 1695889)) (node (lf 58827831861283) (lf 123159664394326) (lf 58827831861283) (lf 58827831861283)) (lf 56630687899719) (lf 53332622934096)) (node (node (lf 118209782210711) (lf 3350935) (lf 118209782210711) (lf 118209782210711)) (lf 62125695672361) (lf 129207314768067) (lf 1071984270166769830)) (node (node (lf 12684861589) (lf 11274616839) (lf 12684861589) (lf 12684861589)) (lf 66524279136281) (lf 132506252353741) (lf 68726792429645))) (node (node (node (lf 1351813) (lf 811059) (lf 1351813) (lf 1351813)) (node (lf 56628540137507) (lf 126455112319016) (lf 56628540137507) (lf 56628540137507)) (lf 35738356260913) (lf 68725718605901)) (node (node (lf 1712273) (lf 3244301) (lf 1712273) (lf 1712273)) (node (lf 1417261) (lf 128657893703776) (lf 1417261) (lf 1417261)) (lf 127008023109831) (lf 9445746397716005191888)) (node (node (lf 101715094446217) (lf 3342673) (lf 101715094446217) (lf 101715094446217)) (lf 417827) (lf 14832738507) (lf 132506789388457)) (node (node (lf 12819112095) (lf 15301640199) (lf 12819112095) (lf 12819112095)) (lf 101717040758936) (lf 5570600981) (lf 132507057823917))) (node (node (node (lf 110512261243017) (lf 1153058409375531192) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486285992611741450374) (lf 138550679928886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5570617411) (lf 139103322218653)) (node (node (lf 1220629) (lf 3244315) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 136355548954736) (lf 12685025453) (lf 12685025453)) (lf 119310502125765) (lf 1876069)) (node (node (lf 10404369013426501156891) (lf 3162479) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 32989107339284) (lf 6375989319) (lf 59930565173291)) (node (node (lf 53330676293657) (lf 12214255633) (lf 53330676293657) (lf 53330676293657)) (lf 104466222637210) (lf 122610110881991) (lf 7584210991))) (node (node (node (lf 1679493) (lf 16980353213) (lf 1679493) (lf 1679493)) (node (lf 128104447402121) (lf 15301640256) (lf 128104447402121) (lf 128104447402121)) (lf 6778626117) (lf 6376054815)) (node (node (lf 47830836387863) (lf 3195179) (lf 47830836387863) (lf 47830836387863)) (lf 11879702699) (lf 8560262142083443753096) (lf 1062977070777794724)) (node (node (lf 1946378261) (lf 1089600) (lf 1946378261) (lf 1946378261)) (lf 101717107859607) (lf 53331750412361) (lf 130857655943338)) (node (node (lf 3422871587) (lf 15435874321) (lf 3422871587) (lf 3422871587)) (lf 8389140541) (lf 136904298930329) (lf 1080995317913796782)))) (node (node (node (node (lf 1204357) (lf 141303419347121) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 128653061865496) (lf 125905692598437) (lf 125905692598437)) (lf 4228341815) (lf 122610245001371)) (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 131955757547606) (lf 102816082665643) (lf 102816082665643)) (lf 98531217785703672605851654) (lf 123710025212121)) (node (node (lf 1253401) (lf 3162439) (lf 1253401) (lf 1253401)) (lf 91882494582086001678942224) (lf 1679437) (lf 132506789404901)) (node (node (lf 1302559) (lf 12482723847) (lf 1302559) (lf 1302559)) (lf 3825541145) (lf 8855446076609906966672) (lf 110016824868412175078228012))) (node (node (node (lf 188423) (lf 2040037) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 138549740404776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738221944865) (lf 6510321693)) (node (node (lf 3422724115) (lf 3162383) (lf 3422724115) (lf 3422724115)) (node (lf 7315234859) (lf 126459138850916) (lf 7315234859) (lf 7315234859)) (lf 8486466157489772093574) (lf 9445746397715736690848)) (node (node (lf 6789122479188201341064) (lf 3162463) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3691405331) (lf 15906513101) (lf 136905372803241)) (node (node (lf 14966579355) (lf 15704342535) (lf 14966579355) (lf 14966579355)) (lf 1531963) (lf 5503483924) (lf 9298240007368016167084))) (node (node (node (lf 237585) (lf 8389492796) (lf 237585) (lf 237585)) (node (lf 26940786663433) (lf 119859250413626) (lf 26940786663433) (lf 26940786663433)) (lf 13624713411) (lf 1826911)) (node (node (lf 172051) (lf 3244321) (lf 172051) (lf 172051)) (lf 15906349229) (lf 128107668906183) (lf 59930162274341)) (node (node (lf 120407194837147) (lf 3342703) (lf 120407194837147) (lf 120407194837147)) (lf 1499191) (lf 14027448519) (lf 495455339820105770)) (node (node (lf 123705863954589) (lf 524305) (lf 123705863954589) (lf 123705863954589)) (lf 1548349) (lf 122060287959190) (lf 7449960495))) (node (node (node (lf 918828892453732484) (lf 901214) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160357) (lf 16643981376) (lf 128105521160357) (lf 128105521160357)) (lf 125907840311491) (lf 123710025195679)) (node (node (lf 47832447049751) (lf 3178801) (lf 47832447049751) (lf 47832447049751)) (lf 11745452199) (lf 12175256455500821782594) (lf 61029808136231)) (node (node (lf 6241394717) (lf 15033475168) (lf 6241394717) (lf 6241394717)) (lf 101167352037526) (lf 62127843418185) (lf 62129722712141)) (node (node (lf 11208532131) (lf 16107044881) (lf 11208532131) (lf 11208532131)) (lf 8389107741) (lf 1117012018962432152) (lf 1974385)))) (node (node (node (node (lf 1335431) (lf 141303419117745) (lf 1335431) (lf 1335431)) (node (lf 1026915284316102788) (lf 100066832859176) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 4228309023) (lf 120960977551514)) (node (node (lf 1187857) (lf 3293443) (lf 1187857) (lf 1187857)) (node (lf 129205167038635) (lf 125358956118106) (lf 129205167038635) (lf 129205167038635)) (lf 118210990497987) (lf 141302345490649)) (node (node (lf 252219172996694036) (lf 3162443) (lf 252219172996694036) (lf 252219172996694036)) (lf 132503030849709) (lf 5436448837) (lf 136905372803303)) (node (node (lf 2080595991) (lf 13422362631) (lf 2080595991) (lf 2080595991)) (lf 66524816023593) (lf 679955) (lf 132507057873069))) (node (node (node (lf 1237127) (lf 17249018089) (lf 1237127) (lf 1237127)) (node (lf 100617059377319) (lf 117659958689846) (lf 100617059377319) (lf 100617059377319)) (lf 292768064398032928) (lf 8389369885)) (node (node (lf 5570224147) (lf 3293455) (lf 5570224147) (lf 5570224147)) (node (lf 4094009381) (lf 138553766936676) (lf 4094009381) (lf 4094009381)) (lf 40136939708425) (lf 6778806339)) (node (node (lf 7969822190145161576584) (lf 3318163) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825623061) (lf 8707854109071898132676) (lf 9150666052579048063144)) (node (node (lf 8191210140627843104918) (lf 16643981319) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 279256166205636634) (lf 52232641470535) (lf 62129856929895))) (node (node (node (lf 630813) (lf 17249050861) (lf 630813) (lf 630813)) (node (lf 252227970163589128) (lf 128655343566906) (lf 252227970163589128) (lf 252227970163589128)) (lf 4899512387) (lf 53332690001951)) (node (node (lf 237589) (lf 3227941) (lf 237589) (lf 237589)) (lf 4228259887) (lf 128106595131529) (lf 486444291670442020)) (node (node (lf 102815008776339) (lf 1089543) (lf 102815008776339) (lf 102815008776339)) (lf 34638307581975) (lf 14966972619) (lf 131407546245323)) (node (node (lf 1008894837821505680) (lf 14362001425) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 68723839311931) (lf 123709622509769) (lf 132507192090855))) (node (node (node (lf 385031) (lf 7382745150) (lf 385031) (lf 385031)) (node (lf 8560118009301034123428) (lf 123158724870216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1026930679425286276) (lf 122610245099679)) (node (node (lf 84023517546408279781031942) (lf 3326257) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16040452263) (lf 120410416455883) (lf 60480052314150)) (node (node (lf 3394471143134332141588) (lf 16107217008) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 4362543159) (lf 101553901283135817486237712) (lf 59930565189677)) (node (node (lf 1351717) (lf 16912449553) (lf 1351717) (lf 1351717)) (lf 103916332482716) (lf 52233044189267) (lf 62129789829200)))) (node (node (node (node (lf 1597603) (lf 9445818464107209818288) (lf 1597603) (lf 1597603)) (node (lf 30239724216359) (lf 117659019165736) (lf 30239724216359) (lf 30239724216359)) (lf 105015844192430) (lf 68725987057755)) (node (node (lf 663569) (lf 3211529) (lf 663569) (lf 663569)) (node (lf 129205167022243) (lf 136354072559706) (lf 129205167022243) (lf 129205167022243)) (lf 127008023060679) (lf 141302345474265)) (node (node (lf 101715631349911) (lf 3293515) (lf 101715631349911) (lf 101715631349911)) (lf 1080961229026328720) (lf 7315497029) (lf 136904835915945)) (node (node (lf 6375596055) (lf 14630469639) (lf 6375596055) (lf 6375596055)) (lf 101717107875993) (lf 6107586627) (lf 139104127639757))) (node (node (node (lf 40134926082057) (lf 16712016057) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005338427555) (lf 126456051843126) (lf 127005338427555) (lf 127005338427555)) (lf 5033730115) (lf 123709890977949)) (node (node (lf 10134659219) (lf 3227927) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 138553901154406) (lf 11611234469) (lf 11611234469)) (lf 40136872591368) (lf 6913024035)) (node (node (lf 50031738740763) (lf 3178861) (lf 50031738740763) (lf 50031738740763)) (lf 4094107669) (lf 6376005711) (lf 1925227)) (node (node (lf 53330676293663) (lf 10200743953) (lf 53330676293663) (lf 53330676293663)) (lf 105016045559963) (lf 51682885648406) (lf 7584211047))) (node (node (node (lf 1417361) (lf 141304224653501) (lf 1417361) (lf 1417361)) (node (lf 101716705222823) (lf 13422362688) (lf 101716705222823) (lf 101716705222823)) (lf 6778560579) (lf 6376087639)) (node (node (lf 1237015) (lf 3227943) (lf 1237015) (lf 1237015)) (lf 7449468971) (lf 7969930299079227113608) (lf 15638241477)) (node (node (lf 837756402579759250) (lf 10201636888) (lf 837756402579759250) (lf 837756402579759250)) (lf 279253966913847318) (lf 16040845519) (lf 130857723322570)) (node (node (lf 2885984291) (lf 15033171985) (lf 2885984291) (lf 2885984291)) (lf 68723570860077) (lf 119311441666201) (lf 132507192058031))) (node (node (node (lf 647215) (lf 141303956250849) (lf 647215) (lf 647215)) (node (lf 8560118009301034107016) (lf 131954818023496) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 47833655337027) (lf 1843297)) (node (node (lf 118208171548823) (lf 3162431) (lf 118208171548823) (lf 118208171548823)) (lf 35737416622121) (lf 129207314784459) (lf 128108608413863)) (node (node (lf 14832345243) (lf 1105937) (lf 14832345243) (lf 14832345243)) (lf 35737953558569) (lf 132505178595529) (lf 62129722662989)) (node (node (lf 3020234789) (lf 102264782405656) (lf 3020234789) (lf 3020234789)) (lf 1564735) (lf 52232909905947) (lf 141303419363565))))) (node (node (node (node (node (lf 548883) (lf 132507192074417) (lf 548883) (lf 548883)) (node (lf 95119098552483) (lf 123155503644696) (lf 95119098552483) (lf 95119098552483)) (lf 4362592311) (lf 122610379350219)) (node (node (lf 1302663) (lf 3162371) (lf 1302663) (lf 1302663)) (node (lf 10994520702001000833058) (lf 125358687682646) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630687883331) (lf 53332622934048)) (node (node (lf 6715326495144419672198) (lf 3195205) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 62126769446957) (lf 981897982156300482) (lf 127558852591782)) (node (node (lf 14832345237) (lf 11275395112) (lf 14832345237) (lf 14832345237)) (lf 4362543145) (lf 132506252353737) (lf 68726792429613))) (node (node (node (lf 1613957) (lf 679987) (lf 1613957) (lf 1613957)) (node (lf 56628540203047) (lf 128654135607336) (lf 56628540203047) (lf 56628540203047)) (lf 35738356260897) (lf 68725718605853)) (node (node (lf 1204243) (lf 3260685) (lf 1204243) (lf 1204243)) (node (lf 3288703019) (lf 131956428636256) (lf 3288703019) (lf 3288703019)) (lf 7896134315035445444742) (lf 8302034753247350751392)) (node (node (lf 119309428007061) (lf 3195229) (lf 119309428007061) (lf 119309428007061)) (lf 417811) (lf 15906480331) (lf 136904835899561)) (node (node (lf 14966595743) (lf 15301927012) (lf 14966595743) (lf 14966595743)) (lf 136351858475176) (lf 6241689621) (lf 139104396091597))) (node (node (node (lf 6198790635083801870468) (lf 2072701) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322024707295297670) (lf 12482773050) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6644359235) (lf 1008927827197264028)) (node (node (lf 1677893651) (lf 3277083) (lf 1677893651) (lf 1677893651)) (node (lf 15906250925) (lf 138554572243056) (lf 15906250925) (lf 15906250925)) (lf 128106595147973) (lf 59930162520133)) (node (node (lf 10404369013426501148690) (lf 3211631) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 30789681315860) (lf 7449731143) (lf 61030076801099)) (node (node (lf 87045020344130017658339344) (lf 12215001142) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 855787295844155546) (lf 122610110881943) (lf 7449960551))) (node (node (node (lf 1417373) (lf 139104127525053) (lf 1417373) (lf 1417373)) (node (lf 101716705222821) (lf 15435874368) (lf 101716705222821) (lf 101716705222821)) (lf 11953940561512800755778) (lf 105784551419033653416149022)) (node (node (lf 47832447000599) (lf 3244331) (lf 47832447000599) (lf 47832447000599)) (lf 11879702695) (lf 1663051) (lf 1892455)) (node (node (lf 6241361947) (lf 13422862408) (lf 6241361947) (lf 6241361947)) (lf 105015642742935) (lf 62127843434569) (lf 1941613)) (node (node (lf 6644097059) (lf 15436226662) (lf 6644097059) (lf 6644097059)) (lf 68723839311917) (lf 136903761928345) (lf 1080995317913600174)))) (node (node (node (node (lf 1335429) (lf 132507057660081) (lf 1335429) (lf 1335429)) (node (lf 774711505958748292) (lf 131951596797976) (lf 774711505958748292) (lf 774711505958748292)) (lf 4228341807) (lf 122060556427466)) (node (node (lf 1695903) (lf 3227907) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 136353804124246) (lf 129204361732267) (lf 129204361732267)) (lf 98531217821735768226848774) (lf 123710025212113)) (node (node (lf 18143619768341) (lf 3211591) (lf 18143619768341) (lf 18143619768341)) (lf 91882494649641645491191824) (lf 5167996997) (lf 136904835916005)) (node (node (lf 2214846487) (lf 12483354682) (lf 2214846487) (lf 2214846487)) (lf 8120639529) (lf 712787) (lf 132507057873125))) (node (node (node (lf 319495) (lf 2072805) (lf 319495) (lf 319495)) (node (lf 96218610196643) (lf 102266795671606) (lf 96218610196643) (lf 96218610196643)) (lf 292768064666533936) (lf 68725987057741)) (node (node (lf 5570207763) (lf 3211535) (lf 5570207763) (lf 5570207763)) (node (lf 3288703013) (lf 128658162139236) (lf 3288703013) (lf 3288703013)) (lf 8486466157489704943750) (lf 9445746396616225063072)) (node (node (lf 7969714099905612644488) (lf 3211615) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959840803) (lf 14832738501) (lf 132506789159081)) (node (node (lf 12819095703) (lf 15704580202) (lf 12819095703) (lf 12819095703)) (lf 34638576115755) (lf 50583038361620) (lf 9298226494919463764140))) (node (node (node (lf 368657) (lf 8389361724) (lf 368657) (lf 368657)) (node (lf 26940786647049) (lf 123157785346106) (lf 26940786647049) (lf 26940786647049)) (lf 13624729795) (lf 6510338139)) (node (node (lf 1946361877) (lf 3277089) (lf 1946361877) (lf 1946361877)) (lf 8707709976289488486564) (lf 128106595147913) (lf 59380406698052)) (node (node (lf 102814874558611) (lf 3252619) (lf 102814874558611) (lf 102814874558611)) (lf 34638307680295) (lf 14966989007) (lf 495455339819909162)) (node (node (lf 123705863954585) (lf 1187904) (lf 123705863954585) (lf 123705863954585)) (lf 4362575931) (lf 118761685827734) (lf 7449927759))) (node (node (node (lf 253969) (lf 901182) (lf 253969) (lf 253969)) (node (lf 101716705222793) (lf 16912449600) (lf 101716705222793) (lf 101716705222793)) (lf 125907840344261) (lf 123710025162959)) (node (node (lf 84022336846697872777953286) (lf 3211569) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12819226795) (lf 12175328513094859710530) (lf 60480052543558)) (node (node (lf 4093878293) (lf 15301910628) (lf 4093878293) (lf 4093878293)) (lf 855785096552431766) (lf 62128917192781) (lf 62129722712109)) (node (node (lf 11476967587) (lf 16107315312) (lf 11476967587) (lf 11476967587)) (lf 95509714830349899919622172) (lf 9150593986187843141784) (lf 62129856946257)))) (node (node (node (node (lf 1597575) (lf 9445818464107210014928) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 102265856147496) (lf 1368103) (lf 1368103)) (lf 96111964126363120197550110) (lf 122060489179290)) (node (node (lf 139273) (lf 3326211) (lf 139273) (lf 139273)) (node (lf 102816082649251) (lf 126458467762266) (lf 102816082649251) (lf 102816082649251)) (lf 127007083520195) (lf 141302345490641)) (node (node (lf 252215324504653832) (lf 3195211) (lf 252215324504653832) (lf 252215324504653832)) (lf 132503030849705) (lf 6241787981) (lf 132506789404873)) (node (node (lf 4228112411) (lf 13422878792) (lf 4228112411) (lf 4228112411)) (lf 66524816023577) (lf 6107619411) (lf 139104127639781))) (node (node (node (lf 1368199) (lf 17249018073) (lf 1368199) (lf 1368199)) (node (lf 127005338443943) (lf 119858981978166) (lf 127005338443943) (lf 127005338443943)) (lf 292766964886405152) (lf 105181121531399715726917660)) (node (node (lf 3422773267) (lf 3326223) (lf 3422773267) (lf 3422773267)) (node (lf 7315234853) (lf 128658296356966) (lf 7315234853) (lf 7315234853)) (lf 44535120453641) (lf 6778806307)) (node (node (lf 7969822190145161560200) (lf 3342687) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4094058533) (lf 1695823) (lf 9150634525732254580904)) (node (node (lf 1318945) (lf 16644104312) (lf 1318945) (lf 1318945)) (lf 279256166205571098) (lf 47834326425623) (lf 7584211051))) (node (node (node (lf 630829) (lf 17249050845) (lf 630829) (lf 630829)) (node (lf 252227970163572744) (lf 131953878499386) (lf 252227970163572744) (lf 252227970163572744)) (lf 55530236715075) (lf 6510338127)) (node (node (lf 86321931657363) (lf 3309861) (lf 86321931657363) (lf 86321931657363)) (lf 7449485359) (lf 128107668971721) (lf 59380406452260)) (node (node (lf 120407194820755) (lf 1106053) (lf 120407194820755) (lf 120407194820755)) (lf 279253966913945638) (lf 16040714443) (lf 131407546245291)) (node (node (lf 1008894837821472912) (lf 14362484822) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 4094124077) (lf 136904298930391) (lf 132507192090831))) (node (node (node (lf 647175) (lf 141304224751857) (lf 647175) (lf 647175)) (node (lf 8560081976655523119240) (lf 125357748158536) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1026932878448541828) (lf 1008928926708908190)) (node (node (lf 100615582834835) (lf 3227961) (lf 100615582834835) (lf 100615582834835)) (lf 16040583343) (lf 129206509478091) (lf 495452590436827174)) (node (node (lf 10805813403) (lf 16644087928) (lf 10805813403) (lf 10805813403)) (lf 3825655849) (lf 101553901350691461298487312) (lf 68726792478797)) (node (node (lf 2751766563) (lf 16912621692) (lf 2751766563) (lf 2751766563)) (lf 138551150198956) (lf 52233044189259) (lf 62129789829168)))) (node (node (node (node (lf 873787397950718084) (lf 9445818464106941382832) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003282983) (lf 119858042454056) (lf 56628003282983) (lf 56628003282983)) (lf 105015844192414) (lf 6241869901)) (node (node (lf 1187977) (lf 3227913) (lf 1187977) (lf 1187977)) (node (lf 837765199746654370) (lf 138553095848026) (lf 837765199746654370) (lf 837765199746654370)) (lf 118211393151171) (lf 141302345474257)) (node (node (lf 119307817394327) (lf 3342667) (lf 119307817394327) (lf 119307817394327)) (lf 1080961228892078224) (lf 7315628109) (lf 128108608430249)) (node (node (lf 6375858207) (lf 14630838362) (lf 6375858207) (lf 6375858207)) (lf 136901614297257) (lf 6107586579) (lf 139104127639725))) (node (node (node (lf 9740061028098951421958) (lf 16711884985) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 127005875298467) (lf 128655075131446) (lf 127005875298467) (lf 127005875298467)) (lf 5570601027) (lf 139103053766861)) (node (node (lf 10403094675) (lf 3277079) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 131957099724906) (lf 12684992683) (lf 12684992683)) (lf 43985364631560) (lf 7181459523)) (node (node (lf 50031738707987) (lf 3195245) (lf 50031738707987) (lf 50031738707987)) (lf 3825508373) (lf 7449747535) (lf 61030211084387)) (node (node (lf 35736342732825) (lf 10201735192) (lf 35736342732825) (lf 35736342732825)) (lf 103916399583387) (lf 47834259308566) (lf 62129856897103))) (node (node (node (lf 1679505) (lf 141304224522429) (lf 1679505) (lf 1679505)) (node (lf 97318121824393) (lf 14362001472) (lf 97318121824393) (lf 97318121824393)) (lf 5167980613) (lf 6376087631)) (node (node (lf 30238247673875) (lf 3309863) (lf 30238247673875) (lf 30238247673875)) (lf 4228243495) (lf 8560226109437932765320) (lf 15638241445)) (node (node (lf 981871590655615122) (lf 11275378728) (lf 981871590655615122) (lf 981871590655615122)) (lf 279253416822489110) (lf 8781650092566125297862) (lf 130857723322538)) (node (node (lf 3422855203) (lf 15033573472) (lf 3422855203) (lf 3422855203)) (lf 68723570860061) (lf 136903762043033) (lf 131407411994831))) (node (node (node (lf 9961593105864873607174) (lf 141304157634800) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 136352864600136) (lf 1400875) (lf 1400875)) (lf 56629748359235) (lf 53332690051153)) (node (node (lf 118209782161559) (lf 3211583) (lf 118209782161559) (lf 118209782161559)) (lf 62125695688745) (lf 120410416439491) (lf 131407143297191)) (node (node (lf 10805813397) (lf 1187975) (lf 10805813397) (lf 10805813397)) (lf 35737953558553) (lf 132506252353743) (lf 62129722662957)) (node (node (lf 55528357437477) (lf 10201071640) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244535) (lf 423388948615282762) (lf 132507192107217))))))
set_option maxRecDepth 524288 in
private def p2313024 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34c5b54c358f8e1bc2618c3cf086130a606e85d2980b0e2c19183cf0685237658c89c69123301441589cf105e278c6148c3113ce27ac359897b012a020c02e87c70de21bbc436886f042e0b7c2a2819f07fa101c200807f138e272c458837106d20f0c4488123054223741d581d9049208a2618c82f13c620ac4f9838b13d61acc051809f186a07d41008c31138630e413b87190e3e27bc4e98c3b8ed2300a61cc08300ba085c11982390542271c1ab83fd07fe30de1e189ca986b1acc05280a3013e2cbc36886d313a61d9c3b4845313de308c41084df10f611ec24e89df13ae30ce2c78c2f8ca616ea614cc05105627cc4e7838b13d620bc4f186b312f602940518095079a21644318c29185e30c4368876913de308c4104c318642271c41380a3013e07d4100833b138616b411c827708c61c7c4e94c2f980a02544bd89eb105627cc41789e3079a273c1c5885910c630a419089c70d66029405180850106279c3f587c7103a1bc443789ef042e0ff43b487f706d20dc4368842b01ba048c19d8115137d30b638f8700985708e41b84c298d6620a41a283430b2a164c2d280d503f6080c00586cf110e1dcc4448c2791420162612c64d0d55308e38b871913a6270c1008b2e98430ff44374c05980a277c4fb862b183f302c4e74c1b8ee2212a60ac62b109530164fb8c15106e27cc60289d70baa17644e989bf0722034c4f58c1b0ef2273c1f28c0b068a18d44138c1f0b59301660a8837180a274c2f189bf0b1e27cc4fb89eb0722034c41885ab0b5a306c42484530ece1dac1a589ef03ea1c8c3724c05982a20dc4f985b30d2a19f460289eb13ee025404280830102017c02e805b096217b40868c1b0ef2273c1fd83e50716302c310863513b6184c3078509003600743bb805902ba0a8445183c3111a0ff44658871086219940e44c1f92f6025422f84550b4e01641a583451142077c60ec32715e9306e42683e5139d306643783fd0785305e22984de95eb222457a4c15980a029405086ab0c9a27ac051805f00ba21b43d987b713de207440f86d90f5d304e24285ba980b27dc02f805b0c32192c34e8c0513a617542f189d7182326fc607c58f181b034c2d54c05909627ac05280a30ece1dac4f78c051041302e1f2884e980b27ac05280a3010a020c60289e30e1a1b643f5881c98130c8c603c0d30689301635987711807118c367494b80fe1f4c45a8935129524564a8891487f31134291847687ef0fe403383f6980308e413d4bff847a1c1a5fec7dd047a1c0a5eec4a517b92fee297847097f3128c5fc87010ba61f743ed810501252fe600e84a30e021c1c3ee824297ef14bc23b4bf58fba207a5f9c38d17e300f408d4b098c822c225f7c49f08a12fb62ab854b103d2fae2f186ac97d3126c3804be78c9a2f963d9886c97c72084175881697c308c41b64bdf8cde12642e84bdd8fb61c025edcb7106e12f6624e85ce97af11ec3854bd585ae10d25e9c7b317a3101c4374bcf842e1c0a5e6c21706d92f2e3298bc49793101c2174bc78c9a2f162038870978701fc20b88b3129224025e0c2170de92efe35c8b8b890a1bba49bc53d171524b64a8892c916f24dc44cc07f113222da5dec873086a2eee3f9868897730f6c1da4bb78ae21a225dac3fd06d52ece23d864d0ba12ec6326847b0ba52ebe0ad83ca975b1e8c0364bab8f1e206a5d4c7cf10d92e9e32b8872974b1d9c4264ba38f4e20825c2c7a717092e863588828973f1ef45cec6b10ddd2e6e35886f297331ac43de86f0972f08e43814b958fa221ba5c9c49d0e012e461b9836a971f0bcc0494b8d8cae1a245c5c53f10d92e262ea85cc970f19a42e64b858f5201b25c1c49d0ba12e061e683c48def1f1c37b48c192a223025bfc1b308452df6438854910dd2dee03f8143115e2de64a988c296ef0ff45b94b758ef62cb25b9c65310e12dc61fe887096df1f0c4364b6d8afe20725b5c58f0b592da61ea884e96cf19cc281861696cb19344364b6384720db25b0c64f10e12d7e33a85d296bb19344384b5b8f6621ba5acc3cf07652d5e1cf836c96ab141430b4b538d721f1c3774b518f7a21ba5a7c8230b592d3630e884e9697120c3774b498d621b4a5a3c94f11b92d16170886e968716ec2a3886c9683209c2d64b3f891216ec2a486ee967b12743834b3b91622ce64a78910966f1ae44144b3588f61bba599c5910b5923a64a488e896630c8c1ed8342965f118c3694b2d8d621b42595c59110512c862ad8b2096530a743b24b278d661da43a64b2584661c743834b238ee22b8a590c2f701252c7e3598752963b149c30a4b1b851a0f1a58cc0ed01d62c5258bc0d3140d2c56112822715af2b5c0054b1382b6184a588c45d0d9d2c3e0738358961b08841ab4b0b9116002a576c00b04062bb2584c63f00d92c1e1f98ae8960b1d7c3b282cd0a4e01b2581c2f303e52c0602c81c91146254c4654aff915e2bf602c8afb911a228a57cc7b50de12bde44480cd15eb221c0054af38a0a1d8a578c0d515df002c576c059110e25444504aeb915a25444904ae98f3e1e740364ae7881a21ba572c77b15c70f944264ae18ab2172433c4adf893a172a56ec46314e92b6e2498ad989fe114256bc07f1116254c4574ad5915e01fa569c44d0eb92b461ce8134959f03fc2e74acd84721c1a565c38b1461) (q (ReplayFast.packedGroup 6 0x17a42f589e30b1e029404f89cf0b52114c23284df0b5603144f1848709121ac4373897b0142027c04a86530b7a1a1434380dd015206f40e1812d050227bc39a87bd073a2374378428189621ac44bd80950fda1cbc2ba89c31242248c4a88953110e22b4451800b00fe016410d81fb064a0a040f54d1b86460d0a68cc58f0ca616a42298cdf0b75345e3b3884a9a13085c3794ce786121fea66fc0a5013e11ec2428ce69757029405187d51755334e2c78c9c98771acc61d4cb9905a278a42dc85b13e6307e4158c1e990b0c2421a4c178d62335242dc85b183d217e35c87c71989216e4eb8c17138e1a3442d85d301ba217c624c32106f60d6242dc85b189227ba60bc9d710b627bc3468c170ba617346428857014a028c43088910faa2072642c47b10b632144f74c1793ae216c4f78c17189311ec6248c8593ce215c4178d09173a278a624c0a50146215c430881d0df2208260bc9d701fe0ec431d885b13de20cc34685cb0be2305c38b8cd30faa224260bc9d713ce321407f8833076218ec34685cb0be2216c4f78619182e3122642c85b13de215c6844c17814a027c4118cdf182e16a2624c9d71842279c378821701fe20cc1d8863b0d1a172c2f8885b13de0da442b8cb90e5e0eaa585c01b01823212461c9bf01fe271a42fcb0b138d216e42f89c70d1a216c2e980dd06f60c84585835890cf10341ac485b8762307c31d89df08f6219c23d8c1f10b6279a42fcc1f10be279c461847b10b5230e3468c1f0ba6037407f89bf076218ec4ef839101a604540e289ce90bf0ec460f863b13be230c3468c490bba03fc4e985d30ae211ec42f4ce388c612ea624c3b1118620cc60f863b0be226fc30c8391105e278c0698c0d0b62209c22983471892338a60fc619183d345600d84a3020e174a689c6b10ef6300a461c6191186307e60f89f69a231ecc3af4d0188c616c2461c68d076218ec4ef85cb08f6216c4f38867893a274c2b8885f897620bc23189e290b72e7c67e464781820f121d8c68d014a028402d805f0c32276c46186470c921ab443d885f10b627bc4e783b113ae219c437808500be1ef465d89e71a02141a687c6ef1a1b11ec2e54d0b84020d1a684c0a501461ecc3e3881d0f2227aa65cc0a50146020c0428cd31972208265dc7b31975341e09789be9a0b029405187670ee2206c3ea89ea9a0708cc3814cb587fa100465a43b18cba165c1d8486787fa219a680c4a30b95219e040805b0802272c1e2815f018217321d8c8670c0221c409c83fd076232d267fc48519e315c425d48c393b6016c02f861919e2230c4eb85d50c92274c2c88c9d19fb20bc4f14cfb880221ba67cc76919ed230e4ed865d118533de35986d086ab0d5437a4cf586b22c641ab48b1916201fa679c4850b7d230e4ed859712f6025430c85ff0c0221b443885bb0b7a0b8c2a3819b088602c403f88af12a6230c48b8c910b520594287814109de0ec43a3882899e3016c02f864699df1c944e14ced881a21c2675c76b109533a600d815b1909339e26e89d299cb03741ac4ce38402270a670c3db109d337e38b872313ce1ac44f14cdd8ef6212a66dc7e90eb93366050809f01fe0e8409a4cd18f6a1ae43774ca586420d0a450c4270d0d22261008b2c8d1b3294326805f00b61a344ef86470c0e33444f788890f22029405188a119af2f9440e4cd584021b4a450c8a10f22200c3ae48a197ca334a444c9eb0c3225ec04a886d10e21ecc17187cb0f8e279c343819100fe22b444488a119a61c3438b89e313a61acc6308463165e300c2d882b702d20162669c0a50146207c42d881a99a33294346805f00b6191c303864d192a27ac4308ccf97ca1d72666c7bd10d9332e3b386ce9677122c59d807e9993029404f849d0e36176c2714cc781a60d1a662c2210de1330e2b88684998320ac4f94cbf864220a265ec20106851a3634689ce99731e443f548678bfe20a443684e70e8e1ecc65c468d8d1a19a44ed85910d2232943268619014a028c30085ff10da21c409c84e70f660ff420089cb078a219c40e89ef19771edc65cc75d13d532de07f8134994b1a3402f805b0c9619a4324468d810a020433c868d194932d61e289ca9967163c6094cb18142027c1b98397195f04d44df4ca593ae3294656c6191822028404f812f018a3242655c1c50d0d32a61e6884e994f0c2412a4ca58c9a03744eb8ca38b1e16f2650c0e70b79327e18487f6993b118c2d44c9b8b1e16a264cc0a3013e0e7c6004c9793de32563db886c9927194c3424c918b1e16aa647c1bb0d11323602c84ed122a2282645c23f0e15322611f8706990f14243074c858a12185a641c40116c13206284861498ff1edc63ec65310d931ee1908c79880e0d5a63bc32906b131d62b887f498e715c43fd4c7188c21b3a637c64d0c1d31b607383ff06b131ae203843098d31bec1b84c67838a10042184c658c5a318e2c9859515dd3186359877308ca1b3a62fc24f023531763b8884c98b7101c1ac4c59865220a262bc7b30e013156190835a98a71acc628c7690d9d313e0df80cf022931361fe83709897254c4454c49814a027c38f849d09bd2c2e20389ce911b223422e8b0a95ff2bfc03f4c4781ce16fa622c2b5055e10da621c32106b131063a9874d0a2613b261fc7c717a130f60de8405086930e6067834496d7) (ReplayFast.packedGroup 6 0x25944c5497d92c2261a4bcc979130525ae4b6897e92b725dc4be495392e6254a4a8c96712a1253e4ae894e929325c44a4493f92de24fa49dc95f127524e64b18938926b25ac49a409392b6024a493c95b124d24164ac890480670084019402992aa00a24c9c0251ad1255e1728db28097008402540478042011a024c0210091010604b8040807f025c01f4043812e010a020c02b008100fe015803e808700ac021409392ae024a00bc0170125005600a80928027004c049401f9366007a4c7c99b003d262e4c9801e930f262c00f49839376007a4bfc9a3003d25f64db801e92a726bc00f4951932e007a4a7c983003d25264d5801e927f269c00f493b930e007a49cc98f003d24d64cf801e924f25fc00f490592fa007a044c089003d021e043801e807300e400f4037806e007a019c033003d00a6014801e8117022c00f4035806a007a02cc90500b1002e482800a91eb241447a48e1920a238203fc93500fd225649a8894923b24d448e48a79292229a44bc949112d224e4a488929237252448d46c3929e1b0a447c94f111d23de4a788f691ab253c46a48bd929e22f244fc94f113d245e4a9893e91fb254c49348e592a6245a471c95311c9234e4a988d291b3254447e48b992a2238a45ac95111b122ce4a888b88d8724e436148ab92761b0a03fc8b500fd229e459807e80b322ac02c48a5914a016244bc8a700b1002e44b800a912b225400548939126002a447c88f001536de3598b2a97f3005c5fc4b19805a2c6258ac02f162934ce01c8d329a2b005c68a4c4f8712313a6dac7b5177d1bde35c86f69adb0e8c6b64d31807234c26b0c3a31ac103c601680f0861f026c187430d81360c32188c09b0621071e04c81c6839702640e541c981320722185c09b061503d601680f481df00b407740f3805a03ca115c02f045508a60178228845b00bc116448b8062122a248c0310921123e018848e891b00c42464573813a15ca2bbc09d0aed15d604e85749ad30af46b44db3814636ca692c0a51a4933662ef8cd897571c345d54bfb804e2fea64cc71d19312fde0138bf6895f00e425744a78072129a255c039095512b601c84ac895300e42544475804e11d2025c0330095162605285888b1b02942c6458b814a162a06cc02301b10c6e051831a863f028c18f41d38142074a0ebc0a103ad011e0198046809300cc0244b2180722c82570c1b115c1041e01a8106821300d40844243806e090a085c035021511c6013847081b7008c06d431d81460c7210ac0250429075605081d4848f00dc1234245806e091223bc02708ed11ce013847288f3009c23c4213804a084a108c0250421083e012820e9ad7008c6b549458a4625121fcc02707f1221e35886bb0d7a002c102888712a223426d9c2bb063936c60e28389086136be0c4864b1b5b01ac1fd4dab894a1c2a6d4c55d0a9e207a6d3c8190aa220826d2c5030fbe1d726d1c379161d368624e85d509b5367e17883c29b3b104c4374d8b808a04da457c7590c29228e6c787cb00fe22bc4a988a31b161de43bb80589b3706b41e24d998f261e540364d97852a0f0a456c8ad00fd365616082a09b271acc3e94d91856e0d0a6c7c6311b1b0fb44274d8b909a212c1f683eb0c5e01626c4c2e305c20d5a6c3c4151b0b196443840cf819e0fb41a24d8382e20d12454c059126a22a26c0c65d0b2e16ea6bfc8230d9d35f63b5884c9af72064296881e9af312746164c4b9896002a57dc30b00b22bec4774909929e24226bbc2d505a60d5a6bac29b078535ce1e683c29ae31ef463e4d6f904e3282483c953120d35b639885e7108935ae05f817901b135a60f782129acf01140964d6583e20f0a6b1c47b0e01358602285e70269357e2a785ca9abb089435e86f09ab71cc42ed88449ab3193c6abc7c710d935562ba8aeb95d601fa6a9c64f10d9354614e83c29a9f09fc5934d4d82ee0f126a2cd450ddd352e3bd884c9a931e3c3c888309a8f14042284d45904616fa5d6c3cb078605ec58247ad8f4a2eb23d5c7ab00d61eb2486c9511219350e11c83689a830ca420683b49a7f2b9c4378d3d880228c220fc23f06e1107620f808d083934ee24285c09a7318c4427816b0d0d34de20a8d358cca21c2699c4a70a9a156c40d4d3188362c82322c6430c8a01b2697c61b0c9e32aa135c26d04d61392696c53b0b7534ae034806b07e934a62b887b50ed61fd2693ca5507aa29a2692c52d0b11348e3588c029a430ca41ff83569a3f118c5394b8f806e2e3a68ec591193934661918321145d34160d785d2985f1ac43598ab6915b25444564945889a1422488c9e7050227dc4f1885b0c32163c2d4846313a6212c3bd89ef0e2e3412445c95112890a064f18281183e0ec431d89df10b6163c2d980a5013e18642d4888b08a6118c2f589d309ba11ec617488b90b60ec42c7863b13be18642d4845308ca118c22e85ab0ca603144e9810d13ce25ec05280a1013e02542dd85bd0d0a1a1c23d80dd015214ec0c7816909be04b4246871f06e6243c48889c312a6253c451888b119a016400581c703fa0f8419283428503216c1d8858f0b66307c31d89df13c625ec04a86190d6234642f5810d050216a422e85ab0dde2cfc37985bf0b760b8458c80a90caa237603f80ef1166252445f428190b611ec1d88c1f0b6618ec30c89df1a32))) (q (q (ReplayFast.packedGroup 6 0x39bc5554ed195461f1c5524ea79922146c2d64e6f9442298c1e783871cea39ba455c5490b1e199441486b70d6a3a9a19fcaa70f6e2a92001c003067e22aa767c4011c013b367328c0d1d97164c2ca8c4a9d9322b456a88b1111e309c73284589d8f07c414f4e0b8822382a455ca2d11563b161c38a6e9d872dcc2c7865307fa0dac06e85bc915728b42f988ab1592397e5378def1cbd22ae4fa89b914de10044558c04867f0cfc0014ebf81aa033461388a515ea3aee44f821b0082094a700c3cf1b610cfe4158e011d7628ac6f8882f1d7e0cfc4384ec181fe2f6219fca23072227e43268653143a03fc2e985cd08f6177450d8463097619fc2d485b110460cfc5974ebf872227e41b983fd06d6037407f8a1d1d7b194c6514ebb9c0220ac75cc38f070e29b275bc47b17392f662ee8bd89d6b08fc2528e809d6722644588913117a03bc066848d1d63118c2d64eaf812e026c12b4ead88c616a44118b2e9d570b5c1708250915721c432b865910de3a140fb83231d5607f40fb8201064618a47328e5d11522b5441487cd0fa20b74455844107660d042d64eab9d3e3a9c2c985a91d5311044144ea79126223c46388b102860b741dd4ea58b5616c47298465184d3a8e43486131d430f3474d4e97915a2b546138e6508ca16c274ac8ad11622b546138e6508b23a7c4474e019d2e3a544e689911d320c8c10081631c013a7e2ca80cd0b5511662c984590b513a6e09c83b49d2b0f3c68d85f31d2e100443783cf1d36195c32c8323040220bc4d289e11d2938261ac8d891c1203c274dc32310e210442078401139a26447428e151bea3a7c74d81c69d3f232446588ad1cca3a7649b86849d37034c1a382011d3320bc5324e97864617cc4e08985143210041e7886f10e2196432b8e959d0a0d141da83b3019a2dea66cc9c7137e33644eb4e9388c61b5a748c7bd14cd3a3e5348c9514d53a3655887b7155d3a2e53487b714d53a263598a8a9d0f0a4c3af4e8586460f64741c0d506893a0600b8013006d2b861b88ae10e1539fe01e82549cfb1d3428987529cf72de44718289077202ac0a14e79807a130273bc77d0ade1fd2725c2010d6222243e88e4a9c3f1acc3e68e1e992f1e5c3d08c9713d539d61008d1a9ce7080436b4e71958e1ef455e4b7b85ba2dea736c5551289381635a84ee8007000c5558e05155228845498e6d1cdf20bc5504e1b8b2216a430085ff10e221b409e850f0a86386a736c38f0b2227744d08323040220a471883470d6a1adc06a80cd15ea309c6fec61f1bf939ae24e87171cd31f543804e058006381272ccaa30f7a2a9a2d2c4530b5914e628a868a800714e472c80030c9e1692733c82f15293996316862915f938c61c78e15864638c2001c539000616962d28a95123720bc54f45a5871e20cc19182011c2a058e1a3807790461694369400390e2100420784111c2e21b419185910c36395c0b188290bfe16a42d58687000601dc3a3850f01aa246a72cce59153e193c731c8711cc310045374e5f905a2ad272cce590c9e396a72ec1f703fa318a72dc82b153939664388401105629b272bc61b1cab16446064e538b26165457a4e518c5238e229cc323145a287c29c8e4f905e288a29cc64f0b2214e2726c59f111d392e3698ad50a3a2bf2724c8b1117a03d2723c78b00b2250a722c9e513522bfa721c03d038a0462720c0ff0b9938fe35f8e3d8b3a20a271dc21f04362b5a71cc56b0d0938de5158e27158938d6184842e9c6703fc1b54e3187ae38be0fe83429c5b095c12a81db045938ae18487f89c530bf457f4e2786120e1c2174e258ab6129a711c70f0e01388617f87f89c3f1b4456a877315f938762088e1b881e2bfa70cc0dd06d5385e04e80990d11276e4ed80170026005449a4e15933a276450f8a9d04020e3c7004e1388ce002c4854e11864620a26fbcdf70281383e22e848c9c1b1dd44c34e0b881e2372704c8bd1161381e4158a2c9c0b20ac5554e03838e225c467491b838e13bc48d88ce9c030c8c41483471a361ad435b80d5019a0f5c57a8c271bff18a46fec4650b5137ee6fc8a6c82c7164430d86850d0e24dc45388cf038e058c3004df9880221c26fbcb7915a914e64c289c110e21044207861b105216ac30085ff0d6a1adc34280ab0a722b5a6fac687171a18a457f4df387160e3c50c4df1871e0dec50a4def879e267a6f6cded152619745424ded8c9e194c5414deb86520d5a6f4c54f0ab2138a6f3c29d175937962b7856915fd378e51f8771147537860d6815e9bbf0e6401e82569bbb0bc417a81f29bb708f43854dd99b321d726ebc7170e01375601c80350b9d30d635c8c349ba7041c2e74dc59a7a37126e8c401081a28c269ec87119da34f26e7cced1b9b290464a8a3e9b971ed43a54dc9835a05726e3cc2f0ee21b3a6e2ca47178a28ba6e1c6b30d9d36ce6d98abf0ee22ac26e0ca53147a0ca420683b29b7f023433c4dbd8116021c33c4dbb900620243ae4db983620422025c09f009536ce3b5877b155d35a650280e7146d26ee081836a936f0aec3af49b380d205724d7c039006e1c2a4d5c75d132e1ec24c7c1ef131d269e1008b30934728ec1d08a08933f0c8c1c38cbc9337141422849978eba0b043b2498f857a083a4c5c32907fe0df4586498783fe2cb200fc975003d260e4b4898e92ff) (ReplayFast.packedGroup 6 0x94a7ecc09d01361fe27ebc40f1f753abe757820113c13f5631d86aa9fa7063c0e54fd188f615b47e7c45f09753f2e73788288d1b3f2c05080a50d1a1aba71bc0031d7238dc7e4cac714de10047e44e379d7238dc6fd8eb91eca37e44e689911c6221c443687c3105e299473a83d9115638727e6c6b310513f2e05080a50d593f1e018802d0b7d3a9e3db886e9c7f226c0204e0b8ae601644924af795ee309a455c4650efa39ca2dbceb90b6e38fc753864d064619f470a8e0b1f922df443789cd132229744ff87c51156297c2ec8e851eea06741ac8f7d9c8228c27bac8a715aa24cc333859115fa3d5622f861f0b5122ae4c889cd0646199432e8ad50b1e3a1457e845f105e16b453280cd1155382e32684011ba227fc7058a5f1e6b17647204ea79c7e3ae433e8e1518723a9c5be886f1f921f144e689911eaa2972753c401139a264452e803d1e6a3a9a71fceb906462b144d889ed14d610041e78e15180a0d141da83b316fa21bc0fb81990156059416e807f114e2b5462588eb118e0a2471f81428b6f19f41d68f651bf229b44b289cf139a26442db89ff10e233b44368dc507fa104420787b30f7a1f0c53388a7117e3dd423d8f0d14be176407f8371048217343388eb49eeb1c04417873a8b6f37e44e6899114ba21c4676886d0822103c3e18f25114e22fc46785b69ecb37e45354f5581a62fcc0c988a7119e072a79ac9370a8a12fa753c86b1c3a15b43fa851d1cf116de1c78323007a30e47ba81cb0ada04647b284bf1eaa16dc0fb882903ce094a71bcf351f8e3f2c3268e3710de1ecc3de8fc913fe299c52f85e3093a1c2c2e8821701fe3df271bcf351f8e3f2c437865d0cc6199479a8fc71f9612c43db87c51c6e3f244e689911d4d3f2e32684011ba229b44ff838f0bc638c47058e4114bd382e2008991139a382a7e4c3cf1c693f1e1c68323105e3e2c06983cf068e08045324fc59bde2a5279acac5071e29ac1e78e75105e2ac2753c8b1113e010456a88e316f238c41c783230b1e3a145bd882915fa3a9c1918341019a094c0a181e71e693d060698d0a9c1719f432e866306463a147a08e9f1c153f0e2ea8ade9c6f29b41e78e369f8318ac5b44fbf890a3ef637788230b753eee3e2886e9f7318bc3c0884a87bf18c41ef884e9f6f34e471c8c269f6b0f747d9c78310993ec615b884c9f5f1de44264fad81de16f21c9c393038a10d25e0c47b17813eae2ee8e409f531dfc3fb4fa783f23b627d2c6bd04361bc27d1c44d0a4611ca7d0c48509753e7e23e8f929f3b070c0b886869f3702a40784f9985aa0952782cf5d039107a60f48f049dff22a447583db06463bfa7cbc7810fe93e567c287009f170e346034eff96623bfc7c54f938b3216ea7c8c3050f061fda7c7c27f0f661f1414488eb11521d7c4f44f8d813a37927c5c3b903ee0a227c4c59710513e1e10b8b989f0b11ec7c1c58f0b753e0638d8b929eff3b2c487848a9efb37ac5184f7b888e12327bcce8516f53dde2ed8ade9eeb0e3461c8e1515f9389e20083cf1c4d3dce05583ba9ee3154c2844f619ec2183a7b7c62d01aa32427b6c56f0d093dae56086b315653da62b88cc302da1a227b3c56d0eda1fd27b2c03d17e6046406380f49ec7180428886049e971f2c7a54f61835a18527afc1c71ebb229c4674f5b8d12145c3434f5984821c2a7abc0dd022d3d560708c4b0b3220a422385ba9ea708ec1b44f518e022ab27a7c54709753d361108dea9e870c8c7a14f4b8402387a7a4c8710802298a7a3c71117253d1635b86b50a3e2bba5bdc323068a0ed41d980cd03322dea7a0cf251e82145c57e4e0b881e10342088f251c163b5c45888a715fa002459c89330cce163c2df88290b521af422f848c9e870f646c14f4190d63c943fa8f3f8a3e2bf279ecad511c60a2279dc4bf13a13ce61e783b49e6f10045364f3585120eea799c1f7068d30e619183d918713cc601f84be9e5f09fc3af4f2d813a02643454f2b871e3a12794c5cd01fe2842793c3dd109a0ab41d94e218f8a3882792c411081e2b52791c787130d219e19488669e4314842c44f1f876a17e44384f1d8c42338278dca0914762a1c53b8ec115593c6641689a4832b065405881429e2f066c0c881189e2b067c3288ad49dff065c77f4f1396f2050a788c01512753c3e00a895a9c7318bc71c4f0d8b8216ec05a80ee9e1702a42cd85bc9c072bf47018ad49e131f1c55d4f078aca1a22701c6571d3a24dc3178e030d113c163a282889e0707dc5774eff864638541a288970156231c0a14ef983221a1a001c0031df23b9477f4f01915a338431986351c2a309a77fc32307b621341d9886f0ece1d0c13f87b30ebe2a9277ec74905113bee2ef8e409df3000c2008ee514c53bde0778ef58cc616f2779c5e70e3621125a1c66316853bc62a385ba9ddf198c5d44eed905a2992775c82d14113ba61c7832307b633844268e311a363a141a2851f03ee03342d18c27114a223c41488c111721afc0a18ee785120ee2772c62b19c13a7632b8e9c9daf22b476b8ad49dc7034408d4ee1915a2b547328ecb0b5616a4232845d184e032c6254edf88c612f276ec71717253b6e3588b2e9db322b456a8e651db23b2c2d54ed981a2032476bcc2708b2312a76ac49d0e153b4e73788290da60cbc4464e6f8d6e1ad462540038006)) (q (ReplayFast.packedGroup 6 0x2132843c3ff12c5421610183e10685420e15b8afea103104c83fcd8910dd41f614d875ea0f741d44255079905241de36585aca0eb20a436385a8a0e715d40e0868a99ef080467b50718b0e1392837c49d12e141b610086d0a0d706dc0965069994625a2833c6131269419638087070fba090a831c6b50d6e2bd2830c0630042009413c827d05ce0c7282fc011001e003438a872d20bb252460b893aa0b70c2412850598f7a1fda82bc01f201e252282ac65d1789414e3c8875ca0a3403c00f504f85c62bfa826c6f301ca38ea825c77b003d412674f820303f6411e06a904588ca410e22e8aeea08318ac427503f8b1e328281ec0fb025940ee0d381d4a073080c67b50378f361e64036503584421aec1ad80eb111d40ce03480670f5d311e2428c46a0631cac272502f890e122456b4427884e0452816c0d30b5940ae2c384e2a053112c25750278b0e1aba812c3c5057e0f2a811c2d903c60a1a802c359200a10144565021909a212c1f483e70a2e382a80fc6d1203b20941a1501b834e074a4b5c9df002a004c4b550198c26185c0c4852500d92bb60fd8aeca02f0fac3c3884ca02b1adc1928828a01f1ac43de900f0ddd404e0189014a01f1ef44368545202600c4437900f033e1ac43bd8fd90fea22b444c892112261b3c2a2843b0a2a122c3298572a02b2bf480450138f7a1ac43bd87f509661b3a808c17305622bf2807c2df1731038e0718b14a01b0f6c1a2500b8352041a804c545200f067c56a500586b20b7c1ad50018b3211f42df4fff84720e7c13c4ff9818e0c9c1a24fdf8e5201142704af98d722be27c7c015002e00d27b2c65f17513ba62008a6d1eca100420784111e3a26444e68ee89ceb0e3c73a4f7d8faa1c0a7b2c401061e20ac5374edb84023b6a795c09d012e13044e84f018cbe21b274cc65d150d0c3e20085b714da0e3c200830f1cea3a64537430f88020c3c5374ed3889611c2187c7ed081a103c20083d7061e3a6273dcc0d14110c3e1c783230d8a08041a38fdb019a01dc769882911b623bc35b86b1061d352e2c88600861f08b418782508b6f000c2db80011452352c73d4eeb9c360eca73dc871130a27041ed832319c23ed4319863515fa0ed47eb8b7d03322b5270dc1dd05520a226a5c3db1c3628a44168d4b1445386e5148985138228ac70d8eeb1cf60e444fc85d91e0139ee4c289c107b60c8c73d83450cc6034c50e85d913f13bae326840d142a28a44c289c11dd60e444fc8e411e033ffc50e4eff891a16fa775c67d0c9a103450a8401082226144e08ce11f6a39ec31986350cc62bf450e88cb1c8217340e589f901ba3b9e06981149c3728a44c289c11ff1381e0f08204800316dc0018e071dce386c7b28eeb0bca175c19183db1e5600041c68981140640043328f8e80030c8c1ed8f2b00013bae775809d01363c047134eeb87b6352c77f838706ee3c641c6864d19c23ed4319863515fa3bac33286631fbd3bae7758f7d14bd3bfe4d38e270003338431a8fb50c6622a447583db109a1dac1918eff07663f5c0008288a007034c08b50018cc63e2c5014f659c360f6c426877b08023bb270dce1b13da3d941c38a6a9ecb0f6c670884d0c6618d470a88a912823d944d387889ecb0c8c7fd4f2b9f1626f2773c8711dce3d92780c77b0ff53b9e1ed884d0ef6389c78c8ff89c4f20b44f04e1b880229aa703c5b70006381c7958ee7136a27c47138e1b071a28442ec8a8f0cca198c7c74e1b9dce386c7804fff8cc639ea70dc9f1136a0f6c1918e7b0cc6386a713ce271e563b9c1bb8a43071a28443268e41151e199433189f1136a3e3e1ed8ce1109a3ed43c086351ffd389e7138f8e9fff2bf47ef4f8f9e563b9c780c9f1136a3bfe1ed8323076a3f5c5be81991e01389e7958ee71dfe0e345088ce11f6a103452189f1136a193471386631c822a3a77fcf2b1dce3bfa794c56d0fe93bfe70a840d148627c44da864d07b60c8c670884d1e861e0470e8663151e3e2c7944ee787b60c8c1c78ce1109a3ed41a18fd71e861d9c3c0876b03ee3b9c1d98f8f10dd3b9e7a1832307b621ac7ec8c271dfe22e42fc8ee69e570f6c1918ac5136227b41c78e751c6233844268f430a3e22a44a087891e563fee1d9874310dd3cae67083db109a147c1c78f430822103c70e865f1dd1386e7c58a8f0bb22842703c5b71c3621c4703838f136a27c47fc4e07881e1034208886d192a1ef47fd8f1d1c0d386e562887113da26c420784111c623cac77486211c353ff630c8ce09ff71f0c3de8e15081e10341ed8ce1109a3d0c3c087f1114a38745a3802b1c593eb62c780cd1f593fe643687c31cf733847da8e278c6a18cc70e4e07966207dc70a8e07045a236c19183db068a33847a18e7a9c0f025c04d82548b6f16dc7138e069fef0e246034e278b6e20ac5638e2714dd3fd601e8ede9fe7131c22584729fe318646484fef9f962b527f6c0d31d6122de45b86669cc720ac7314feb889e154c2534fe990461bba7f3c20119f13f964368c950f7a2ada727c82b158d16de2db8a2d138226145158a29143210044388fd710de2df43db8e4f1e7b0f3c1918c0507660ed40fd820303323cf27f1c0cd1cdd3f2649085729c6f19c43378e808b6f000c71b8eb90b6e3f227f0c6b3165d3f7e56a8f251f753f763b487f49fb700ac01789a50402) (ReplayFast.packedGroup 6 0x25a42c7896507ca449c37290c70e4624ec4b38485182616fc0ce80dd225a422c1b8836d07fa0eac21784312136043418182fd0ac6072425d88cb08be2bf2845c011001a003c4a48217048a0bd437982ed0d72422a896c011001e00344b2882f21fe25e27a2cf4522570044007800d105a256c1c5897e9e8b0044007800d1e8a25fa7c5c0d318b53d16008800d001e20bc4bc8961004e00941f291270dca431c391893b12ce2b8c605851f0c6a18ac310896d126a44a44a780d31f163fe41a588271e8a11542d6512981fe17645c35127801a003c008882f12f244963b38ae2a2470044007800d105e25e401380250e1a1b943b38ae312c944861798244a23f0714773511d864e20a288dc96122330da41b8911781fe0eaa88ac7bd0de9444e16f886ea21f0b7c887511183ca076c1a1510f85a610ba886c32d0b2a20a2885c45515dd2d3e2318b4f180544262428574984b06dc612510788ba16a2882c6190d493b7e310884e98b7164431085aa92c3259462d8edf12d225845e5896ca2070c24880c5710ff138be1f08e2ea1fb0f841a190fb855e10ba05dc0cd01753b7e4b28961080e316c4b685b31dbe0dd46c3886f16fa43f487d50ff8c56302a87ec96512c20dd41908d89080e316c4b68edf12b225547048ad5019a39941f08344a1f716cc190895912aa3a7c6c3886f16fa382287cc29b079543de46a820499cb15143774c5b98b619344b28bc512c1316e4b28961080e0c841ba8ce518b543ce176875e98b73b7c4ae800d0022003c62d89830bb21732875c1e721cf2d1c11550e385361d92843c2f7084535de30c86a898b70044007800d1dbe25746bb85e5210e25e476f895d12c2259420383e506ea008c0108c5b025e429e0db8430a13f19744385087905635da83fc3e5085d41c615083c89ebb0c841ba840501da0d627a2c95912aa3c0e0fe8f029d070f8c7414d779dbe25747a285e312ce163c4b0867d064225941ba895912aa101c1ac909b01da420c8388431085e07246bb8f5ca0e325842c7896506ea420c006800f0022101c84d832106b203b4838897901d625644aa83e120fe2b5457e845f0b5a0d04417896f1cde2cba841c663090216ea83fc96512c20dd4203832120fd41c64b28961080e0c841ba895912aa0f944378ae318160d0c5be8d890c66420a618c37507fe30c262dc961064225941ba80dd18b53d16008800f001a25842d98edf12ba0c844b2837500c6018401180211e8a25bc417897907f60f94838812f01ba042c0d48359035e0f14843507192ca25841ba81b718d53d1676f895d0b66429c1d38011001e00344ad8961064225941ba895912aa438c1a18347180a0f841f180cd1e8a119422e88a9114a23ac44786b70da241c42318966a0e31adc4b0832112ca0dd403180210022003c006802520e2007c3b490e70ac2427c14581eb042e08944b8871f0e0609dc175831ca1cf009c0108011001e003426e84e508f61c7c4a4822517353d164ac895519361b5c7a286d2a1c72584190858f21c620a2838c02700421cbc83850e383f6080c4b2896106ea09242c78edf064225644aa802700420044007800d0d961ac435a86c90b5a25c406a80cd18962bd444e8c27007e427426089510e3e1394270858708f6007c2df85bb211e1fd40ce854915a9429e0118021001a04cc09b81a302153b7e4b0832112ca0dd4008800f001a3b7c8735043a002312a76fc96512c2101c417896f12c20c84069896506ea0044007800d21c643ac4b690a7068e08044af81fb21e60f8c1f0810d075225644aa8021004a0d641ab80dd01ce037c10b898304e60bec21a81111dbe24d42c8861f208616b276fc669170e174c2ea847b1dbe259a87ac87116fa22da879c321180d43066259008a14f0044007800d01a6429c875896d001a003c008896512c20dd419090e512f218ec069810d0b56163c4c186690c26402c86089510baa2e1a878c40716a1430668090c0a1df0fec1e250eb8022003c00690e312c204341d4832112ca0dd40108025038a43ac1ab8435042e0bec139893b049a43b6069811aa1d725942038960a1d3186460550e792f243961f28c06a1c72594006800f002220ac4bc83e512c20c841ba8c06a0af0044007800d0e561c6c82b50e18bae173286fcecb15a94376121870aa1b7186442750d98f9622b286bc89b01a6010286ac41506b2067443850d38a36212a868c0ab0281433e0ac8612a19b0f0c17682a0a1970fac7d9446188c2145c25d50c9804e00842c385d509c9431e01380250e4a1b9225cc11b097215d2862c64f10e218041fe8139078923e61f7889711f1430e2c89078a18320bc4b750bf8a3e1b5a85ec82b12f142ee008800f001a175c2f285e112d2253c4b390b988c62daa85bc633109542d67a18b7aa16710f427646558caa3be2858c1590c2e1d6c1e550af8086045a856c0d3201941a606e80ff20d136162088d84a1570e4460350a98cba328a853c935214b16442d54ba78f862e9a851c7c30cc621ca850c43502d610ba84fc3011b121fe284ec5150a2e326a2b1c95d12da25644aa8023004206dc0e4812f1192232c2f188ad15fa158c4b3509ba13210c40b68169192142660b9816f1921425e3fc842b0d1542563e190938cae21b2848c1fb1d95423e1808d890fed42363318b6ea1171d7c4a9508987b6)))) (q (q (ReplayFast.packedGroup 6 0x3449d820112ca1ac44bb906d1692417c89e851d08ba3afc0319066a27b072c4b7820111122d241a5834705720f8c879513387d2189c42750f3839625bc4ac851d219311740318c26a0df04141b8506b81a60d2a82bd057048941860698d00a0af0bd48794d0b8402342c4128b2e92cf1f1c437496385f6206a22cc4570d6a1b4a031c955064e00961928af48047008c835896680472594008800f001a018c011801f20c224ec0e5896f08b211ec0128b9f20de260a22cc0270042137c2b08e2b0f661ef43808970804b163c008800f001a008c00f81cb12de258423d8b9f0b7e25c406e849b06d644c401240238046258c4b2800f001a00441e78323039625bc4bb896120d62544864802506d60da46f7834512be034c11a845912b900964b18965001e003400883cf00c6415c4ad81cb12de25dc010802507fa39d44af827d223f0bec21750c980c60044007800d004e00842be84df08f6126424d89691292163c89e402380c6009c0108011001e0034011898320d62544864896d223e44c42be849909bd447e4b2897712c2447c1b5513192c2106c20c8092a0d7018c008800f001a25944bb81cb12de2584010802508c6417c4af8279047209f44a482fb0d62300c59781fb0406435c069834112ba41ac8984023801e0034008802500c625944bb89610042163c011896720be257c13c82391292121489e4023a0ae163c0318961004611ec2df913d01ba25c41b5836d0482126c20d8092804716cc01380230042137c27085870bd644cc4b6812d01ba3af289ec1cb12de25842df8b9b179b03745e6511f92c20044007800d01ba03fc88f894ea247071408a50bb926e15da22cc0fb0125018e4bb8011001e00340e5896f12ca255403189752176257c397871912ce252423186b10d9e2cbc15b81fb21ae033406980d52246146428f845909822bd489dc89b007d448e4ac895515fa309c44e8af5007e11fc25e50d792b225542d685b1104e394c28f8e83184d42ee0e5896f12b22554008800f001a080482f89510e2e25244448b4908ca11748338327064a2bd44478ebf06960f841f188a49d7f072c4b7845d08ca08044ac895501a6435c75f82b304ad419e0e5896f040225644aa83471c5e034c75f505f839625bc100895912aa118c5978ead1ce6208c41286b70d6a147c2d68e831c5e2bda031c9770022003c0069057039625bc4b289610fda018c49d873504020c247f38def04a2254c49c821706d2106c20c80930fbe448a031c7ed0022003c006896120be2524031836903963e1c4b740638022003400787ed20be25240e5896f00c6008401290c71f0e09ca82fc96100c600840129066a0af0044007800d217a44ec4b6800f001a00444b2905710fa44f400f5057a27625b40e5896f0022003c006905f12a2178482b8844a0bf259489d896d039625bc85d81cb12de118c422913d20be25d289ec1cb15ca25ba89cc62b227144ee007800d002242f487f8964a273439489bc82718192ed606e8bb4a26b102c57f513392c2018408f81d5034a0daa898c96106d6037407f89691e8b163c6794d138c56326a4bbc3731e8a25dc4b0806100460084012913112ca0e1c1c4895f12ba344c13c8367025a04cc0d285e503a944c6007800d002244c449d838712fd44c64b08f4512ee0dcc1b4836b039625bc008800f001a350c11a89492262007c80790bca263003c0068011039625bc4b089650712257441580fb12f2024c5718c0b0ece1dc43108953126a44be28187d70eb9344e0e5896f00220034007912f12921cb4398801f12ce344c85e512f92c200840128fff8e3a3ffa896c58f105144ae07f85d90b9d41ae4b0802300420ff41b3906b0865448e4b0836d0e16037423d84a512d2422e2c785bea0cf08e46a190c704e53d161c589649aef183c2b1c55d0eb9072e008800f001a25fc0318061105e0fec0e5908b0022003c00689790ac6007c4ac8955004e00945718c0b21961d9c3c086350c421b9461389351e8a102c2008409127222b41e283c30a6e056417680928397422c008800f001a20b441789790ac625841b8836901ba072c4b48ca30c9a194c833896d0212048c08e896510fe35dc60541cb801a003c008882f12f2422c4b0836906e60dc406e882d0ac6007c362895901fe253c06990cb022a448c31a862b0c66229457e88d51196449c0e583e521ca446c1a5832504920812893c191032621c2891c011001e003441789792217302c4bf50678022003c006882f12f2258407d81a9129e034c6078c5b0c32419a845c3fd0022003c006882d12b620bc4bc8563003e422c4b2838b07ca442c71a893aa217018c863896100420094830836104ed431e174831ca1170ff4008800f001a25fc7a2c011001e0034416895b105e25e42b1801f07160f94217843106120c1c0db895f0e261ca44a489672116260c863894f21ca3fe40df8325104e003c006801101a620bc4bc895912aa30347a285aca18f2584011802101fe431a845c011001e0034416895b0ac6007c417897907ca0e2c217830912be10c40db830712c2008c010858f213612142df80dd21162574863c39d0259422e2c78011001e0034416895b071620bc4bc895912aa034c8728c0f01c216b41928f458c66442a2b1c011001e0034416882f12f225844ac8027004a448c4a4912b1e8a) (q (ReplayFast.packedGroup 6 0x1cd432687bd17322e7c124887312c21224204915f80fe237c114446d8f3211b48aec75d0ab6114283ec71320f9456e3b4874aa2b328bc42f8a54a2430db4890836aa2ab0a743b14b038eaa0b2c5818b08a2a70b547dd504d9f7a16ec2e087cf104616642cd904ca2a30adc19d8059184e20a44a186c903c21e2435f8af495df11542d3834b068a0adc0ef832715dd3936299818900d936862ce8e4c8e13161c38b89c7093a17546d0915322aa454423b83f90a621c248ab91310ce21a9c0d185d0a2af1f6c337855e8e131f7438482e7103545568a989c70e2e12742ea85871b4245445fb5153938e1c5c24e85d50b0e45442718f4717ba1c1c3ee91310ce2174407e8101008e08cc0195151803a1c042e587070fba38da8a7c32f105135563278d530b5211942318d4b10e23a74342819705c635526fbc6050bfe065c0b38df6a29b1c648a5c2370e0531c63c28c7091b30f6c1f5841711b2309a8a4ce390d0a1a1c2b2816b15fd44c64e380150026005c4be511b909e1a0421850f390de2df489382d715a941f638c87b0a0bf1c0c82f8700a0d3125c01c505f892e08fc01c5049a21a0cac447503780b2250c3c450198d9240724a7c9bf002a005c009894ea00f0c845d04f9386420dd41ab4f8f8ade18a46494ecd838618b43434eb5860e2bfa752c43b1f253a061e68436801b003480c4e37801a38da6f3c00d1f1d378600690369bb3003475a4dd5801a3a026dec00d1bcd022600680889b3300346de4bad801a3762043c00d010d00d60068034811700340454037801a00da5c2c00d1ba900e60068038935f00344d747ad801a1eb2322c00d0c892c260068bac960f00346cc4b05801a2e1257bc00d161101b6006806c95db00345824ae9801a2ba2570c00d160d25de06981c50042451c08d8ecd113a010a4bac18902fa0f1a4b9d049192125c60bd815c92cb00344b2496f8cba21b24b6c37b194925a629e900692cb1ecc3de89af12912586332840b10e5072e232845d15d90196278844880c31ac403280610126072a4aec5870e2e137a030cb2d130e01824aac0e50cca16f20e5ce3b15aa09441598afc8127087c75586f080ef1f44378406583fe01860fc8aee804f163c2d68201004211741a3834b104a0c9c84c86d1111e0ae44524023a28e309a010c1fb064a0d1a008c0d31a15003e082836a801b072c4b789610022003c0068977004600844ae839d12762594100806112e61acc8368775039625bc369802700ee0354879882880c30034008800f039625bc4b08023004225741ce893b040225941d0895b180a24e4752897100c20d8489887df0e161c0c24d855320d21cea030c00d0022003c0e5896f12c2008c010895d073a24ec10089650742256c4bb8c0512723a944b88ae100c201943b38da512b2255404949598fc241f24aacea512e22584010895d002200340078977004625941d0895b039625bc1ce893b20be254476089690402301449c895912aa063407d815906e20f140da8217079a06dc0e7913d04a20d2c4b682fd01aa194c6fa4065839625bc100895912aa1b4436b88250d6e1ad47178343068e0f8c2328af680c30034008800f039625bc4b08023004225741ce893b040225941d0895b12ee301449c8ea512e201840328de1078a057c04780fb0a0e0dc410b8251061225d43ea90698eba1d9c3c88ae312f137860068011001e24d44b08023004225741d08977039625bc1ce893b040225941e6834b0686209483686d31bc219744c1911b01aa45248794de1839625bc008800f001a2584011802112ba0e844ad839d127625dc1008343104a41b43b38827069602b449a8965180a25644aa806510e221b420584090f661d7427385070bfe181429b81711bed2b860068011001e072c4b78961004600844ae839d127608044b283a112b625dc602893900c201943268ae11bc20f1443683cd0f660d0c412906d0ece1d742aa850695c31934008800f001a2584011802112ba0e844ad81cb12de0e7449d820112ca25dc60289391d4a25c457083cd06960d0c412906d0da641a406a90f306e2452610b913c95c3072c4b7820112c20044007800d07860f1414d81ad0c1a024c3ef866b15c21d7410b876704a22b8c18489790f2225d286bc62b0d1543263c383e71099430e3ea875c9d7f06a4084495f8cba32523ffc7ff0d55018e38c8b9680430044007800d12fe034c0e5896f12ee451c06981cb12de25dc0108201004f072c4b78959068e0d2c41383e30b5a119486440219d4a25c44bb895f01a6072c4b78959004e0084008800f001a018c1a38e8303f63afc232846308ba2bf44a89149113a1c7c4c18043093a046c27081c50baa25b275fc1cb12de16b486b8d7e9d4b008c4bb81cb12de2584008800f001a259475f8249073a253c069914700c60d1c0068011001e25840118ebf12ca0e744a781cb12de25dc12480d3228e018c74190e50d6225644aa81fb1d4a430c86b86cea187072c4b7895908ca118c57e8897113a24a4021811b038a430c31b406381a6072c4b78959104e16b4232846308ba018c44d8c27008606fc08d514992b225546138afd15ea227407090aea28f0f84101834aa28b19d42e651438952174a8a0c5970cba304a89fc0dd06e144f618181ff04a1419e08c824d08693fd62428ff49d7f072c4b78011001e) (ReplayFast.packedGroup 6 0x163c2dd847b12f6027c04a89ef22e2114c231846513a6178c26f89bf0722034c01389c310da1c7c3de89e6a2e3163c2dd847b1946037441980a1013e16b45a080c5137e04b42f189d31826279c5f28f3d8e161c04131873a99771a341d88869079a029405086ab0102021433d85d90baa26fc4e98463168130661d889e3010602040428c1913b632ec326886910f62dba65dc3b1014a028435386ab10f62dbc32e89d70bb217544df89d30b223fb260cc3b11c4221a434a887b16de22444f789cf1976184c307850519f6272c0ad8927053a306265dc0a10762029432686a713c6224439e89cf12f602543d9854910d61f1465d875f0a0a184c79e89cb02b645c28bbcbd1138d45d6273860ea2e725ec04a842f0862426c1808f04a2df23240e44b6f96de33f2710c0a50142388435343b18c760ec2710c6691c412dbe4e78b6f19632f144e34b6f93de32c44e7897b012a0d348b789d710e210242059173021a178c4e98b6f0b1e328c23188b10b5a22f478580eea2e7275c1fe88330b1e328c2dd80dd08f621b43d987bd13ce1c2c11c83ab06d545be6588695139e17642ea89bf13a621c464a89eb0d8a0a040418081010a0ff420484010816272c8b789db0c1e184c42c850502b60f0c8b8c29d124d45be231897b012a164443685ad0b521f0c06880c90c3e2b547378afd0efe300a658c9cf0d8a0a0405280a10d4e0bfc4eb866911862f14438886d138e0ff43de89e719620dc410b8239138645b6184820104a132c6040805b0206057c42c8cb491870e04658839711852d061c88c0701a62d028b0c65911613fc6159842e9f9705cc1a24e2185fe275a683c37104c60daa677c15b0791337e3b886d08c4b18944254caf8c42212a656c879201e27da5edc15b0c291b0e2eb868c8967028c04f8239073a09ea17fcbdb13a60bfc7cf91610d863fc217fc4b301ba028404f8d0705fd1b0e25980dd013e0284062812f137e458430c8c0e85ff45b465684b301ba337c4f38e210e26270c657870d13de1b144bd8c9505fe3ccc44786c30b3602cc41442ff99be279c6568e210e1a27bc5b784b301ba1c4c4e18caf19de0bfc799c3251e6533be4bd809501d222c43e28cef10e50bfe25980dd19be279c6568e210e26270c657897b189622ec17f4caf8142027c65742ff97b6274c66f89e7195a388438689ef16de3f2c38989c3096625ec04a916f01ca00f445887c505fe21cc16f8254a2df03bc0cd818f190a273a7e5ccdf13ce32b4710870d13de1c4c4e184b301ba2f6c4e9897b0142027c04a80e701da03ac4df812f018a3f2c8b78f9f16de45a456b516f8966037404f80a101ce26fc09780c522db3fc48b04fcb87063f2a8b4c4130f8a21ca7e5c32b1e653e564bd80eb06a23f2a710c9e317b6274c25980dd08c63882656ccdf13ce32b48b0886d0f6645847ca4cad896603746564e218142027c2c785ad1a0f03140698d06896712cc2c78bdb13a602540418081010a21b432e865322c216fc4ed89df0c3218ec2d489f708be212c427886f057242648098cef8812273a259c4b319be33ba6b1c137026a02f40854cef8f66163c4f38d630b7d244662b886c8967337c4f389110e1a27bc38989c317b6274c4bd809501060204042858f0b7a42a42df8ef51d7a19948b089db13be186431d85a913ee117c259884f10960ae484c8afd1c422b52488ccdf122245846514bdb99be279c4bd80a5013e12c467789e3122245848b4871f0e2e270c4f78bdb0b8216f4436847b1046166c2cc87c309ba1234229890f0da607e46254bdb99be279c67791690e3e270c050809f01ba2f6c657c373073232ba5edc0dd13ce1c5c4f7871f138624448b089e3014a028404f916f137e04bc5ed89c701da03ac8b684531f0a13728b6c0c522da16b25edc09f014204bc062871f138602945ed84dd08a608048b2516f81ba279c488916113c6029404f80e701ca03844e38bdb22de13725edc6fd17b545be38b89ef0e3e270c229886d12f602543e287c315aa39bc66a516d92f60254411859910da1b4c3e287c303f22b5a8b4ccef014a027c02f84e309ca459e2258476a2c30294050864d0ca61a9c4ef4cef99be279c052809f0e22138c272847b08a6163c05280a10b76193432989df0d4e18642d44cdf814a027c66f916119de274c2c785bb08f6138c3918ccd13dd33be4bd80a5014602542428c130b823ef4411859b0b321ecc3de87c70f9e21c437989ef13d6066c3c78e3b19de206a8b0c9e322d2458430c828113be459c4fb4cdf8ca6277c0408083010a19744ed80a10c9a0294353858f0c7627dc30c86630cca25ec04a85a908a6337c2d5884b109e05bc28e82b915fa2b548b5c7d122261bd28b4c9e322c2277c32989e322c2277c2d98085010245a28b0d1610d1945a633c8083010202142c785bb19be114c1fc85a90c36183c4ed51678ca625ec04a8d39109631f47778b730f0e1e143e8865515fd45963698825068d45864199160a2c7138c81484e4a2c3273c35885b30d8a0294050809f22c627dc140887b0d4e27bc32687bd173e21cc23d848519be101c4e9845309c61b4c0fd9160a2c7273c05280a10102017402d8085108e0f945718c0b18ba0fec3b3861913d61a9c326867b10da21c43d98cb50c1a1d728b0c6e70d8a25ec05280a1012a0a0443d86a713de))) (q (q (ReplayFast.packedGroup 6 0x28c38c881f103621544404bbd8492271c20383b113be25ec04a8cb513e60e045d38c2d038a2ef421a830111622b545a391770f7a1fc4190835918f2037c1158e6f1973076c3684c2d880e27cc1d889df1972275c329858f05fe16ec43985e908f61ecc3de8c2d13cd32e612485b31972274c43787b30f7a35e44f34bbd880e19640de8bbc99730ec44ef8ba70ae2118c26084bb007e226c44e890d19722d442484cb988c60ec44ef80950d6a111422c8c030b520adc7324cb5996a37944df83a30bbe32e26f2c9c7080e0ec44ef897b012a07141bf8bc50cae1964218843505620c0456a8e650d160f8c6f24cb5938e0ec44ef8bcb13ad32c63e287f8994f05b42184c1187ca0c841a24bab890a3512346c2170472270c01e8ca6886721c40cd85bc8763273c1d889f70d1a32d42ec85e313ae274c2c78aef1d6a10ca577c3e9096718d442744338d1a32d42ec89d70b1e0ec44fb8cb113e62d0c608810d0cfa25ec04a843315de225c57e88ad119e41dc82781c910de279c3e282d713de10d41ca83811386271c38c84b295df0f9c4bd80951686213445687870ef21e0c20489e313d627bc4378bab0fa2279a219caef0d1a32d42f189d30bb2275c65889f318220ec44fb810d0cfa025444d88c91242309c0e483e71c420e541c089c3007e271c77a89e71a8612cc1fe871913de0c1c2194ef5890a213425f8783217538861f3884d056610da577c68d196a17644eb858f18220ec44fb837316862bbc203886f2136388275ac63308be16a2710c97b012a302c19086331b1243f457f4aef876227dc3468c11196232d42ec89d70bc6274c710864d0b1e0dcc5a1810d0cfa25ec05280a1012a271c1ce89c307ca302c57186190c6a18cc57786ab0b5a21fc06687ed22a20d0c1928eb510de10c47558f049d6b25ec04a840920ee22c462588bd01de4002710c58f06e62d0c086897b012a2f144388409116222f41f28c0b15c63eb431a863315de16b265accb113e60ec434680a50142027c02e805b05fe275c42d86a70c9a2f1443889c701fe04bc1fd8d6b196930462058cb113e630444384cb181421a342f28c1f014a1a9c3268cb9074232c265cc0a1013e016c09b8135017a0362608c68d0106020404286650cc2275c42d89db0bb238825a2c38106b910ce1d889f70cfa02544648c2703920f9c21946c386023ad2346cb450d1a1b0c2d980a50146028465c89ef18221aac326886d0f66207440f87671dea17b438b872f0e46279c4e1888913c53bd636189bf0bc21c84396871513a6278c4e18ff513cd30463618619182132ee1fe8b5a997326fc361858f076227dc4aa8b43168a25ec05280a1012a303c86586190c6a18cc57e86ab15aa19343e2886c99430dfc1908cd6968b2d144f989cf076227dc57183b113ee21f44f7877b19712d164df8b45072e273a5a2c3b113ee32ec31986350d86163c4df897b012a417c4e380e7194216fc77a9179139e0f9c61388a5200a2094824848720ce100c5a2835ca0cf02544bd8c27200a0cac45488df15fa404c56a835d0372419c1154d9d8f8a36728bcc3b113ee21344e7809517920acc57e897b012a101c8b9d0f30861417e361858f1686417a7d9c3e71f65417e36183b113ee26fc4e788330102020c0428cbb0c42276c30c858f0b6625ec04a887f05fe255434a85ed22e641dc8278ad510de279c16b87b30e2e10bc82f83d51626272a8b9c9bf076227dc4e78cbb0c6618d404a8afd07ce21348b8c2b720d53bc62a48ef0a0ef25ec04a840908162b52827c97b012a3bbc56a8cc988122e5265dcc110d870ec44fb80a50142020c040808513ae216c65d89f30bae1a9c33489db0c4216443618cb8995b188460546c38d8621f44f78cad13ce332464e89d2a0872f9c40e4f958ef632ba65dc9bf10b6275c1d889f712f602940508095010602040428cbb0baa1a9c326866913b618842c885ab01a216a476f884b1a9617fc43688710a1e3e5265dc9d3137e32ec1d889f7139e25ec04a83e51682302c571845f0c6a2bba7cac2b9032e150c8274cfd87aa213265dc391137d30661f3842e96df14f42a487f487630ec467e44478f6e33ea1d8c44710f621e44f980a1076202945b7864d0d4e32ec4eb85d9137e17544e986c508c6215460c83cd168132ee22380a10762029443c89f310f62dbc32686a7105e278c4f786630cca273c33e897b012a163c7ca8c19079a0e2c65d810d0bc645cc4e98409080e118c80a8ad5116216b445e80cd01de410a65dc447139e21e44f9887b16de20bc7ca8c1901420ec4052864d0d4e278c1c583cd0b6625ec04a89bf0bda3fe40698b41096232ec1a54f9590aa111a65dccbb03953ace83b8cc699af101c5874cbb99ae313a64bc5050c1d111e65d87670d1a325c4f1844713ae17642ea89bf13a6034c5a74c979976029405083b10d56193464b4cd78b1e25ec04a89d30bc626fc07080d3181e16b41a5802108ba072c1008c4b02da2274021811a888f20ac4f98cbb0ece029405083b10d561934346882f1122278c3c889ef22e2111c36883372259111e2c785bb0b7a25ec04a86b1088e21b443887c50f86066c56a8e6f1f2a03847594acd8e262b32660c309086d32ee660882f076221a41e680a501421aac32680a313c632ec33489d719ae45c634680a501420ec4355864d13c6) (ReplayFast.packedGroup 6 0x4482042c85501021ecc1d889df010a279c2c780a113ee18ac6198c9d08f6274c38d8700814320ac040408581020ec44ef86530b662154052809f010a1b9c3de89ef1966274c2f3872b012b40c481484e281030ec44ef89f30102279c42a87b30f8e27ac3de89ef185a1f443e7805b069a25ec04a80a113ae194c17f84b90a721a24346810d0bde12c42ba892110b622b2346c3b113be02844eb865313e602044f3805b069a21543e787d10f7a27bc3d987c713d630b425c85390d121a3442dc40b16e51a364bd80951162226445e892522123c3229cc3b113be25ec04a81c3038a06f445888ad117a309c78686ed090a274c39789c3072a44f225cc3b113be163c6ff40a18762277c04089e70d6202844df81c510b61b3c25c851b0a7112e61d889df13e602044f380a1137e0e5c0e2885b165a311442a87d10f9e1ef44bd809509721964435807f115a10d421888f3184e0c340b78c5e89730ec44ef89f30102279c05089bf072e071442d8b2d188a21543e887cf12f6025425c868d184d12e604089e70d620ec44ef89f310b61b3c05089bf072e21543e887cf0f7a25ec04a8e2915d607143448f9d0971216e1d889df13e602044f380a1137e07141cb88550f7a27bc3e887cf0f8e1ecc4bd80a5014602543b38461103a220442385eb0f1624f4346ce29115917ae15982b9086d118628f85190d15028642a808113ce1f1c3de89f300b603fc23088c30141118602d80ff0762277c04089e710aa1f443e786b1012a17744e98b2f1806392415b886b20ee3b347288afc81431ac4050809f012a04bc09a80c5073a451c4e1820120da2d241a5851d07c60f94723408193e621543d985eb13ae1a3446180810f8a1f344f789eb185a1c645ea89c2810317ac4eb89f30d1a230c1d889df00b625ec04a808110e22df4326865900fe23cc72085cd0b9626fc06e849d038a04644e98435086200f4230808385620c32040c5eb13ae27cc34688c30802272c205885510d60ec44ef805b0f661b9c4bd80951d9a020404189d308c6394442d8899115a253461382b7055e300c6398d9290b715947a740838762277c42a87b312f6025424e8b931dba1c2c38f89ef042e270c3e1913d03f23b82040c08113a612745c98edd0e161c7c4f7821720b6270a040c3b113be020c040808508c62cbc7498823104a1acc3b390750b5a27ac30d80c513b61d7c3ae829d0a0a249c6f2810301851a362f589d70762277c4f9805b10aa25ec04a889113a61a344df80ff10b639241fe886b08163b341b5837106e60e7410b89c3227a08046fa842b04a1392623183b113be25ec04a8e49169e16c42d6862d104621c45be8b2f0cb20adc74b4e4988c60ec44ef805b12f6028404f8095018a04b41ce89c30402033436984590d6e21c45be888f22c1216e4f988550f661f144f7885b0e32270c1ca8bd584023aaa346c9f30bd6275c44889d30762277c02d88550f660d340e2839708c227bc42d8719138600f408d8119015238a4724868d08122f52724c6571e0d38a61d889df18e31964611c40b10e11a364bd80951c9111861d889df038a016c42a87b312f602543e187c50ae21a34344868b0e161964435847b15aa10d42188461202122461d889df10aa1ecc4bd8095093a2e4c76e85dd0e161c7c4f789bf042e270c3e187c5072e0c241c9913d04a2102c7d345eb8762277c4f9805b10aa1ecc36285b30ca60bfc44889ef0f861f146118c71021a17aa638c9d30762277c32988550f6602542c78ecd1f1e16ec23d87010e161c7c10b89c3072a0c2489e825515fa22740204c2393de0ec44ef85b3069a25ec04a84b10ae217bc344810d037a22c445e8f0d08f61c0438582390e7522464f982ff076216cc42a87b310b61c5c2f4485b985a224242ac3b113be31f443683b113be016c4378401139621544f983fd13ae216c0418081010a193432789db0c26183c0ad8c2301ba03fc4df81c5072e3b9a61bc6b10de1308e2e9837108f6113c10b86f5124e107c4f34c1f871244e24e3c3a1021121561d889df1056210687f89f680b7016c8bb42818efe309a02dc7b30d8a21041408855138e020c04084230762277c0428d7913b6307c3598bc513d6193430786130a0a016c3af8863000630da60fcc1f13ce21043d9882b138e0ec442086c5050221544e1837d080e308c4f78885061210bc1e688690ece41b2611c85513860294051906d0ece308c40d4c1f938e21544e18bbd880e21de1108f929083271c20383b113be02940518083010202144fb887718e21dec4f78b5b103620744408841183e1c543958d7917962f144ed89d70c9a183c65a85ca90ef27dc4e3885513860df420383b113be25ec04a8767109621346c38bc516fa05cc317868107ce38a421a4855814a028c5de89ef22ee1ecc42a89f30e5a207c40d88770ece31c657189f680bb028c04f805d107209f413d81ed042521564e383b113be2f2c1d889df138e2ef44f791770f660e04419840712f6025442d885513ce1ac43e787d10f8e27ac616872f13a63bd44fb8c711b0e2f14456911b07ce0fa46134ef58102020c04283b113be271c6bc89db0f221d743af850500b62f1c309405b8102016c6f28019053a05726f2c08300ba249c0ad829e9af3193c5e24cb5889e12a2616c3b1014a028c40f881b0f22220242ac3b1014a)) (q (ReplayFast.packedGroup 6 0x1f3486c4fcfa13a3f3a450c6530c56213c4508b72a4131884301481390262024167519b8c26183c0a984fd00d9092e1f2910f085e0d0c87e824b0456466c102507f880e1bac4374f3f87ca41fc2188ae318160acc879816d1e7d481e1d0839f008d48161f88d96a40728341cb8a68a0371abc80d86a4a4032a343de8a889c4b1c0c71287069e3f0f6c1918f1f19c147fe3e18f00a3fb0a6400a51fb8e161c0c38884a6a3f310041d951f7847e08c439c481190221aa28fac71117d147ce1f983f100d947c6242865d14e5252e4378b7d12953fc615c8ff0a1f70ad487d51ef86fa0cac10c8c7896071f5c3ec801280b7016c5814e4d80b63932006c05b001938de02d8e369bcf016c6f34de180b637826ecc05b1bb136f602d8dbc975b016c5d6401580b60052009c05b0025005e02d80168f5b016c3d64d3180b634c2322c05b0c892c2602d8b08960f016c5834bf980b62fe2582c05b16092bde02d8af6808f016c023404980b60122590c05b164101b602d806c95db016c5764ae980b62ba2570c05b15c147b68f58ab510562aca8f5c82f105a2b228f4c5930b2a2c528f3c05b07860f1414a815300d947961a183470da605bc28e88a4a3c7080c59682b90685478638b87db09361c128efc05b1082004c00b801500721c1265bc39d196d337e3598cdea3bb0b2410951db873a38ca8ecc3891ff13c3e02d80171e1d475e6258afd064a32e28eac7711a45474e2038a6aa3a31aa4356852b0b15473e329858f0c5631f46c78687181a3a74438912705c6364a8e6c05b0e36137c26d85e7008d1ffe02d8ae90ebd1ff63fe87fe9e23016c00b8f109d8f016c1b687071d8e1c0a8e5c17d2359366e0d98d9a8acb120c2b284bea3930bd412151c7880e21ca8e2c7630eba0bc414f4fa9860e3ea28e1c05b002a004c00b8938a3830bbc14f51bf84421bca8dec553089e141a8ddc63d0c25140600e8501054146e602d84fd00da18f40a68612a36f1c743814b3d8e3e2cf28dac10306e146ce1048ddca363023404884a7003604228d7c6a90d5617542c54d559aa6186c2c887bd1aa946b60d49010a2af12942bf9156a3570ff45ae860ea3531c3438151a790f6205a8d2c1530791468e14a875ea3430ba440d519f8cde3c1a75fc72f1d7d46760d981ab0c25466e45a88d0a3330f9c183842ea11f309c4568321211d434630185ff033243428cbc72f1041465613f82cea3270ff443a5191842e30da8c7c58f18b146363598c02a31704040435189835e030a8c3c7670ac2205a04ac095230b016c1378046a307103c5ca51818746362a8bfc8171e43152c790435f881a0ca41af517d907620d4352517b836206cc1b5517985760c6a05bc0b7028145de41f827aa2cf176c64c5161846609e28adc5d70b9545461208702a29b18ac60d514983661c0c38091398ab2273a891c2c90785170e33288710336170a88dc7c71739442602d850509fa054c0ad806d16060222872c87110da17fc1718543129542b611e81f2a0ef12145a95075a062138c2258bf6a0cf12145ce505f8e56178426d504f8a4a1422824ca510402285a81cc375070e2852817c6170c1e05f40ae502980ce192a808c0c102b933c62318cf0a01b016c0098de6a0171ac43674c1f9546299c60f8a0aa01318ac3108a9295e3164c0fd8af0a00b0a5c1e14ff59f5a185c307817d0a56192a7d6c54b0a4216327d3c3f90c2e183c0be852f0c953e0611a83689ebf034c1c4912283af07540eb817f008a04ca7a7c05b05362c227a0c18507f53c1e24c85ca9deb016c00a8017002625e2774c5df14153b1e0d78b209d7f011413d4e9785ea2102724c1050b99210602d884091b30f9446c40018492000271dc38d1e81335e1bf8cd69b8f1cf46e347e58eea40e23f1c7e301221f92717c825209123661f688d89c5309247744df5806240ba6f2c323201913ce0178e3a88db13cc2364dd5864642b26d1c39721c9364e04c8f5e9aff1acc8ad4cd98712439265cc3871c5d32d63ee914c92d302744b44cb1806240220f4c2ad03d132961768ec69933154c65a4c778182402a62fc05b002a004c00b8948985b016c00a8013002e25fa5f4cbe916692e3e0608ebe966b016c0098017002a26ba575c1b106e1278e522882b1485277e51582391575273e02d8b8e908300546ea43b19d7a2a4202dc3b113be016c4f18841139d27de22986e493e710346f549efa27e16fa4f5c3751949279e48b8ad493af213c34382b9224e45224e9d1531961272e226847093871de43bb8afe908320bc42049bf803605724bdc0d306f20d12493c64d16e1230e32b8ba89123101c7c9485b849e130242acb3509b91a3614e875e8bdf03fc1b6453984620da225cc3ff18ed0296218843705aa0c32051c6b71971027e00e84a6810b1f4443782df186d02063c28afe80bf0c846d1405d9afe16a202dc9cf0d8a0294051805b10aa1ecc040805f1932279c3de89ef0e5a017440f405f938602144eb808110aa1b14052809f00be12e44f387bd13de14e44e985db0e5640c48b384e28a73020442a84b913ce1ef44f786b10f6602940518c030ece207441a881a8973016c1a68081010a33644eb88550f660ec44ef8f8113a600f42318e79097a15c423d89ef0e2a1c0217fc1c5176d02161d889df010a26fc0408c0f0c5620ac4fb40a18212) (ReplayFast.packedGroup 6 0x4ae695c8a8ca65329a4956c76b14d541c620c907081434c8c9ab80a1241b11343b192cf15a60f0430b81b3266102868d5852f08f2134c050935708964c8c30c84532652483495692a515ee0fc421182ef0b9618241e452ad88324d7c952520da6464d5c99491ab0a5e11e426a84d30142112c226861907fa114c96b89271f4e18f403692ad0c2e0ef41e0920d07fa108c17482cf03ea4b5c43786d71d1948361fe8419002e2d6c906536199362a1a952cc9b24e5204e1bd8a3a81434d5c22693232356204c57b80a106c70a543b140a190264c8c8d58af70c8218ec29784790e5e1c5c26a84d326ae112c229932907e24a949b08423003a006c20d81d501b20d8c1d580a0a54b0ff417782e9254a0b3a9b3cac11576290c61f8a6c902746ac29784790e2e4c8c9ab844d089614a41fe8453124e3e9c30b863d02b20f041de806d15e64a9440982cf245a201c9b2c55f002d4ab642592aca6c71c943978472a65306cc9944e899d122a1a9b0d35f084606bc0d985d0a6bf106c2e5867326bb0054980535b952229149acc05f14254d5e8d593558dba2fda9a9d2cf052a4d463af87630a061fa29a7c3c10c2d4d360d7900ca69728fc3b58a40a6932b045158abb158a29b49a3c76b0f6b1ed464f53238dba4c8a9a2c6070eba15743f45343949e31f4525534187062c3299fc63d00d94cf62c78a90a677326c9875339864642aa99bc003266b4adc2d4533383e60222998c55d002d4cbe0d781ab0186021a7a6ca5b148a2af47a68a2ca65b29445b48a64a45b0bdc916532b8e1630ba992d2d726494ca604781ab128a185a991c3fd16ba46ac1fc8bf700364c8c30b532799362a42992c84b18a14c8e0be81ab02b94b9655992e515914c861fc89b30c294c1e58993070c1d4c7e009855517b5092e888824aa63b259c529832307b63fec844531b9586291455e885f14594c662e985cb0bbe31da8acca5322b2285a98bc7e71669272e29189caa62b294c3de8a56a627296419183b4a62316dc52d530f8b6e292a986ca5f14ba299c6da8a6a9e730c8c79c4363825e0d8c09b530b879e42aa984ca6912ce299a983c945089a022a982c00325e94c0e3e38874a60319cc00b801317094bfe24f8038a5fb1f1c53352fb8896129a97cc0c102114bde56187c715794bd652a8a5118a6295a979ca7f19662a3a978cb851b314b5696a8868a1bb1c7486e52ef8026007a976c953192a007a975c3f90c1d2b2e5658a4306ea29b2565c37b159526ce00b8013136611da974c32322594b1e0bd91ac937f21a4695817b137e11da05fc0bf258d314655a8ac318a22b1a973cdb310994b9655d900f15894a960fa92a4a5c7296c5378def14594b8623a8479003626ca294c4d10a5211e2263c4c7089611d296fc3e514c94b761848a64a5af36cc96b8ab4a5b70bcc96cc29703e54b5e5618769158d4b561de8614a5a721c4437928f0f7a4a42968ca59215627f2967c2f705de1d7a966ca2b00022962965d2c500064b265288a53201e295a963c17902b94b160018a5a97730c8c5dc52c3826604d40bf80d8a5831ae437852bf94ae29ac5538e01141d4af62c78a8ca5771ae466252b996d6283a95bc58f14954ad626984c70b954ace61792aea5632abc5438aad20ee29da957c6d31b8e080451352aba55237cc95592ad9586259c55e52ab90de4a8c6e389e9135a3cfc53452a99582259c55d52a7a54621ba952cc2f10de1b4c9514f099e122b02951caaf0f8e2ab2950c72b0e4211d28e7d1cf15794a7e6ab8aaea53b289466a8aaca5370c6c440881ca39f26a45518a89114322848e7528da51a2b1a94ccfe522372ae455f8ab1151a4a2c88d5297956a2af460b8a2ca52b2a443298aaaa5274a44807927da4fa2a1a948caa30ca62a22947ca8d0ca62a9a946ca91155635c455e528b9572121453e5289955e355c5564c2f985e2abc35c8aaca50f2b0c942cd57157946ae36e91aaa50745543f1855ea5032a3c3298aa899ef2afc5148cf7156146ae1fc91aaa4ff403c551527d8ca62a8293dc62b154149e635986d2a4ef2b1c64a8ac2a4eb18ac5425273950e2a346298a8aa4e30c84586526f95c6212c3158a62a4db1b7423b526b87e601b2934c52908e1499e1b9837b06da44c2932c153030a0f22931cb1506ad4146828893ea4c314cc3ae525f80da13f45d6525d835e06a41e5525b85e6108a92cc1a90182042a92bcabd0c422a5a92ac201070e094a929c19d02311f2610f87c90de12bc65978e9f0b622bc42d452518fae1f64806524f903a205c17282bb0e4a0c6a926cc9b0b5216445414beb8b0e2faa925c1010ba5492644e803ea48f1c4c3815245872a38d2908c49d2421490e07b83aaa48306b41e58d9b057e0a8291fc15918bd48f647980a4a47708d41b852398b920dc291bc0fb06dd48d62518038a4671294698841908362cd2918ce970e0d48be251870aa45b0ba440e522b8aba06cc17b80149dc706fc77152298206174a913d00d06d948963f087df2019488e3ed87dd2019488640f8817058e0c6a90fc8d51149487625184a5002600e290dc18103a5486600b8013002a260a90bc43909dd0c7613d827905860c7290ac399007a045a909c399007a094a908c71f0e0915362a684a6a41f0c6c699520da3ea15ec2af83f909b946e633691b8a4171f6418b881aa1b3))))) (q (q (q (ReplayFast.packedGroup 6 0x1b744b294492571512e118836904da07caa24c64d27254ae6a2282910e6a4e7410b8231260d26fe92c812f137e4ae45a08a0d18a62822a23cb411419511630786130a46054c03651f7a87e085c8fb9307a35621bca1692c11cdb28fc2038a6892cb11d44d993070c9a39b45ed89491aae254a23ac9b3014211d46d289590dba3e8c4b2829d002a49b60ac83ca9f471c5c38c8fa292cb1b744d9926d0c9a2592936c60f0a4649b24b2c96507f22f6a4b2c01f12ca21b226ac64d22622f1461644758dba135438b8474a5db15642ae870a89ab1b744d980a108ee11d41fc84c700d201ac26984d50e3e2f6c7b0860f01b2085432692ed28821934335855d0e16322c6b283cd03aa0e9c09b8dcd0642511456090ab141951164389443992a50c2a20d2d9047a0052a1fc29103e550f67f38a14a8771c3c38d8474a873096c17c5437840228b2a1ac0890116021c98b543390de50c68e98a40a85f2efca15542d94ce101c51e542b94f2297461f8a32991b35f4675876b02e61fdc3a6874f05621afc646534987ca35f2660d3491be633046be92c11571330655f8a691982289aa14c29d07954a9e51d8a65080e4a9aa13cbe50ec15096532877114d1508e55e8a91158641dc54054218f8e31f2a0fc01525b23774173881ca83b2a9463e8a8aa837005411d92d898a330bc6285419810a2bfaa0bca8914be2a2c61f8a34a82b05643368610a5b34b6400a4c6b94d231ac51f5413a2aa022c9a3c75d27561fa294cc6dd07f126ce4d9882b268d4a4e9e781089b7f02446df511ba51a446c9499298a8230224045808720a1503e55e940d958e29bc8788a44a817403c5284843908650261208368a68f1b744d984750e561cc438d92cb13661b7423a871b0e621cac269847700d20fe42948bf70142336c9a3884306d646b430a5347a6e216dc50b8a5314ae291c9a38a5499b74eac6bb8cda9087210c1d0901aa80f2ab45128def14cd501693a8a90a8072b1c3158aa6a75b4eb455e49b38dba26caa00c7bd19f54ffe64d8a5ea7fb29d45428aa3177e2a929fdc84f07b64fe66058a4699ff2af45488ac7155633fc54053f787b64eca693c84f1096349c3b59398a7eb4f7c9ee87b718de21b29f9c03d03914fc6334860ea7df37e4748886ca71329545139389147d24ce0cd8ad492031f1c35c8b53186a21b401882df0a8a067c45389331202199c20b8b8b1c52286a9f6ca49080229729f5c16d086d344e5618a8b1a262a929f3c87127ce4cb29f4c841201a0dba9f3c7c727a94f966be8a40a7c71dac3fb53e194aa30d452953df8b6e295a9eec5b714a94f6e0608034a7b3000c52753d794b618ac52753d594a6100453353cf83624f3a9e9c65314694f462038a46a79f06a430853cda18633ec9a15321a64221ba6bbc5031aed4e26194838327114f2e8fe9332a79347f40f945638a06158a9e3ca4f0ca6292a748ce9114d54f166168df923854b1e3348613258e17429e1c08f273619d430953c1a77e19b49cd8612a77f140c335860ea6671d7c74b93330fd14ef61d9819702854eee1d48272a7731fe415987f4a76f0ee41da82db05114ed624286f4a7670f9452353b1954a2be455153af9c2e2772982c5ad02e216a2975c7f725bb4b7451151c58652290a6edcb351bb626ba4d9cbf71366023c7b0894509fa49b281fc0eb1be926fe547903f148526ce4df89b2817b02f401a49bf97ee0fe48e2860e93672fdc4df80a125d61934982866b0cd2251430a89b30e6a4dd46e7c8711b9a103452a8c9514ad26ce326845308ee26cc03491ad26ee373c97a530597ee4bac32689bf260a4e4a81fd03f14214c164df845308ea1c7c98253ad8c562a8a9d5c75d05e21d8a9d4c37b072227ea9d3ca5115ce28ea9d2c86d274a1ef45208ced14ad4e965298ced147941460098ef518be005482853a3851e4e8c04451c597ee11dc1fc806900d647129d1c22f03e54e861bd8344a73f2a445b58a12a73b081c0f9539b811a1fa49c1539999c2295a9cbc157010d4e563bd908898a34b5c6285375a5f24dd29c9d1ab10d94be611a836906e20e7497c53918cd2172a9c7ca3b201e29029c6d00f14d549fe550927f154d31469928c510d9e49ea9c2c72f08e94dfe5239321880e28ba4dfcbf7270a26fc9bf87d90fae4c829bfd37f137d4e2e1ed83b8a71310345865387a3fa1d7a8e2c6151b9200648e2538587f23d829becf6109fa02349c18613036219b4061937d25354e0e0a6815726fa01b29c0cbd122614dfe1fc875ca4870dc41b492430069430e52f8c7d14c53e8e7d190c30e6d4df67438086a6f72a4455e8c1315014dbe5458aa5265a2dca9b4c36b06d200d411d900c937f4dbc5fb92eb07f218540d6936910f626fa9b4c4750e5e114c0019368a6df4dbc23a871708a619349bcc871265a4d5c6e39284a6ef09041b853758026379c4208370a6e7296c2068a44a6e3296c55e8ac3148a1f1c573536f97ee4baa9b6c6b319a94da65288a55209249e29abca5108022992239cfa308e614bc3074e619cc2296a996ca55080229a2991c01302b94836996884f1836349a050c6dd014146ae8d587bd0f6e2ada8d5cab90f8e2afa050d32326ae483405091ab0a5e186422984790e561c6c4159368a6d719ac2af5369985e4c929afc7210e5611ca050c6dd01414cc617782e9059d) (q (ReplayFast.packedGroup 6 0x4acc9b0536587ca29b29aac4690a5e1b74239847909a63fcc2e54d139a26091295dca1d15122a2c95d8a34a55f4abc9935335926e1fe2970ca59259733ec53652afa66a2da49ff52ad909e212c93b83e5255949de6058a68a237302c52f5043a5821bd42428a7a9b9f29bc55e8ac3187e29126e4c77114c92b4e1469364908700e401a85d08d1f1c3c38d847888e7210c6e480a108d218243478af708e64c3458d8ad3089651243268dcf10da1ecc7ac4dc988d22b4c421861908a61b749524d1385da5112569c843014211a4304868f15ee11cc569930d1636193429786dd08f21c5c2f44b1b87e22c6a569c4690d1e18ec57b86090a5e186405084530dba11e43979025266d1a3e42184690c9a186434786dd25ae212c93b4691a64e50e46758d128d1f11a4297868f0c96062442186090c9a028422986dd08f21c5c1e293788d1f210c32684690c32114c334868f19362a2c64a8a8c8d1f11a4297863d00da11cc81d83150d221a3c821484388e62f9c5694473a6aa11a6239844d08d220ac3078843255e11cc226847508d2446c6e486dd25c21cc438d92ca937f4b5c4df8ac69b93446c226801b0dba14a497084d30c2a37240bb88350d5d4b8604692e0a237193481d930d27ea446a986c6730cea005a88dc003261e4f749ef8c7f149d40ee335866d002d31469868a689087210c239844d0c2a054c7b092af0c9a11d423480a122361b7462887310e3a40ec1cf8f80a0774b5c4389431285a26fc807945298a3024433c903b0896006c22994510e363142a28c479009601ac41d883d0b9e03641fd81370786041c949c2ed06d1446e2268f61002e19cc36e92930e62446a949c64d089a3d8400b855d0ce618540a9903b003a006ca28883b107a0dac1b480d92526091409b871b009551763158a38937f2b0c54089bf1555516e3158aa4a8a73254557511b8e3a446aa28c44b003a43749c9484388e6113423a80a108d24abc2268f610cd6005c30a81530c9a1b74294883b2726210ca1d53f58e3a4e4a9f3cdc31ce6289a979ca7b144e004450652af88d220ac23487150e4211cc22684750e5a114c32692aea5c34b8430a523b90da1f1c268446988e61134234860e90232044353446988e6113423484750dba114c7b0861525c248eca24871f27e948ee326871728a141762c78a8e90b329649548e29145517a69f3886c88d311cc22686150dba11d47b0844b003a0284229923b00d611a442c873320ba0f3497985e8a19b1da44dfc7b718e917a60a9903b0c9a1cec399801b01b217a433990cc8bd31cec399864d0cf217a4976823904ca26fa979c4730896113491d86dd08d22164399864d0e763d8433590cd802e08dc5f2cbe50e1541761e18d978542279e17682f10e152166239923b00d611346cb86dd0a5211d47b0844b003a02844f38719219a41743ee870b05ce216440e505d90b24172866c86910064334385523b88e6113430a81531b2e1b747b080a100da11e41f8886907860a3400b866b110a1c5c4f3c7ed08e6113430a8d970dba211c23a8f610142114ca29850d08d21cdc124945d079a279c00b92f30cf21934a2a945b2475515ea2b84d0a5e7193433492f928ae4aaa4f3c64d0a6e19cc33589e725e62aeaa2ec47328a611a4035844d08ea365c36e8f61003a028443483c30542024443d86790e6e1934a2a8d0728b7476c06e945910da1f1c5518a671ebe282aa2cca69154a3d7c50654558c9a5154a2bc86d10e21f1ca16545594d22f1c51f545388e6113436e84750c9a114c23c94518e5e4a72a27c3e51979511617382cea8872b0464a8ac4a87721c4a2184d0a873500c64d8a8ca84f290c2038a6ca6c729945e28a3a91171f4c4458fb6a6bf1f1c55e83e514cd4aae53d8ab719662a2a950c28d28720b3a94ccbc51489417600b831b0a45365e36e883092cb0a341e145238a9e157440e44d194d22f1451f44759ec235dc9d5801688e711cc94c860e88e711d4239943b0c9a13449c9447388e626cc94c938489a34a8423a447388ea26cc050882b08e6365c8cd447388e602844d98d5108ea1b74a228bdb28765042239c4750e421cac239864d28a64d7a23ac96508ea26cc05092ab09a2513ca2844d193662594955864d28a213449b185230c2a0efca1344d1a8a202844d9896525564df436e84750e6e134482e537da2aa1834a14505d88a64e1429191f3270a18341e5829505361d6c036818520ba4df498f545380d201ac5f2925ea8a34aac4b289b301421934667852323cd513e9c2852325734e1430694290c9a0f2c14a829b00da0614a2792b9263d513e4a48ccd003d51369a394458c1a0f129c2c615077e1d8a95cc1b101854aae4b284751366028430786132336148c281829525564d8c1e1829502b22c4c1649332a5571b744b289b323360a5430981590c1e140c23a80a108a60f0c58982c920ba36f46ee8014a0bb417449f4965a5721b749c2896493cf30bc4388f2b25621b4c36782b710da0b8c95587c7135a29a43c5840b13cd4aae4d48aa314ce0e2c20588ad1c8a23b40e180a492cb259423a86dd0c9a114c94ecc2f10da4a24369929d04021f1c5134965a57211d44d989650dba02842298473288a1cbc14883c307e20b2495792ab042e50fa957cc2f25124abca1b86d2a55730bc955886b0de24a7295cc9b308ea) (ReplayFast.packedGroup 6 0x6dc30c860f0a961aac88dd3b1251d4466783849915b717742ea85d301ba516461a8c1f157924ee12284d518be005c8068f1112a60dc435c8cc52261135656d808a824724ec09187230e4a19347f99119052a0a7412284d50cda19d46cd911b249f4cf49bd511b879a3fcc897884f10da18643d9938509fa162494d44d5a25e3fcc8068b5d07fa0dc426a511997ce1d7a814c1af20513c3e0098f0ea053061c061493b82463fcc89787230e4a40a449d818d02b2184c30b861909fa141488c89f5157a28b45408a91264e1214648858f21163a7c22a80c526f6420c06e84f301864a5437a897923721ecc74351198c32056442783cd23ce0f241fe829510e2302c88d907f0ca6298a49dcc5f1082005400b900d0026486449d8951090a163c609865312d644643d9875f052a450e83f919aa23321bc37a83fd044242c61b8897c9aeb4b3c6ba507f8c724cfa814c7231eea44bc7f989b302b2185c64c85cb0ba603f42f84ff3a59e275a7d7d123041d3dd68978f7507fa4b3c43789b30f6606bc3ae8c990ba53dd64eb89b302b242c48dd902524bd275e3ec8f4e9367005c80691428247275c091864d0e4626cc436887125562af453c8a8905c61f2c2c78ca31d6a066c7ba86351c8a3e8e1f58fae9eeb324442780d507d639124d9c9b310d9275e39181230c9a19a44eb4ef987d6213a4ebc86d10e24ebc17189d70f8e26a455e8aa311464eb477c49d790e221b417193af135a2b0c53d8aa50c56275c60a4d738fa21bba689c4ff002d270e035902892032884552885f147114a654792811965048e3928723024614a47ba9423239e191c480886b13671f1c955490198fa4ff2323d405223514a609187230e4a14a430784e719320eb42e985cb0be203fc9b38d73285a515c435819f1cda1ae4a158b53186a1d4c3a58031090611fc16f81e3055a0a1c475807f12022252294c1230e461c940ae88810a52191c1fe8f748c8f36bc1e283c302fa192c035852b249e0bc41508d65223114a62948abb14562b0442f8a428a5336bc30c8df32636344ca2b9277109e212c1fe942d10d6067c35c942b0a521ddc61a803108f6120c23f82df0ba6191c2f983c50786182c13f84510ea600d427681d9123e22640058901a21a2712234c90112cd048e23487230e4a26cc7ba83fd024626d44f88abb15922b0453692a9151e102c2048eef15de270c57141239be6344c7d18123042e3fcc55e8ab714ce2a2457187790eee2bbc2c7840b08122d0c7224ff3986a2a2c955886b2085048e1b483710756048c08e88109f4737cc6899457285a21ac95d9043285e29ec51f8a6920fe2e2a7bad2a91ae737cc689d3091952259c4f289a91e7e2af2654c9e9135a3cfc56149b388d2184c0ac872327e2326458987250ba6172c06e85d90756041c36f89b3042e0da41e0841903e6403427f8034936726cc55d8c35158126ce6548c3514f6289c4d98a0c9953289453c8a0b1367034c90a469d957a28b45648a6f148a0e54938468f85920fea239c38324e111a631c863d00da0a9430c867d0e461c9423489b913ea2af45618a2d150229bc35c87c7250a508c2d98b530f923e944b3847f090632c42058c4b1d963dd406585aa88d3057439287230c7218f4036861908e6446c347847b095612b400e8091109e49dc122869d08d20dc436ec0dd21151a3e30c911b109e49dc1e6869d0d1d11a693b884f26be11a4a17942c8d1f40941e1815b0c16056415e845107860a441468d1312a6252404589511276490c35c8485237e44c2239c7230c7218f4036861908e6326442792770d1e1a761fe84688d1f134c6b9884e8a532d4ca16846889a7185c0ad8291051a00e424f844c88e718e431e806d0e4a05742e585d30d3a1a6c2ec8473035e48b4211900d02060d9c36f943f15b200d2239c3ab0c3240940ad860b18ee0da4228803519523592234d35f10dd0576234852f01421a3c0ae444d802e056430b415d814211a47d1852f0dba11e438f863b09a626cc225864108e6113430b91ad003605745af86190a51134e2348fa315ee0284239852f0c32114c36e8ff307f211e41b184d30e2e172c9524fa3814211cc234852f0c321b747f992a11366006c226861702fa46b40ae8b5f255e3e8c22984790e3e4cea957c52f1fe6113430b817d235a006c0ae8b5f0c32114c23c871725494a8636e84690a5e3fcc05084730c32114c1fc847909a61c5c2e58fa7264e18f40368363253b4b5c4254f7f8b96176468a40a1814220ac9574ad399362a22050c6dd07f211a4297847708e64abc30b8641003611e42698ff30c32114c05085cb02ba023c569934725492b4e36e84690a5e11cc95780a10c763fcc23c84d30b96186423c872f0a53114c99b40a18dba0fe4234852f08ee11cc957861715ee14a47f980a107e20d8c0ac8ad30e6a1f8c2af801706264a82569c6dd07f211a4297847708e64abc30b815915ee0d8c1f8863b087211e426984b10a523fcc30c80a108a61cbc56985cb07860aec146881d002e1ecc29b8c2f253a49f494886d3186e1bbc01781db19363dfc2d44ad390062b4c1e152af88d214bc36e847308f2134c7f9861908a64c942e592aea64b11a429786dd08e63e9c31e806d07f218642298363185e4c949aa84690a5e1b741fc84731f4e18f4036836308f21864229872f264e))) (q (q (ReplayFast.packedGroup 6 0x28ac714830f876621bc13f8d10832b0424057878f225e1c8c39285f3061e2c345d8819513ca26a455e8a2507b63384714838f10de21c45be90b4832b0d342f98e15130a27045168a1b143a0f6c67083231dde3de43d9875f04fe37041dc886b1e4a059c69d8b7903293de6242886f17161bd420784110d7a457a70ad1fd0f661f3c3e8875f04fe38a44388323071e38546e083b3077626e44fa8a8115220f640cc84851f9e2bfa7a6c1f120ad37061ed832307652ec62f991cf0f661d7c13f8bb1157a0f6c6e04bb1a39e37c43e78bb1130a27045168a1507b610347bc8cec976337c468c8e2907660f6c7a64b0d931a272452d8a4914a6285c525838f090a2c341a68bb1256e16ec4358f3f148d2ec61c78eef090a2e2c5d5886f10da1bd441286bb033a087c279807f0152240c1a283e5082d2c367778485071e27244c68d19145e2c3486a91bf082622c435e9034861f17cc2d98bb1137227d455e8a5b145a2a04962830f071e19f47a69129142600f4437887116fa1f4445b91f7a24e494a5d8cbb123ee294c1ed8323000644a4914d0ab141547de5d891f7000619a4894927123fa1ecc3ae8505193248a42e98105270e00d2938c9f907b64ce28fece2910dd47de1a689c9149247dc3d987d10ebe1d742828c9923fa19343348871149e4f5c3438e39109e064446c51fda452174c49c810523f947de50b838f149221b443791f727ae4fea8fbc19f139226342d985f30cfa44a44fe803d1f3222dc49b8483097d3e6610f8f98976347dc5d88a52a3ef000c33491cf0f661d7464c85cb0ba6176463b8ffd0c25473e8fb886e976334646f885b3131a272450b8a2f04422c3486a835b082603745d887b30f9e1d744538505193222fc2e78b5f0ba64e1c33489390be2029c08680f0976303744368bb10de92efe25e84bf0a2a15da36dc66510e911a636d80a0815f042439287230be602bc4fa8abd14b62b0c96293710f8e19f41a68468815f21648ac834d0be602bc0018ce10cfa473c5df89c1144e1f1c234ccfb08d12efe1ed8e29071e259c437887116fa3d0c4f489ad16f502be4e48a4914a6285c52a93e10f8e4c745a9886d177e11ec2a2847f0c9a067c52584f3064e174c59b80dd01fe02bc90a89fca2b3456493891cf944a473c55b5271a7121f1c98e91f795ce38a450a51cf9c524c72084c6d9021145d63ac83c8a2bb21c443694310f7a50b288dd1ab10dd446616083c2a217054c1fd50298c1a11440444f15a63e2c4a4c1ca81090a2a42084c82f021125e620d84190029048e1e582f902b20052084c109024625e44938563268e141430384fd257251324bcc109024605744c18bef20523c544bc9413157a2b1c14e820b09fa1ef48cd806d10de0ff44ba4f1582ba048c084898317de40a4a098f1509fa140c14e820b0ebe466c03687e9259e25d2814c15b19822c4c30b9353259e13f4281806d2052004a78ac15d17de022c04487e90ebe0a548cd86192215260e6f38983157a2b1c3de886f07fa33044bc8bef8a0a11443ae855b268d260e6f38bef1305379e8aa829d03e6140c3af82f50fd12fbe6608b1307fa18644378c0b1d21260e4c1850322ba022a4c1d3470a0a00e40438089006a252400f93330ba61ef414a8983233631f483f896a8e9f12542284109824646aca248c2102111a4689489fe8abf184c307815309f201b2084c6df02121a44394812323561f8c0ae890702a605640368bef0e9e0f0c0f983cd042e08bc00a84f50c1e1864295855f08f6213c37a8abc8e9f054c03681590fc60a5c00a84f50c1e1864295874f0abd2fbe0a9806d02b233046f383c3079a2fbc55e8ac3158e25e427c845108f633425f7cf1517de022278acbef12a2022c00f894912a626cc6da921897df13e45f74de782a601b4150808909f2183c22886190e9f11ec9568abd1586334456341098d221ca4091815d041a47dc812815b02b21d3c1e683bf058a042413180371bce503c11a8f149bcf46ac88c823527d213fc5f7d0db0c1d04268d587e305f23c5488c8d0706d2379c01a839d09fe2fbc084511990de50c46be8e6c8e9f40940ac815b078609fc1468f150e9e341c6f3803509fe183c30c92ac8e9f05640ad91ab0e9e21b278acabd15862b1c5408ef512f236d427f8bef15211d3e8d5886f033e3c547ec874f135a2adc4a98a3f0872005c6ce8d5d0a6e13fc458860f111e186474f474f8ed633ac3a7861922e93c564f68a7d15722afc00f8a410d7230d45a98439221a120c58a4cc182b62c4c81283c50c2e41fc0c485250c951a460919449024624ec3488adb82b2241e8128906927746ac61046918dbe048c3628739235605746108adb120e054c036869112764b64a0d8217260d24ee8d5857909ea14d4941907f08f612648e78b5328391a468d58c21120e1a4449d4907801a0f12348c2d1096246ac0ad8153011201b421c850d09f2183c228861920fe11ec24a8691239e119c4838b53272621bc4f489ad154a3c54545493b92760a845d74adba356308439c87e302ba40940ad911901220a341e1887f10da0f3416282f9042e4c1ca0d803715b64a1439c8cc1255a41040db86192236135e35584d70d512b6e24a8adb0b9544668d58c21204a056c49d829103e600541e18217079a21fc436911924e24a1655e8c35158549c666092ad2082) (ReplayFast.packedGroup 6 0x20262c385d5170e0414928933b0f2a20247255057a5c24abc0578c1d20ae1cda701c6570cb218ac4568e03109e05ae490816b0aea1a2a82bd3250d624c1c39e84b10fda435c4fa8aab0cae19649418057130e07fc369845d20ad435e86b8f2321a64c943589307096217cc94192b916fa473a99dc5cb0b9a126424a8103270e210a941d3250d624c1c32986570cb23b8494188b0a1af027404c90d713b94cde32b865915aa2bf4994c631264f0fa442752e1815e1cdc95792e118394c9610f87d1186d4c7628f86ce8d231a44518531b909216aa987c79309fa18e429a4ca787d2329c42750d38f0a434c80552e18d624c1c39e87ed25764b8481a8a6ea5c31ac49709307806200bc37952e18be619f479192b916fa1ac48df80850962473e929911d8d6246fc791820109661b4c57e8c27114a117448791cf1ca6447444752b98d6246fc042886b033e30dc377802f0a8a4ae295dc38f1d5d4ae692988b6a55f19340578c1d0e6e20c426b92a9255b000c52852a98f224a8414a83f115e633bc49f8d51225e3fcc1e481ab00294a8657b919a89af1e4431d887b0b0e21a426b86a50302178c30981a103a54a6e27e853498330c0c60c52858c66326c28e884a89670fb425952839672473a665c05915fa249456a8575224e1a22050c45319960282481cca3225a163c0cd80b30b760d4403f8df512060cbc20b527195de44d2929c66515aa47f457e4ee18cb23b828fec6352132213a8e7c0090436122c37951bf88ca1e1436751599cca070c34550b58a8242ca68bc7c7186e2d4c4b38c3f0a8a10240cf807f1162237c59c8229088a079441444458a8a16d4222848a983b02bc61787ed1a22211c68b89e9135a2abc55b8a27206a29a249ec38f0f1624f44a088a901aa3ccc60e8346a06b08041c786d308ba41b428e80931be21f3c82b840b2069415e1c788ad127a1e2c02991e3064e018281acff10f1624f44a088ad1152449c798c3e3086137c6100838f0da611740498fa50dde1bc4436886f0a8a067c65884f31d96447268bc0af1a2230bc39b8d17144a2ab483687670eea1dcc512838f155a0804a038a5314ce26a44f28f310f9637c4438840b1c3e03541f1834a9be31f2c3e689a913ca17cc43590351c3e426c6f85035a24e19642188aa3079a18ec43d88689e63299c436886f0c9a0ff40cf84091e624a4431d887b0b0e1a9435589072023178c7bcc1a11e9b05dc0e94f318c9a17cc2d98df10cae2a8c31d887b1daf161c2ea86a49be326a44f288b71c8a3b841928e829a2f02bc39b8c3512ce1f1c4368b531be630bc2f98df105be067c2a2802f0fca345c4e08a19115a01fc2038c61184e237c06a80210451345e3f282df0a8a3abc714906d0402345a6f8c96707fa2d4c23d8c35042e1f1c436864d185e4a9c6f885cb06d217741d54e4ba0fe1a9270ac7cf1c9537c63e389e114462a1c896858f10da0c9c5a18665186a2d4c24384f29a8b080466f4d1799621b4c3b988e311ca10ec81184ed163d34460578830998b169c1a54c8d8206125401c4c51957230d455f4bbf8b0a01b25d5ca530f8e2952057c82f015d2cee8ce89ce8dbf1b7c3074b0d94ae2b9c52047398cda184a36fc4e70e9506563298a5e8213100479f40af832a2aec0578ac50f7a0424970446981ee00d2220c6bb0ddd065608480af032a110439493110b6e12c4394873927be11a44e48a530f7a21b432690cb10de0ff436c86df161a158c9878c7d149e23641b880dd1a8a2cec27e850327f6186431a93c1201a0b44319901296774d1c66d8617011e18f480848d9a0ae3d3411d93508ac7158c266c5d3099a173239cd3df1a3237c42db898d1392294c50b8a2f0f7a33141108d9d21aa21b435d835b0dea16e42a28b3a88830654057810908d21ce42208bab0db21b7c5f7873911b20ff42008d070ac63a44124834d177e23641fe886d0c9a338430c860f1aee184c27e939b26e9158e0818105006a4f2c2818563205d2efe4dc89f5157a2a045638a910f7a3bbc7bc48d9864623625d5c4691492294c52b87bd0db21b7c5f7886f10da0ff43268d0701ba2eac5258103020a24e4817850327952c3664b8bef0c32345a220c0af0e7209240ca81090882346446c9373081a103c4c489c5148228f45198fb50f7a0f6c8448ce1215618d4436851f1c3a22948098937113e3cc246cc86f1ce20f6c8448767061d11060848d19015e1ce4124898d1392296c5248a5314ae28bc3de837b10da432c6ae886f1b3a435420384410c6a18cc4548afd11e625a418587f88883432c3de8e9f109e212c1f687811dae22948098937111e1bbc22084ba86ab12141aa8baa832b042405781950e5223645868729235621b44378cfb18a20ff46838411081e19342f985b323b6040c082902f1932172c2f8867d177e26e44fa8abd15862a0445b848316a52efe9949088961b46ac2f9898d1392296c5248a5314ae29546da876b10da1fd443785710ada159c0cf8c8d05b622da46cc5f311b246ac9b883db15ce4f9451f48d9a35626344e48a5b1492294c52b8a55145e36d43b587f510da21bc2b88567082a104c45b4195a62245641a685b727ba4f7c3b591ab1392294c50b86b90fea21b4437819f1afa33ac3e4851711b102be08480af0f1e1c940ca8b0d15912ec644c8925177d2c3652c832307b6)) (q (ReplayFast.packedGroup 6 0x7d441383b507760f348ca535f8c9a1ac442c93070e7a274453a8a490cae19649af832310524d84435840f0dde22644898444a6c3184c09c8f3914b94d7e5248af726be4fb4437535f854a196432b89d10d624c1c42387ed0fa2226456a891312860c8c41484451d962e6c0ed80a30da614743c548598f2241cc95083f106320a5442c4f758f2218ec43d93bf10d2325c30984a902f6174c7ba91aca6ab166c41453519aae29ea9a7c32306894cfe04e809713aa121425f533b8e5e4fb4438531f8a8e14fc671523d80fe05b491e530f867616b2404c58510112bc62318af098c716c42d480d518c54b8614a8cef0526256a95dcc3516a6259c16f8545196211fc0cf88b111c623945a38c4103c608a420690230eea0aa436852b9909642249eb5283a25e4a0c00a52af8be2172a941c7d9270d49c63199036a4d733845274293840e0a4c1675253851e1d7a91fc03f0981473e5298b6914cd462627e9154a23b061c03650d79982462400950738a0a44bc7f9844c9c9701a492f4cc582a6185a43bd42d10dd21661678cef03ea081c597895089af054c309406180c202bc26b8767156628ac4448aba89af018426b885900c22aec26b8ac11aae193405780611576135c56087c71a221cdc5368bd1148621dc5549281099a037407f8f5f142121de31d887b0b0e1aac43486a50302178c309815903a5135e03080af0e6e344426b8a6d198a02bc39b80611a220574725907310ee2c0c0d98419225e3c3a839c0611a2202bc39b815d1c9621dc8398b0290ef28ac5368abb1486509c43b44d78c9a135c940815d0e9e3a1c0018a589d0f4a841f8829519de256c6a88e8720e60f240ac9086a0e7106c20c8f0f0a061f5c9a78760a0af056c6608b67079619d414d8012a06b3cfc701c40924e1323e02c8afd124a323a6f8c7cf09121bba647cad50aea323a665c21706d133166fc8a58983b106c20c8f0e8e9f14143a74ad38082095a089c099013610d2030cc1d015e1cdc0308113144a2ab4569879102ba392c662887107fa000c5818a52998b1e4431d887b09ae21a4336866b079a39d462f8ff314a52b4e4d489e509621fb455e8ad30a1a1e4c27e858302ba14d44048619154634e460a886d10e23a746624ad3957a2b4c5334cc58f0e0b8c6654ad3872a37e4529887107fa479c1e6884d109e40641008cc50da5044e03080af183a1cdc089879102ba392c5698df09b7747cc3c888691006479c8978dbb1aea4aa48ce93870a0a4c7c49f4df190e20ff4581935695a71e440ae8e4b09621fb45698df11c053c460098f109c0728844e089850d6221b45d488710fa20ff470186290c5a332c00182a5142e01b41f991e69be32b4c6f84e0f8a761bba6f8c4b11be24ebc358886d0fa24c1c7074df18d624c1c9d78df09c971e4427e85830c7e14d2707cba90d621fb45318e030c5218b4665898703fe0ae45a485a71be60d2a701c6870d0a449c45689210aea119428c86ce9be31ac4423873d0fda40d2581d1e7240a49aa569c7910c7621ec2c384d710d219b43358ad30f661f645818e9710e630dc81d80151e220ff4110924312f92b4e40e875f05ca0b1418d411380c202bc60e873709621fb408989e1134a2ad45698aa124f634e460a884f10da2ea434282b90fa214646654ad394461fb433e8587101229944d289e10e7a0e546fc886d14a21f3c3e88aef10e20ff42058ad5115a245c46491e7079a213442786330f1207f42f5834b1207034c0e4411380c2240c5168a191382261443687cf0fa243240898870928f24842ba4903815e307439b80612576251c99286b1260e2ea44388a6f15a6240c52f4ad397521ac498384b10b6644724a3c6b1260e1cf43f689471e4640d24a3c7ed264a1ac4983873d175221c481a8113a1a649c2030c0af183a1cdc32692af0226135c03084610006294a230c79125420a541f8912f1aea48fc1e442d587fa0b549ea40618c9a135c03084610006285a230c79125420a541f88cef225e35d41e481591e2101861c7806085ab481495041f9838a118434585152015018695d93250d624c1c32684d7096207e40298057054a261c0ff82b31692095c22e82d50cae196403088ad0b2a226c02080c90b561a0441480b302290b5600192a1149d07e635893070c9a135c3c884b12506000c5278df125421ecc8d1416ba40a2bda089d2af0c9a02bc60e873709621fb470189e51352289455e811315464eb49488c150cae196442787850f0e05ac0fc82d507060e6451e8fab14150b56755886f05aa0b7c12841f983f21b342d885a902de318a0b5c9a913ca22b40b58e448227299c1ca811290131e4c0ae930e822719f44d489e50c9a1cf425887ed0be62bbc86481130b66202451e942d10de2df44a380791b12199c4128ad3125d251e45b87d321aa251c4128ad3a37e2bf2089d0c915de26a44f28a890cc619942c78ad315fa494c465890f05fa102421a886f03920b8412a8113022216b4707908a95a711943198ad29c074abc0578c1d0e6e12c43f69057130a27045168e4b1442195c32c862b21a63054042878715aa22b499b8e0315fa24848394e4b9c96286404290d30cfa27044c2864d0be60e048648a15257220245be92531439392e33e89c1130a1fb42f98a19010a434c57790c9257222a457e8b7d11e62b5418681930869) (ReplayFast.packedGroup 6 0x2bc0d08d1100c20b5432692890e5e26543268c2f18ca21c44368bab05c610441918dbb13ca26a455b87cb08c63dd456a4dbb864621c46ab9307175227a48398f24932b1cbc6178249132a19343f68c651b7627944d48ab718c2300c438886d0ece1dd43d987cd0f962bc4725933b1545392e43d866b0cda21a462f91f3062e161440e4dbb8c9a31944238d57260e27a49558b2f180619a415b923e98cb4d4453c49958be6186457b863b054a392a16ac1a11a22018439780af1b760b5474383ad155e29dc9518aad13c230bc2f98c3516a6355c4b382df0a8a11fc65888e311ca183c62084e720460ab43a542d5815e01843978d11034236ec4ca82d514a62adc53c89a913ca30bc5978c6118061dd47518aa3064607ec5788c6510513a8e3b38a5310f621a41e6832327aa3fea16ac1a1015e01843978c2f0492424416a85f30f8e4c1c95d8d5685ab42440d08995015e01843978d111b7630bc1248463165e300c15b85e90ece29544f488470fda17cc75182d515493a8e4d689e910f60c8c7518f7510d6103c65886eea12306844ca80610e5e29ec9f68966932b02bc030872f1a2206846dd8c2f0492265453c8ab725c226a44f28b2f03ea3184601886d10e21d9c3ba87cd0f9642445518af1267718b4722840b14cd4b8653c89a913ca118c59781f518c2300c3b3877503f62bc48488aa30c5a19fc7328c2709822274729902d007d4246589887b10d20fc400691f30c1e157c0ac858509ea507c4a449959a2202bc030872f034236ec4ca93511aae30bc42387ed13d226b42318b2f18064aac3b382b70c1e3264848923f954a39443c58af1128218b4454509190f621a42e583cd0bb2511a4cacd11015e018439781a11b7630bc39782490fda17cc4ca9091260e48fc3e392bba5763cae2318f2aa47f211c4f48aa5165e300c15b82d585aa18b43148e46a123092439789950be621ec26b8b050c2621a40ac83cd23e60ef42c286ab0d4a06dc0e9811f0bb2341c5658c6b0f8e4cfc98392ba932b29ec4e889951a2e29726ddcc2f049217cc30c8af70c760a947258dbb1d0f4a8c8ca4dbb849217cc6dd930705aa4ebc6ab8871175229ec7438a549c9730bc1d68e4b13c22ab49518a77155e2a8443792c10dde355c32b82df08fe32c447188e520463102725cdbb260e0b549d78d5714f62a947288af09b7727944d48a79156e318457842d5a60e0b5498384631e5616a44138dbb0f8e4aea6ddc4630b622a9457880d31eea15ac404c89d247d0b564e88a7b14ea259c5a98c350ca6195c32c8c6105be22644568c271226122c222845d2609068616a8d1100c202bc0d0880908c21e440ae8e4b1b7601a4035929b100a497a725caf70c0e0d8a404c8091c964242404c72f1c96202472586690cd619b443893c51b8a4b841fe8235227d4b8699d8d3b14964aa66fc8a5e9c9721b443887b307fa2c0c9028e4aa26b47cc43441a185aa344403080af03424aa4230ca511bf229920d0c1a108c2424652988599bf2299a0d0c72f0d62068442c880990e221b43e88ba9275e1ac498388091bf23c94848938914b9424653a935f20e7118c7ba48099492300c59782b71011216635888589d0f4dc47924809a75e293c5238e511d9a44d216acd110f22193416a8809250218ec43d8c9710d20f345368e8714b20c8c200830e901302bc16a8ab315763444326879100c21cbc4048c970c26183c27e8c9920e6200c9c1928312b603042e950738c26325c3c8886902f6174c74391ac9013193457b880914b24b2c3268af70c762aa432c86570d6227c44da87d115aa202452c872f14fe118c4da83231eeb20a484886d290130c643c8907307e24b8216ac0af1a221934030872f05aa3dd493e863b101236ec9bc50df82723ce27bacaad0c9a3dd486f864d25524de652893570c2604e479c8a64a1bf19349548a5121be46569ab886ea1bf2bdc1528aa10cb2195c4d289e104921fb443587d100fe23cc1868a651fc70f3c1c5842e85ab1cbc3c88fe30c9a437c948863b10f606844348825079a118416a830f14a5437e32686b103421cbc86f9194a6c30c8c525535f8646293a991ca710ca629d28cac6b1232a4d7c43786ef186e4cfc83382df150a2cbc658820326f5437e32686b103421cbc30c90df19a64d7a0d0c7910e5e18ec43d880910d244bc42c861302f601b415f8aed100a1f6435581a126453f8e32685b326f226a453c84631eea2a8c32b936110461ad42d685a90cfe338c2488fe3121d4d8632c865708c619342308a53135227943c887ed165e300c15b939b10de3c947329360a73726a44f2864d0e7a1ecc435894b05a20b749cd8c970c26183c27e85032706317a9cdc6190b5216c4413834107654de632686b1260e16cc2f98f7526be437c8ca886f0dde30dc0cf82df0a8a4de42318b2f18063cac0ed82b715aa3b2c73285a8a32b1934309813926be1ac442c930710d615243e891950cb2118c5978c031e560adc9bd8ad4a7131ac45978c03056e4dee7329370a32b293c79c8a62a1bf4d7c32686b110b24c1c30c919510de1bbc61b819f05be15142318b2f1e5616a40ed90dea6f3277445b519595ee0c6430c86b1260e1e442f9886b0a921f448ca86591e5a1864358930715aa4dc6358930708c62cbc9b0d0910b51465652789dd116e118c59781990b52)))) (q (q (q (ReplayFast.packedGroup 6 0x21b428a853d0ae61d2c490891521651a8e3b380af00c21ccc39a82490962003461789571a2d02f6688863b00c200348d580af185e1ccc2588735049221a468b80bd156e1da4436864d0dbd02f603080af0e6a092439984b1001a30bc68b85e31a2218ec0228b9f014211ec35186970c26172c6b58137025e0e7492c400d9a2202bc0308733001a2aec5628a6d017a0fd457084c887eb1ef41fa44c982ba47cc31f84fd23124a6c5ed84c908a2256a05ec061001a2b1455d87bd14da344405e8885051e2ba4320817907e90a3e0308ac515761ef45368d1110d24dec1fa40bd80c22b1455d87bd1a2218ec05e8ae90f3e0a3c1faccfb14b10a3e0a9919b0cd619b478780f785360f2205ecd110c760184057873302ba4dc45f793bf27823c3c6ba830f14b1003668880bd10c601841478e9b017a0f3407b80af0e661cd40228d110be635dc66d8fad09fa47cc8538b191f0e45cc1fa818102f606140068d8b1ace06c42ee8678a2e70b24162827296331ef4022839d014234fc2ee8a47149e28bc5258653238d0a3e05e8d1110c602bc03087330bc63a6c05e83cd01ee1cd40228d110be605749b891f3214e1ef458c83f503a2061409b812f073a037469f8a47051e28ba853c9e51352299c9ea8a5307160c8c1a280d519f63b865bd887096331ef435882c505923f645cc8b9f042e11ec13992c7073a34fc5238a4b145e37c424384071632312274dc0bd01ee344403088631ac7336c10388af89fa47ca42aca6b26e247cc9c440bd81ee344403080bd110a21a43b38ae902c205e410380e914ce4f545298d6307160f3c85340e9815e018439984b10e6a092435887bd0da2402c7ec87f70fea4c1c5cc8b9f055e0b4c28a80a30a7610ec6138afd116a243457a88ad11de08a424580e906160a3e2038c4884d302bc03088550e65081e5358ee1079e295a0bcc153115e469205ec0f71a2202bc03087330e6a09a40bc820703a202f43b3828f12ae358e53393d514a60e2c1e78323068a031474d818a92af02bc03087330bc6215639a804505271ef43fa856101410a3e0e8806700d2178c022919b0c9a19a4335866d04b60e748ae40a18d621ef4050885484b704d46b1900d0832479a05ec20703a201a42f1804502ba2fbc9df93c104b602f41ce828f14ce0c3c529428f8f7a09b669f9321148d02f609a8137201a035c05e82992665096e034852923ce40345688422840f2ba40ae8bef277e336c27e806d27820c4c167827f052a0a3c8e191f9185905e605780610e6a344407b82690e66178c02281f51326096c136820700ce07441098137018a49940bc8767165a299c529838b079e4d3a0bcc1d1026e05e4033875f0ec646ec2ab87e9237219a49158f531ac5081e0fa8ae915e6336c6bb87ff09fa1ecc3f4806d1aea4b3c152820706d202245658d19014e3f6469f898d14a628bc3588b2d23ca1b4c22e8d5d111d09a642385f313da26c455c8a6b0d620e2c0508269052601a40b089570ece1b44805820322e6295c20083cf19f64fbc5bdcb7d16f545ce0e8806702c227b433e85f302a6466c0c58669018a2a34232923f1921255e5f78d77061e4f0452b8de71aea4bba149ca6b15d2336c18784fd14ae01b414a8313059d09a60fa899304d230145968a570ece33bc579801f234a0a4c8c4806c81ef344405780610e661cd457b86410c760a9458680f7079a0fc41628ee1278a0e748b98956a78b01149e28272a7970e2c53353c59dc245cc7c38a6719f6294a8b9d3c51dc327b44d88ab914d6295c358838b08020c8c0b1882903f63b2c8b98fe281ef2c340308d110c762bdc3cf82a50c8202bc3998735008a4dec9cd93c506260a4c16780f704e60e744abcfd91a7e26345298a4f148e28bc61b84071aba471c1138ee081ef0184688937b15ee1e7c0ae8bef0c7602bc3998735042e00dc1768247268a158c07b8d0707fa30dc948887286271e7c4ab83130ffe1d8c2ab87e8a78b1ecc74887bd0ffe294c13f91f9879e0c8c8fc539b94d64e261878a56a6f72bdc3cf863f26a62c0a187c401079e0c8c1874b0d80c2344431d8af70f3e0a9432080af0e6a264c12d826d05921ffc3b187b30aae182c3f483c905a24b3c1b48b0d1a7e3f644c68a53149e291c51784071aba471c770cba71dc14de627a84f9095d4dc62c0929a9a2f46ac4f689b1157229ac55f8d1710d94d9e68b8d56a6a339b488d533ba4fa21b2970c82925970cec36952bb937614e4a0852af999a2b1a91fc059125724ac31b515f90de20a416f81e522bd337655c8aad157a4eb466e5091859235d2839c84f07ca29aa7bacab114ca50045284f37958e29bca008a5a9d4717542e54e878992172a725c9fd13fe50045074dbba10e26aa4cac6390b021a924b5ca8d201e2a42294d1a502a60b5617783c48343005c4b5416382c620a2030c1a105aa2b0455d806109af19346ab406183420b545608abb00c229643e392ca80c301843978d1103420b542948ac11576135c4ca8d56963722e481149958a522b0455d92810c1e32644b383fd284e476c95744d79a222c4c16a81a100c221ec26b8b050c2621a41df83bd07e2157c4ad944b26cd14a65608a7f15762bdc31d896707fa14a479b8a59132a1824339867516363c3a4cac63f23e62bdc31d83fd284e476c81283c30be2182c26985ca85ab) (ReplayFast.packedGroup 6 0x46ac35882490a9e070431680e883831ac40e08053009a0154596900b0fee1fd49838b9f173207ec169853b0ae610ec4908925116a243457a88ad11ea08a4245832706160e042028cf48d2b1ac435144d9815e018439984b11a22008c3b38ae902c213642a7c7bd0d62070459687f70fea4c1c5cc820305a63e3432c886c89b3153c03080af0e661cd4688800d00461ac425880a115d213640bccae102f1153e03080af0e663444011876715d20584258867d0a9e07063de8b2d20163f643fa8b9f040614540e0454f8cfa211c2f989ed13622cb480582d9840611940e5805912563a7a0e0c53b1c150286124861915ee1e7c61780e90141008e00680af00c21cd41248733004630bc8d582d903822ae42a78ab6838312c434a86a32356153c5cc93072356283455283910382034c01091ab1fb23f9488d90950cfe196416f93b91db11b7e1e688688d4712c468b46958962345c8d5854f141a2e7c5cc847b0d2a2a2c6f8858f12aa26b44f491ab26a20d348af46958cd23a8a16cc061004602bc617800d0e6612c439a861901d227944d48ab914162adc1c88c0d19f23a7c629882714ce3a0c0e540e9849203a20e0cfd9260e2e7c5cc81c1141a1da46298b271aae259c74f80a308ba0b6486040e9a356345c7ec9307173e03a40e0c39101a630340108ecb1fca243c22240e993fe4d9c506402382ba003468880af00c21ccc25887350492008c50583910142070454486a301d22a8c55c89a913ca1a545298323225a1adc26646a3a6e22dac2c7869514a60c8c70886cb198d1a568f991e7259e46746bb8c5e838302bc030873504921ccc2588d11001a008c50580a1077e35dc9a384fd038113361c883231b0a3f5c61c90952156331c15a8e9483832a8c53388851d9e21a48f98a528143282c1c889a913ca186457b863b054a2a8c0698c0d004216c47658e5308ca227461380430382046a011c0af00c21ccc39a82491a2200340ae80a1099a008c074c4fd01d24a6a011c023110a21a41e68d6323e61ef472593392685008e358930700460f348f98e4b10aa1ef45cc8fd92672291c52592b725a225846f886078642457a011c6b1260e2fbc6bb93c1095e158c725939b0f7a2e7c7ec839110da008c708830f0b6a297a011c545148e292c8e18961181e2dac2dc80d305a222b428d8c4f0045158e5f793c11aee21a48f38d7526a6005478a92a100661a5434b84dc89b327b44d88a0f154e295c1c880d3064620a40b183450b2616540fd820307b2223c0e588a50c5216c2266c0af00c21ccc0ae874f1a22028400683bf110a21a46b18cdb0f7a13f49e191f316ca184c26680c112e10efe0ae874f26e219a42ea93c10c263d3474386a681430034688806101421ac431d863f0c324dec7258c0f077e297c7678a4a86270e444fe4207852a33ba050cd11001a02bc0308733161a4dec10387bd014213645cc821716ca0184688937b015e1ccc0ae874f0c822bdc39a856306264eea050c061014219cc30393468143018405787330142133c2e540a1815e01843998d1126f6081c31d863f0141163630784e71afd15e60cb88728a9f35fc64a84e718dd0efe54292d30b1e0ff47088b03149d0a4e2c78e11149d02865cf80a108f6357c2c6426982b6022a074c579268d02f6947886c801b02bc0308733001a02f407482690bba4a04a21426981d202f40068ac11576355c4b3864d25023904a1340e980c202f4562800d158229b455d91ab015e1ccc39a80451a2218ec2f18cfb1aae259c52c864d07fa509c8948d4f078647cc2c0899510ba057429a937909b902f6030800d235602bc617873309621cd41248d17017a0f34074826914ce2a8c55b838b0ed21fd4436864d25221a0c2ee8e41285a10c2134c0bd1a22218c03080e9110a02f4057873504921ccc258800d185e345c8d58d110526298c534876904d2177463e8a5e8527092402291ab0962345c61b8217005e3f6467d829326ce46ac0228aa514aa0efc2ee8a8b0ca63af443980dd07fa341c73643bfa3e62e7c23d815d23561f8c05085611f5a15e43fc92d517b61854307845105f60efc09192f0852718fc14991f30ed22952074c061015e1cd41248733096200346178d17235617cc33e80e9156e1da436f40e9815e018439985e3017a1cd412484b1001a30bc68b91ab008a34444ab876914d2028467d858123e6295205ec061001a46ac0578733017a03a4436864d25221774720887681d3018405787350e6634440068c2f017a22142a78767049212c468b82690bba03a45318a6918fe297a074c0af00c21cd41248733096200346178d171a2202f4442854f0ece46ac02287f705f61b440fa8b99042e09cc1ce8373260e03a402680530d460f8c0b6936718d50a4e30c8af7054a1a8c4c889cd14d233e46b382928d4712c41498c370fea1774017809d0d45153e12484b11a2e21a430c863f15ee0a942a789e51352299c55b838b0ed23a7c62986d1039603547418b19904e16aa2a7c2490962345c0228b1913222734534876919f2153c6b3c05d0bba25cc52f4b19a35612c461b802f1fb2153c2ee86a3a6ce2a94545865319262584766887308123e322a7c29301421da42b0858d0a9e2a947838c93151502f603080af0e6a092439984b1001a30bc68b91ab0be619f405e87670d462adc36fcc530fea)) (q (ReplayFast.packedGroup 6 0x205630c918889c333d430c84e1106e20e461c85cb0b9a3c1c24a8af90a4a192c0c38183233a000c6c591730b9a040c082936907fa457a270ccf513861864390883710723e9c8ce918f000631bc022903109c215f440a84af04fa00741094cd98646336267accf50e42211430c8d17233a000c1d1839f22e533d667a8a531546299c9ea90c11c023ba267ac61919ea177c68b8ed99db246769fd8a5a9db34fec76c4d1194ba41844ff4cf58c3233d46888d17a4d62aaa688d19d149634446b68d16a33b31bc6b6918fa7f6392a637cc6f15224a546598a8099eb18648c785db0bbe33d28c7c6190006292c68885e71a2d46268e78abca2e737448afd3fb142638045374d17981e27f2637cc6f1a2d4306529929110b133d60018cf514a13ff65438a1d1fce2a2a390c00d10561c827f2c10322413b3ea1892be9c7729945288aa11d9e282267ac003142e29244fe84631c76209c2d4472795163af455247218e4233d4529800d1fca1c9c5564fe599ea2af45298721272a2ae26dace1d10dd359e8068013258533d6006882d19e91c9e39385b699eb00347f287310e4233d46358db51ace430474d8ffd1ac543068be93bf0b1536d674d91ab21822abc5588a771b6a2a1a860c96b201e4a2c5ce4cf5801a3f94398872119ea20ec61c50a79f5a500c4df900f24f5412e309860f19324c627f2c7211f834c442db8d629f5b4b5c42589be9f0f1ef45634f4d8f7a2ac2791ca5b15563b665098a6f1d6739847004e9b958e2ad45408a911d0f1ef48334e4b8b6a284a67fc5330f6133d667a8cff1569382e55a94371659372e00a92ee9acf13f431c860e99ff2a042318cfe88eb004c23a4d63a816295a67acd6319ea29da6b1c96b201e29f49478cb295e32ac45578aa118fe2a1a390caf1001a1c843968d4fa80e294a578caf1001a1c8455a86b10e56296c6a78c6b25d22a426a7caf1001a296c396800295e30034390872d15e226944f08a2314ca4d5c1c38f3e95e300343958af118d61cb46a789c91496285c95b898d1492291c2318f23070e16a477786332069353e39683db1a9e267e50e899f14bd357e358912c9a9f1ac49744cfd83da00da578caf119f9345e52e93231bf131be7e08c6f14bd34465258a4918de293a61ccc390b992bc6006872d0e56000c4e48a17131a4f5c5248f230d6246fc5784cfd801a1c8439692ac99eb2a1c93e8cb298df194c6594b0d961a33ea635c5d7170e30e62e58c9915f12c363e38a8a9617118c9594b038f8e29ea57cc60f2396185a4cac3ff1c0102be06a80ae92e3331c4ff495b949e291c7af89fc92af155c284495594d20e0451f493f8a364c72495c3cf14d523d62ad855708a2022a457c8cb039121766f087550c7a217243bd07f2372183a42ec14d0c2103060608b0b0c2e149430948558d72372a3cec503132d1d3e28189aa8e6706940d781348047008c18546a380260054825893e8d2b13f4930460794b62a448c78a448b6b303c54844cd899a2aea2c6c5250c2d158e1ed91c28a9f182481244d9960e44ba266c98b148513261c789a688eb005400b893e86a71bcc1a9882887eb516c56143bfa41a4f5c93d945b0ee233f48a68a6285b347dc01e830c85a7141423a428f81f200d212dc7c1186e0b4c3fb41798efa309c01083471ca61b342d640af819a072a050c77d18c501860c781c8801b344405780610e6612c439a8249001a27844d28ab1155a1ef40508aa102f230bc5578b5315f2355c4b390950cb20b7c44c8913088a20a41a7915e82f3003405780610e6a1ccc68880a1155a2ac43de888514ca33ec528817926f621a4457938481432ab455887bd134a278412485f30cfa02846178aaf10da2d4c57c89670a8a067c16f88b70b6a181c59b40a18142299431d8aad15621ef467d8a5104b61e7c147425b8c7605749b883bf23e6158c5f78d77095d02865588aad0c761ef402285e314ca33ec52880a10f3a2ba43cf8ae103a2466c32686690cd619b48e3825b073a28ea050c63b02ba4dc48f9856323ce2fbc6bb93c11aea108c89484ae80472474479400d804601840068ac501422b043b48abb0f7a284453682d92892163216cc9f1136a18640ecc38900ba2cb46068e9f039603a64138e828143008c55d8061158a34440508aa901d22ba43cf86410f7a1ac41478a591c22164c2ca886d0c9a325c0ec41c18d6207020ecc9f1136a193432b86590c1e184c281814d02a23c3c4ad82d103b22b5a147cb65233505e6574864102f1070659681cb0d9d03a6050806100462b1455d8d11015e1ccc4428a6d051e13241fa40a180462aec0308ac5001a3444050879f01d22a3c57481610ece19f450889f1108e17cc53686b10d9e11941c480d3181e451c91f40e98cd24a841fa8a6c8143344431d80231576018456287bd001a02bc39a873302ba4dc41df8bef1aee4f0478792cf16062964436864d15ce184c97c8a428047018405785f300461d9c07489a91572028461791ab156e1b3c3fa87f71afe32544378515126e454c85988e512d10286074800d1416018405787350e6612c46888023014207045518ae907222ae44d489e501a60084266817914a507065748161141626a44f28767108e17cc33e839101a6070441188251d65070636882d90d9d03a605780610e6a1ccc258800d00461d9c12484d90d2a) (ReplayFast.packedGroup 6 0x25ae2c785bb09123e3c76c8961115a3ea46134655a2e619547d08aac8cab18ac32a8c0b14cd195632a896a998b270c67f46558c56331432a8b72a07f366c8128f410185331687f8eef132227345b98c7d05c633145e14cf590e221b41fe87b31b7933162c790068c8f02bc1a144d9905633d44158cc50c8e15543268833061e40fc26c81530c2a36bc5b883c4a07f4a1c94f926b1aae2a92662c82b198a33d6a028a5f18162a42662c82b0c8e20cc1878b7722be20ac94d4b778a06331426c4647905620cc18786470cf236fc6cd81ad036206cc6d783cb204a18541fd8069030a030c81f4647905620cc187912519ea2ddc294864722bf4bdc8af46478c8e4a6e94d929f94ce4eb4605529ba53649f494f529ba4d6298c5918aa4a4d743fca108a6896ef210480681a124322ddc1b84cf590660c3c415912524d614a467a528b864244b267ad4170b1e33d41908a3d1472508451f45299fe61e54583919b1b5e14a2935cc2d034248645e59130a4c34984691526383aa060429452618ece3fca892c08d02b2184c30b85251b5e270c32583c9030e435c81fd03f0a120074150503f8a0a0a740434e63a71e29126fdc0ed207d21669c68a64848f09f413c82e7048d0c3e230830f14b219346fd4461861e398c2308a530d6249aa230c64d10b21934358882d08c1398e931830f1cc619ac336864d2516292c8e1882b224a32cc524512594b649845238a5b224a2f8a813c5e1204d4a2e187864d25d24aa25f1c87d0e56161c5f1527f94ca3fdc504526b905a2942933c81f1a4b349440c526395124ba45295261905a358a920cb8f06d548262d1834492a3004c00b801512a13d261c489fa9cc70c3c7a48e631056296a8fcc78f259d398e1878f490c9a398a887c2c510393d264238f4927ae46727a4c64d1dca3d225d1c5e3039e1aa2187c081174629b40408abb0d722b043588a59061e5004562430f81022acc52c878f061d2e8e040910f14b1160e2c18ba2a3cb035431685aaa39f03542d551cb8efe080c59648a38f9a228a8c3d00d230d3f9600c8fe4a37f19d498051bb8cfa000a8b3c1b322cd463e2c8920881770c9c05d518986b203b4075926282f31dfc0bc4977871225da647ce17191d387e3e58e1ea04302748104ee9880e3ba286bc15b21ad43ce04d90f2a30f21049334f7f89463dfa8c0c08d25f1414600b9050a2cf023492051098eb2442202dc29d00b5088e35e82228d47005c351485d8cda21723e4c6b90f9102ee2ca80baa16b0c8c9c5505f8b0e417a799c38f1e6537661208dd88a1f143c85a450181221402859c50f216539361668e4ca21f4ba454750c18132026c21b42238f82088c37850758f82443c3784f758f7e2b5276cc4090fa221ca767c6e9225938ee3c7912e810320ac0404c47988e295a6afcaa315722adc5f58a7899eb30bc4144c8d8b9a459c2e94c6d8bb6173464685ca98d7298c5348beb14b9311e5358401257d2fae3b48c749203240455149a39042369c2c44081905a02024cfc2851881179e2f3918093171794390c3a3108904260c181b481030204084898b0bae173455e8a5b0e42267c1ea8c6a933f29bc7c38cfa87ab21f42c383d51089262e0848abd01021c8479b8a91156a2af443e8095102a2a0204ac87d0bc221145f580948213262c55681091ee9262e084898b25910dfe194837f18d9262e08483db25ce42243b3877b27350ffe5128a0b002229e2084ccf5010221f439081090bae1734635858707ab2fac35686a50306068c0e94109810233d439083d5073e0e840848a51142e27f400883fe821333d41ea834d021226944f08a6513464d5c68b410999ea0f541d0808106e61c844c580950211262e67a83d5010217841d0837302110f560408cf506e60f5452892b7148e28bc4c583a31a32513c50b498b9496294c39089fd188e0ffe52485e101290f5667a837307aa299c51e8a8907fe0ca45878a0b0746353a1eaccf507aa299451d83ff0652267c1d1898b1445267e1b98a87161e28221eaccf51abe297c1ea8e3b0746267a71dca3514be0ffc4cc89d51a2e280a5f5c87d0b0e2fac352812920e9025643e85870d5a1a940c1907f03a6023c04680951042207c3ca87ea9abf34646af4cf581021c8467a8a5110fa21142f08a4908c6175c52585e516d627f2008c38d002133d6040872110fa21142f285d70bc238ec67a84e09c7726944f08a651412100468b4cf5821233d41c48a5f102a297267aca01102a280a084c3db0212301e52f89ff21722972084c323180e26044de810899bb0dd41bc89fe89c3294c5338cd9141502060408cdd19ea45cc71d8a5b14de39842708fc09c773f041cf83a31d9e403c71d4cdd99ba1c8404091731106211476c8a5b14de39847c38e0122be177c5094ed98e4202048b98883108a43042ef8e3b201e500c76c50c1810243048b9d27f155533760408cdca2bf4a5443650c18c563e8480793989f433d3499d44e19c020e8c509408189c22aac4d089dd149e298c20080811a2e281c77d8a391dd30dd479f4d1787123cfa040c4e115462a845318aab149e27744d08a85279a3bbc6fc926f15de43243e88665010133d655e93ad239d13862708c6f14b629bc73090df0c2531be31593fa987329748ea8a68902b1ac423190671f421b3c3d9918689c3186440a84e11a2d))) (q (q (ReplayFast.packedGroup 6 0x3e0478387e9820a4032080c7ed157a284c5378a451372101c6d883cd07c20f8c080864d1db221cc3e78c8e820317343f488430202415c66d82ef19dd4986427884d23ab0fd43b8927a9f834c6430b467f8cfe20b40ec882b1f82412e617904b14ce28f48a68abca09730bc6e7904b17c2453619083e506ea20a4904884ea09728ec5198de31a453f9693b914d181629927e0c82b061e34a6623864d0ce619d46948d1114cd34f65318bc5147134a66888a5d14ca49846164d11978a21c489883fd13ad311e2948d28963b3444532467f905a0764187839f1f0220ac61c8d29253e0c3c64680dd03b20e7c7c0882b187234a433f882d163a311a646cc39073e2d5c2e98c8d06d608c430b841b139e056c97f4c39873e3e0461c91729a532ddc89289b29a2f2ad45978a80988f2a845558a7523aa2a9261cc39f1f024a3258ecb1d14de2f8661c8a64963b43fc7af8a128cff0e7c5f0867e8a5b172c2e68c990a5909ce4d089dd14c62aac51c8a07080e345a0ecc27303b2020432693a491b30d6443393d089c30f3c7fb44cf9a7a4dfc43942ff95422a9c53a8c3b154909ce0ec830f1056220c13982ff258a133c270882d1f81133e2ed80ff074223642e784cf10890bfe1878b1d0bbe09cc0ec80810c9a0bfa58ec27300960764040864d061e236417f42739056220c18781d9010219d4339839f105a357c8288d29046a0db407f804906d20bbc17482f7259e1d9413982cb0c1a2c7246cc0ff07423f94961431f8006291a17fcc470006293c5238a4905fe27f20ecc30f03b220ac18f85db105a34a218fc1d9063e20b446c904aa09f185c8278612a097412c95348d983b220ac4168d29063e220c1878d6d23ba193446c51dd8b9a3c1c06091dc863f076441588830fc60c3c4168d291abe512418f50a795862b1c7f38a2c863f172c2e68c6d093204144bc8015052e08ec1e1831f05f1357e1cf8d5a9a5334a485391ab1abd4a3633986750b8e21045ab524b956e2224513431f858a0c7a8b9c6730cea4d727c0c4191f0142463b48c9ea097412c6e98a671432217c534504b947e50f45204dd3880e446a635ca6b18d62992621c375188533fe10686e491b333fca168cff1aae39b23f4c5cb0b9a113c296cc770c2d09ae20c841b20a10766135882d03b2211c18787e90bb645cc296941111b24a848b985cd1e0e477407e900d1ba6331430791090c25374e6f38d7517df0b2410a48d9861e176c8488cc525921734783860f0c260414884900c8fd309ac41681d9108e0c3c9468bef1ba6504441f87e90ce619d400a92bb198a4aa44bc93688fd30c3c46c8de70fd208544e1904a91b33314309860f02b2140c88489b28fd30a7446c91550ebe0da428182f70fd1374e187882d03b24a345f7884720ae056c5b3883f09524be4950830f02b62d9c82585d32496374a946c82d04d60764423830f0a5a4b4c9468cc5255233f4964c6730cea506c963c2cb042933f62e58c990c1d14b641681d917de0c3a135c1d9108e220c416830f19fa176c6b68d5b073e2fbc8b98b85053a47743398675002a08bc9ce81f325761ec4296853104d54aee967937ca3bb17347839125020d45ce82b815b16ce45cc33a92c9002545ce0ad8b670b9a2c4c8928dd39b5e33146ba900c99fb07644168847061e45cc0248bef23ba374c41f883b25764b1c14e80191bce45543af8cfd0a061fa4175827aa5774aec11884190639374e00c830f251a3314980904b0ce619d42548dd2a6030a741cf92bb046225e49ce867323354776a0892d320ae056c5b3883f10764be4123899323ba33ba97cc10325df106420d884106d92fbe423850517de331464b8615261a054c14d876505ee4b9e1e192d5859a0fea969d41120ae056c5b384a90b96173c33a900d25930a6c9678cef237f0b3458e517383b2211c416830f0bbe0e8c8df917317c24a34963ccc52553412c950c64d22b94a3614e91550ebe140c64c87e905ee4df42e54be181fe2f828dfc50517de331464b86151ec24c346b59263026217244cd853108f145ce95094108cff177c77d8e33083246fa0ecc82d03b220ac8b98ab514de2af44fa89b9158e503c5168f8711121d9c33f8a8121230c3c5f7928d053a379c8aa875f042a140c84887e8a51b176ca088c6d237e106482b4e779df603fc1d08e330ce625e489041d9905a0c3c41992a9105645cc4418ab514de2af44fa89b9158e284c7c38389038a19fc5408d5b073e39dc8ae89e30cb2195c203840315aa07646d88ff125194afe4e7836ca56700d401b836ca5530e8c4158883156a29bc55e89f513722b1c6ad8f87150245cc33fc57118ea1df43bf867ea54303e40ad85cf16ce12a294fcaad156e2af49d68c1aa537140c30a47b5955a299451187b5155d34a65588aad15422ad453b8d29155d33fe8d5887299b7056c21180131e2a0f14726912e963b1ec467f8b1c97df141466d8bef27564d147d3528d87c62bf2935d0250541100e2018301086949662b886c30ff111062438440a2bf226c613804103fa095a8acd25902653ea60a983ca861f20b4415830e8cff1fe4180867f0cb2195c56a91590d8519fe33f86889eb706f4344467f90e610ac3fc41d98fea19fc0ec4c8f838a3d6c64746558642101c1ba918889b30c043fb430f89b220cc18783ad0caa4a327d0c5050899) (ReplayFast.packedGroup 6 0xe847a9912106d2037410b882d105620cc3d888f5a08621de5858a871e8a2ab23d8cc2f23da50dc68b4609802e3bd48068c2d002a21040098f11005224141b8838707fa3cfa118c0d90e72016c43e882d0e5a124c2558095095e15fc304815b1ef22e3c3558b570c7241fc1188479063223d440f46098c26185c83f831917d914e69208906895f4034871426b80b620ac06c8b770bce09ac8a182950f2a3fcc3af87b3254230846b044ab90fa1cb44c5426b905a036466d8739002e403442084af08ee438c1b6905f07424aca02dc0d900b61934135939289270e7c7c0426b905a19b4415866b20a212ac14d826b26464c8484387b084d70f0c1e581530c12183496a8bda80b720ac416826b00b6398c75f8dd280b709ac49d80d910561ce4416826b0fc6016c4838cc1092620b4415853925ae1ed498e8b23249514e696b8e0a89270e7c9ba91810a72124ca08426b905a20ac06c826b0bce1d3c43b932105ee1ec63d882cd859a26ac88482d48e9f179c4838cc102a6479c7f292d50d1e379ca0845e780d618e48cd4363808a0e8c961426b81b220ac416836307fa09ac9df85030c722d6c4d5436381b220ac39c805b105a241c0a98d6b0bce1d3c9df85030c7241fc8f392d506c51d3e828829b1e9e0f0c74b93008bcf1784398839f26ea21141b593bf0d42179c5c7405b905620b406c805b0c9a19ac336905122ba4e4c255c4191e9e0a6c74b8baf06e20da41d08db880b720ac4168db100b64b5c8d58ae32575016e06c882b105a25fc02d84ab095a1d3c64b405ba216016c9918877264211e414d87b105960b344cd92db19de252202dccc1261a3e8402d8d511b7a1d3c74b92fea217442c9918877264211e414d87b105960b344cd8cef2745442e660930d1f42016c14e8dbd20fe1d3c74b939c92ff0364415882d0e72016c31e907f052a1d3c135897f19824b543478fe526651d3e83f82950c7a18e43a7850312fe4b543b14761a4a22c1c3b0412382460f0c1e582c522154d167318d6d1d7f3afc88d4d6da5ee2af45ce8ab484df1cac6b6826f22e6207c41082f125cf40cc9735227a10e489c21153438e5635b413791730fb2207a991c63909fa5054843842305de1d925edcbdb05a6504a867c6b90e9939de5638ea7158521de211866d02b2433c73b8876a6434b3c9a9842320fe19b48cd523ba476291298ed38d14cd382e7058abc9ba7374c537523b94de101c91d44938af6124c689936aa61b19b46b05301998202447f2808925ff4b6497cc98f1f533ea434743ffa5461f1c1ff52f3a5e62aba969d2a710de505c833942ca593299c50c8a6910be28c2821ca7914e22c0c8214dc99bc639b42038dc8a3bb47742f286a4991b323452e52bf8c9a19ac336921912a232cc62f52bb94ce297c52e906714c94ace4a78f1108ea00444a852a986360aec16283c2a23315fc6d386a520fe393488c52a1a70230b294fc2cb04254a5e83f855ea51b4b544b25265811a02441788e9707960f0c13b81530d1d48ee9ac8a90a44f0ba440f51dd8d563de430951a596260a5c146855f011145ce6169219226232844a75123852a37843b150e3873e2d5c4e7836aa097163c51a474f87fa2d6c3a7497fa0fe081c6a88fa092f70c844bd405b9626183c9df919b1f42005402d8d750592379a4a4c97d003e2524878897e9fcb141464b907f1c9a0d8a75fd42d2862101c75f4fa1a822141464b863908f226ac4cd88f50959216642c8a669d7f403c5324e9ba24e10c273bd353052a39341e44e639cc628f26d8ce9b157935866948159198250a40434d29811a023c7d0473982b2106c812907f0e711ed696b87b5156134460479124988f21049134c1b81a60d225f0c2f50ec924064d689e915fd0de64d289e115fd0c7e01c80350ba50c3e1bc8cc681b30364040864d1b8a20ac06c830f258a0c7c87f93d883b303fc1d081d8861f0c3c06c80810cea19cc326839f120208d45b88368920310849f44529862e08d413d41d9a57e38ca06cc1d9061e20ac60d80d90c9a515c33a86730c9a34a46888c4719ea25fa06ccc1b105620b41878be10bb603640ec85291b9e35844804c1b905620b40ec8be1061e176c06c8db11cee1934943926124de0f944248a691836299273bc82d1056176c6368f07224a25e4a0d8993224608526d8ccdb22e614a26b0c62b1fc90b5616a83c89a53141498687d921c5311e5b8905697c30764187882b105a2f84694904a97c320ac41680d903b20c3c73b867f188e2f84416882b0cfe0f949304c4790560c3c62386730cea336c8b9930d002a004c41f92b299b710644eb4be197c2299a647c821102e0bac18d4c8d94f22c0c5e88a328cff284c55a8a2d00222a02080cab51502118c94b40d9861e076433f81011056210c647864d0ce619d406c8273191a48ec55e40d98bb60e8c0228d67062e498c75f8d61026e0bb407c926501b1323e41585db23ba3c1c2e585cd0746449424a80f9201a2e1418b822f1d7d323687f887394ce355c5344101861e076433f85db096220ac421887304e614a432686730cea040487f8c2d18732dc44eb4101942629bc5228101080e0a749418db1160e0f348d245298a523c1c2e69125201921ce41585db0746011443985291e0e44946b34873808a19cc33a8d6713ae0c5c4e78ebe9087176c1cf8c39191a)) (q (ReplayFast.packedGroup 6 0x18240ad8b13138636bc83842c19b4a140c662860e84e71634674426f9056016c3f1870f0e3a09bc139801d00b64494a20821500d6270c643427380b61f8c387871d04de20ac02d9125002a5104963895884df20ac02d87e30e361c3c16687ab02d61d3c38e804b04220b040ac815302b60ef46b59317139e0754a1a841926621c2c41d883d0abe11ec91a81370c3209cc13785388583016c0b587e3059a1d3c41586170c2614944e18daf0a1241c4227852b05810b3602d871b0e1e20ac0b5884302b2056c1e082cd192e3314579484380b61c6c387882b02d6185c30985250a0a331432592cf030e435c04382cd863e0b323f1c82b02d6016c3dacd110f63048c4e78b210e051ebe0c382d521ad1d3e17b87e68a570bcc385416b80b605ac38a874f17ba14aa3a7c16b1056330402d87150a56023c04887db012a2fa438084a1011608cc0f88d650796054c38a92a925aa34ca39ccaab152229bc5e58a448a57016c38a852b17fa2b6c00a452b9056330402d87150e9e00dc3b08739089e113430b87dd02a61c0c32582e70a6614ac40d4037806e00e438347618c1e184c0ac8123089e00e23a7ccc1095e1f5458389af02a62d5239cc82b1386016c38a87070e021f7474b82a102b236bc1e3460b89364732304c05b286a3e9c2a7c4a115b1124e5388a7514fa31fc53d416b80b620b40b58493105633046628fa70a9e023c2528da50b96174c30485df020e20ec644454f80b605ac4158cc1105a3e9c2498cc50a9e18248928daf200a4c5a304c9c3286a48d422885250c96365c4ba454f998235844ac84d3802e005418f44939626183c3098493094a153c2ab931919160c7a249cb130c2620ac0a9815909264c5c8d283c30d1e510491a85cb10761182249c61302a605643078b13192e13f418f91e707ff1a3ca20416b87fe0244047882d00b605ac38d849b17d21544249882b1982134c00e8b2517ee4732269cfa709a9124e1ff805b02d61c6c080860e82d70ffc416805b1056124c30c816b1f59124e415849282d736940b58cc4892720b402d83ff0926134a29cc53917a231aa2a7c091011e344c3074539946a28e43298dcc8a5b0c8451d449396261f7c64b8dbd01150ffe416805b1056330489284930e360ffc6628daf095e0f0c98b8461052e41a21ffc05b09261c6c48381531056449466083ff262e11848d2849700720f0c34790ac892720ac416852d0c3233142498fac8a5b20ac41683ff09a74b5c93789be895f33046b08959002e005401c83a489273304416805b1ac2256400b82cc88c31c1c38082f50fcd0ffe660882d00b6358464b82cd0e360e9401c83d59b7a1f8400a43a5a462376a166c4a71bb61f844a881a124323bd423a862b19a50b063f390dc84df09bc5468ab119a629f2137c7b714f633c4557426b8e0608f40f8926d23bd08be543927d1f05048e3838e970e0104062ab85530e010256381855b0e0d020666e8f4880b70364419805b08c219a4040405b81b2016c33485d70b9a20b404a81010e560f52080c05b01b2175c33480951e0e1734135900d0202456c24a882d1056048c1fe90872236179c8a182cd26a5048e73186690b9a09ac8068cc10e9e0c7c3f18c2f052e048c11787b51b9e453498e426b82b206bc4834101905631b4421810512f2506c4c792f90785025602d80d90cd2456c23d85d70b9a20b44158cfd1932186431c863d20fe185c2698159012a14b413584ab0ec2040442783e5259109ae30b8159268a36ec3a7409581b2016c334915b1932185c0ac85d719fa41fc269863d0c3211ec2e6882d10563bec0e9809510fa1d843568c2f0afe26cc20c83c3079a213c55e92f70ddd025606c805b0cd2456c64c861702b2175c67e907f012a0ff4590899722350256415866922b632642eb8cfd20fe134c30c847b105a0f0c3a783cd25ae21446b6405b905a20ac06c805b10fa0254335866d04d60b042f0872b0b0e21148b1922704de0e9409490270a9e41fa137c72b244e4d0c13742c184d6036404a864d00b64afc61c945684d7036404a866b00b621f413585e10e56161c422920722c509ae06c80950cd619b4118864d00b64afc66d8419105620b49278c6510da09ac1b983a107fe4bca135c36b01ba21da118c493095d025602d882d10560364135809504620b0408092a7191a4b2423192d32072515c6e3886b19510b0611880d9105a016c04a882b04d621f439684ab009214e41fe86090c7a41fc18c886f0f66206416592d5058209dc1e4815924b51826255872d10fa184c0ac8f790846496c354831722ed14e6255872d10fa20b4415890702b2054c7bc853922e615fc8ee86ad20fe20fc18c827d0596369a29cc31724ca20646bd928d0f5d08c606c882d00b60254135887d046214e42bf860b07fa18243d886190e711ec62bf809110fa183c8be855724411ce64378c0b25fa49da33fcb0314f11826416882b106619fc30485e52209182e06c805b105a025429c823101224aa439c836b106620ac135857f10fa477430c86090c16241a39cc87d107a20fc88c460b81ba2e3c1d08369042e23d2304d1ed1502334c54840958e56025229cc82b105a036439c82310c121064660890700b621f425687b10a723de45c7883f0d5a1aa41b885850c1608ec23c8451006d1ec6118882b04d6036439c86090832) (ReplayFast.packedGroup 6 0x5ac108801d17fa005433681590366366ca148daf0a723202108c05b0216057438a816b105608443ea8e69057e497c0a9826b0cda12ba137ca6f080e2912135c7b10596477a108c05b02160574108808d0599084638a816b10561ec410880370026081c5d742118e2a05ac3d8801b002e0b3c3ee820704d221f441692e7103105ae2ac855d0e010576415816b0216193402d815d105a084441e826b02b206cc8bd9429287509ae02d810b02d6057441682110e3a193400a9441052e179c5f783c312f250ea108c211011a05640d994290fce09aa108c7b1002a510414b85e71f5208420aec05b02d6042c137871d0e1e153c29585e70b16056423c80870a0a3d84662875d02ba1be44cd458b8026005c2c5452b8a9e016c137870f02161eac0ae916700b61c6c38e804b02d6042c33c93170a56171491a85c902b6030c41e926305aa061409a80da8a5714ac02d454f80b609bc387871d02d6042c2a7858d0bcf25643f0829b0eca18348df82d48b1b19b481d80130b1730b459a8ef51e22007c3d986a3193d153e085866d00b609bc0b5864d262e153c37e943b107a10641b4455f880e3a9a2a7c26f00b61c3c3d5815d0a5705ac08589e70a562ebc81483ca8a571d3c29542cf8cf248d4091426f84de05ac085805b059e153c33c81230f62415c91a454f859e09bc02d810b02b212be0d98479006e14147b08daf078911e60d881b3207d0ffe425884f0ef64b7a167c26f02d6042c02d8461059e02346df82070f622ebc91a42cf80b605ac0859317059b05640d982c7a4d60f2a137c05b02d6042c33681230f620b1c13782cb8fc20a6c3b28baf0a0a00e2163c66d20760b06009803684df016c0b5810b0cda1ec43349317040e2ebc1379409138e4dda137c10b0c9a50ea134c2eb05ce1c0a103c2ed05e21c0a0b5c82b00b6042c2ae85591c464bb4048808f02d60b0411f842304dd05ae02d810b0ab2157471187010aaa19ac048808f107605ac6d289ab198a14c478a854f25e105ae339866b0122023c3d5815d0a9e366478a89c31b5e0a84677410b82d6016c103810b0e2a21f43ed857f0202207c40b82c704d109be6b283cd25ae2134165410b840e05ac1ff810b0c1e152c8be410b840e016c1ff871d02d620ac085882d059e186483f8291059a07cc5f783c307fa09ba166c23f05990ffe02d816b040e042c41682cf10560254080823f0c1e18641664363894a456a166d2d710960b2a085c05b040e05ac167882b02161c3c3d5815d0a9e50d402d870f1056330458983fd0c3209be96b82cc821705ac415805b040e0b3c0478833012a040430786170c3218e40ad808b04e6128422887010aa2042c416929d04dd042e30c8239021608e441684790bc2138c1b183ff24760f9496f8a5f14d2113651886b325150ffe11c8045109e48ea167c5030fbe1e74134d07f0c1d081e0b5805b040e1c541678269003a2ff400a83d582b2413a134c16b00b6081c38a82cf04d200dc94b83d5095e113422783fe895f1c54046828d0f620f0a1ffc3d500b6081c38a870102461ecc0ac8c2107890f5602d82070e2a05ac16782690ec200dc94b887d058a393440c87b30fba005c0ac8c21120d0b3e3ea9143057f0a543ca875e842307b40f787030e9e0f0a103c211003a05ac415820700b620b496b904f02b20054a208297057e1c7438d821500d60b242c583c322fa0ff430c82cd909639da15fc01d209e056400a829710561ec41e1801d0a72142430786170c7a05641ff421182d6081c02d8269042209ce91a915a8423084415f805b0e361c74025820702d620d441d883d23a209cc1668d6b22b23de2166c90705aa069498b427384e60b3c48342cb8596291215fc05b0e3605ac41585390b160f341038833106a20ec41e917d23a2186483f82bf059a09cc1e582cf86d250240ac884084e71d3c20c81a516690846103816b1056016c2308269246a00e43b0844f092e186483f844d011a1ec4108882d02d620ac83f828d0c7a18641e1805b0e061ecc34782cf04e60dc41b483a123610b3e175926504ea0e8c0244211851a20cc1738241046e20b43d58211059e0f34166c84f13c60b2e53784071ced09ce96b886f28623ff43fb92dd19a629ec7f38a1a84df429c8f6420782d6016c103826f0e3620ac1399143106a20ec8e881a5002a5104165895884e735841ea426f840e0a740b5882b00b6450c033827307fa1ec40ac826f079109ce6b084af05965102103c05b04e61c6c387871d02d620ac2f391430b160b342af8b13040e004c72689588abf157c3d987e11dea30b400b8f110d46327c00f455f935e14144d542cda286019c415808d1a524c3404390d7034a036c41a85e50d5909ce0b5882b00b6179c8a182730f62330425780370f36141400b87e1135509ce0b5882b2286019c14a8d29261a021c1fe820704df2d6c576426982b609cc589416b80b609bc38a816b04d22ff4166808f012a08fc211453980d236b21faca631f2628e2134c05b04de1c5416687db02021c0430b84a104d10b36137882b02d6016c38a87b48583140c29c426f82d620ac166826f07fa016c160882d0abe1c6c7d694031d4e0fd22afcfa71fea016c04a81010466183c30c860b1f5914e63ef8b2887830a441e442c180b620b416042cd80b605ac137882b0122023c211882d0582)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa448280371e1e30b400f8ef512a70e2c79f459f87fa101c85840e3837e029200fd00d002e0054420801301c625f462680150026005c2cf801f007221045ad870b16a2317a2cfc0e3201a005c00a884100263f945ad8fe1034200dc7878c2d1fd2317c4b389530f220e2c7fe89db213e2e12071cfe1034200dc7878c2d002e0054009890500520e042038bd318be259c4a98ff518d61e441908f93189221bc3d987cf0dd61bb47fe89db01c6427c86a83530b3e38227fec87b0c7600344348819079a447a7fad0f118592f4e59a8bd318593fa600a8017002600e4420871916b61c127f0cfe1185a005c00a8013201a21045e288711fcb31344be4fe18c9a194c6b3c4d324312e1690c883d90e220ee32684d288eb363c74e8d930d0d0e962c3872f09c50b066108370806f00540098017074a0b044158037105a5042160c2c1107a0e9400b8015002600cc415882d20a2359c38d871d25650b0641d8017002a004c01b82c12432005400b8013074a007c62f805b1c16276a160cb8510762e142eb81a10bb62544160805b13b6164430d8c9d08e92e1600b8b84874b005c00a8013074a44c4616890500523ba485e4c478e2a39a21d2c015002e004c623839f1fc2253c0698c2d071200e401983a524323f9402d8fe91f5a176c33b85ca9fd33c444a88d0b08e93f9600a8017002600e442087150e0d0e9600a801700263f844a780391fca1c541d24fe5802a005c009805b13b6303c31090bc9f5b17847d64fe18742311a7d6c72b20552e160098015170911d641684748583005400b82c09f53019c14a87fe9f4f1e6c8d146bf8b321afc414431f802e0054009887116e6193418f92189b9f373c5554b838baa2e0a6f3c1890c9103e69338de7244100d607e80f902ba00d2692cbf504d21f746924fa18b9206c40914f498bb63d0624e871b0b9605ac09181b10b9d034606885aa9e2b193c6614f05a3921c1a77dcbd91dba03f49114ebf904e0e441a24e97959a128c11c8713012a2b6c8da8037083e46cc3f44e77a2c6023c6f4859d8d4a1ab40c181d281c70c844148c4906ae167c2ce80e29cc7164476f884b0b520ae40b7851d184e016448589431cee3a5c19c8e63198a20a274bc007015a41ec2334e778b2216a422a8e638b52147474f86c115e9388e00380ab231e352c2a084ee9c1719746664dfb8f7a3fa26f3c58900d60c6a4e1c3d31385378e3278a9e9bb74d5c23193ec9ba747848064d6f9ade335a6e8c44b20c9373e5378a451af22a7a6e6cbc5146936662c78a848a9b0f241e181ab210d129e253854d012236626e5cdd126fd371e5288a5b18ba29526dfcde3148936ee54a8a9f0ee22a626b4cd69150536e662d85ad1b632a042318ab49b5b16146474da5946e101c5304d998fb648826cbc62114dd2fd61348bf49af719c48704d6d9bca4ecc1a24d65a04a3d041e24d6194ae29445cf8a529a67298c51c8407188534b683182818efa0a02694c2391679345e23f848315ad344e21d848a9a23402454f861b155533be720836d06d619c433789ce99d30c845954cdb905240541a5832715ea0f8c6134cc5a0c61afc3c446c1a02a0c943c486c110510b3e38e82ce9983113c654c1010a112f866528be091bb2264489858f194616ec46e80070919323624b846b09bd321e2c8858f1505031e1c88327018e0d1a2a8c5510aba1ab2640c31b05ca0ba41e14c738b9a03f42694c6d839616b261ec05b00192eee0c8818f06b12c3e0de8bbb187926de51889ff06522c3a3cac795136e2062635c0171b95319684e87f51873147428f8c9a97fb42742b94bed8eee1de44524953802e004c00a895297b72dbc69687f4979f1e0485b4bafa042339a10ec309043a3c1421a4b77979e0d5a5abcd6b02612c9622784a6961f2c3c52f47a58f4a206a306c3bf0c192c8e38687009617299c53c910314492c0e22985b089a7004c26946478c8e16a2579c14303ba0ee2328c1f104850af60a183b885430af4150448989121942576c3070ede1fda56ecfd90fee1fd484e86c28e7f1cfc8964adb8472491a328c6511f052666018802d2116266256cc23301292b4e53f84631565279e56e8aa093c7297461d8a64938f044c3618afd07a210ba4e1c3d115f926fe1848ad2936700b446e49af8e3a11e24bfc62b0b1e34e46488f8319463f1c34286870a7625fa4cdc58f10521af47c18dfb1945265e50b904920b525fe0c7810f1b2525d67088a46929329248248fe092773f9c53246f9846e46da240c571090231cc37c8688920f1acc708458b8e3e162a47aca7d18062ac2406c80d05ca1d7a43bc11913791ed63da861690a3011413b4843873a01142944835808a458a3f1cb49156909d61d482748f6b154c227904e8f572b1c1ed8a568d471a8c529479d8a361454342476195861acc55a474f992e183c30984fd029a2c1c9c1470f955a29dc5c58a868df306f436146a387b62af20abc157209d19e690692e31569183652d8f3914dd182e5608ab30ee22b22304c3e50689179e24b84da8b1b2be4284904f00d246b22c5c2370e09153e0e184308a57071450444af82d6040430b44798fc2452a167c239073e3b1c6a142cd8202113c09142cb8e3a08e41cf91b70e0e2c846a142978fc21d92135c2410e09084604682c682bb2ff400a410b8216016c0ae87151056) (q (ReplayFast.packedGroup 6 0x55c37c8b970216016c38e801b04b2004c05f882b095e04e411b40bf8e3a0e8c2f2898b0cd60404257860f15f202fc350813084b3006c1d1805b0e3a023c12c85e50956073c33684610f6a06a45ab42598036084c085882b1b8a0efc94a42379b9618320abc7b302ad084e2ef80fd228907ce07d8b6282af016c16780c1821609b2040d0511725006e165805b0102084c00d8f77242219d4354401b80b6020416782cb0e3a030418b801b018201240ab826705960c5c08583190546084c0f940c18092084c02d808105961c7413d80c1003a2b640ae8675021620fc2c685cc8183016c7e085d70cd22e1c06082728427016c04082cf05961c7411982370035055e02d8081059e0b2c38e8317042609e4119801b80b6042c415801b17ba48d46b385d702ad084e085805b059e372c12c8b5b236d020602d871d021620ac303804901020e7c11c8fff1802389416182128103372c1b18d190fce02044db80d31ad926de4c089bd1e7d1f9e5188cdd136d181e41582cb00b61c7408581570bc221f42c38845059e1f9c381825d103d0d8e3b0860681830d8c0604fc19056042c0abc3bf1e45006e00c801b002648740b58156803719d400d415782023f0200dc01b011e055a165c10b059620ac8858ac3158e4dcc753510b82160b2c136882b25ae2b8c74547e78f6609b2165c05b0e3a0b2c5cb808f011a1f9a866ca71150e2a1454590cd151926de4db8a46a213128c3804d2d819a34b2882d009181543e64fe8a49142e0044528485990b229ba871c78320b143866068a12932b29bc5098a451556265452d50dd82960f2a86bcaa1154a1da455350bd84662cf285bca4d1cae27f2858ca6f18de298a177c2ef1eb22c9414b49f99fda27e2856c11f06dd429e2c88a94a0f7023c04687eaa0e30c8c50b506b94c2100452650698186021a832c9ff1432004452e5057881a4c0a74cce99152941462ed871b093a3ddc827c55d1acd410e4e4898d00fd24762a0828711d6247403f86610a1d40fe5138771144540e62f186aea0571af441481e50de540a653e8a7b27da3a9a782cf050e012c0e58184dea0430b0c18d44c3898649a2806c5590362004a802c39d246d389600e8e24900b23b40524803900a200c35781a70d493ff63eb87d900253d868dc8f609d77451c1a3802106960c9c1f1904499b7229475d904482f30e1c10086b111121b4c8a383470a3a11744138cda818f034c1c8877f018e16b45a0882702f1031e069839100421b34063834b02e641127fac1a503460dc2707c7bf1c1e1fd27f4c6b10d6e08aa00fc08f003d3f965718a6088b7312c22d8afc9b571f7c6d545278ebe1d9429385069f8b0f948354fa1883243e278fc08f01221082788c33b0b5d3c3e53e8d1d15613bd61fe8d4288470f241e181ab08450c3e190830e9627325c58980869dc34abc55e4d659ad63592767c29d079138f635d8e3c9c7f128c71bc5cb0cde359e2e78fa10b9534160d186a698d71c4462fc16b024531363ef87e1002530b654f865d15212f4e38180950fcd1e4e2e985cd093a17c2045c1b31a0902263db8ac4810f021c0458089002514863ea8793103614843ae414d829a185259ac7930b0a205a0bcc17302f12c8611c87191ef91aa63ee87db002517b635586a90b0e17b24bece370ba51b6e79286db15a9254624d8dd690a3145c67345bd8b7a16ec077807b091909d64288274929f292c1948a34926b1ecc5bb43a58bc601141d2490583da090a47ccc4b1d9610ec2d641d7808a390407f8cb7034e075a41dcadb1d2e08e45668b21035e0db22cfc86d05c621c21c9c96f14690d763f8843680731ac4595403394c23f1450f401f8122108a00bca770ed229ea009c0131082005400b900d003e317c616803900650c7e31981a18eee212a01cc7b3166900de1a3834302de0ae447c40338b3e21ba00fc017002a004c806884106ba25f4626801e80531e742d4401f90e221bc01c883b24323b3c37380370026005400b8b5110e221bc5be831f007220ec90c909f126a00343e889050052199456a81a118d600cc00f89510b0e458c2f1912d2116253c35e86bb01c2312a00fc0371e1e007c7888c2d10de1f445be8017002a004c014890510e22d4418f883b2432199445388cf115a20f41ca909b1f9e07246138303086900e6438864d1ace005400b8013006e007c788886f07261bb4413882506ba0c7c0d087d10f662d446358b7d10e2259c3738039120a00cc014909f0cca422c49a8ad5114e02cc00688e5117e13cc077883d12a2161c26f922108a621ec64d84491dea18cc278483d807a2ec21c9c825003e3c443798017002600545be8871120a00a441e9219090e199403b435d806e3c3c00f8f11185a0e5400a8017002600e44828029201a088420391ef06ba31e44128827065a2f145e9886f0de619342dc819d0fa2486456a88a70ba2312c45f847f087603c44a885d5034216a41c983031cc924e61108bd28ac700dc78784b3003e3c441c78017002a004c48280291272158c7148f1f1dc221ba5e9cba90f9e151437a4077904a0c94193888f09e601dc458438384420e0c378882506b60d5c0cd86bb0dea3e941aa80e701d637d457a8e3f1f31007e6168017002a004c80688410b3e007a5c2c51f22e2309a2cbc5970cba37dc2dd844309dd007e00b80150026) (ReplayFast.packedGroup 6 0x20bc52889c9131a291c052834114963b0c1ce89fd217225da1a0ca4f105e29441a084630b5240b430c861b13fa29341ce80ff23b60db478f8b3a8683291c1248a4f13922634524897713fa075e1ce85dd03ad02964138e8312f24adc2ca8827049227244c6820303f6072c7658e5311de309c31485b106824b4405291db07fa43cc217402794b6293c4178a51145e27244c6802712fe16f441188270b2a25e40fd8e53148e3a0c0e582810d9d25fe415883f94b217be1c58a468b7b296c4178a5123ca285c2de85ef064e033483c45ef9392296c4178a5123ca37fc2de8203184e07ec3f6898d20c62bd482285a925ea1b3c81686190c361d9c4fe8a4d073a35dc2f78a5316c6350c07d92cf238517be3de8b990882085c2f78a4a8b7b296c4178a51139226342de86d10da60a0422e8933107e2bd2499c327019a0d1a41fca5b105e405452845bd905e29444e4898d104a1ac41a38cc714a603344fe823920c60e7414083691d263b1c38f8a48804f20bc528882b14b228bc4e4898d04020e3c455897923ca217441f8a4b004e194c75e80cd0b7a39bc84a8b730b3e24ca2dec8ab071e08048368b2f0da61dfc140845d19b622cc48685bc92f3208c4138162907f0e3c52882010fda27244c691e510ba27f441f8a491d26342c6968b2e90bb0e3c1008cc7181a2094063906c907f03fc2ee8ec10b9e11ec6b0421994b60c844158a59071e0924417904914a227244c6883f11560d1c187816f019a08643688e731d261adc429d063208a0ac48af421994b609244179049105629641c78321068e033441f816f14a222ac4e4898d006e1dfc140899720c6086482286d2907f20bc824896c88b739bc36886cf03f6116a1bec5d51c6d08761be821c90773a145bd43bf908e0efa406c37517911f9e3588e0e8f5f20cc71442eb803a3742108c3891f89057e175880c829f05541084087829e021a0a4c149010d05560aa80868207040c04340d781ae021a0adc15b010d029e0538086803300640af41078032041a3d5ca2d24262a023cdca051dbe284a3cccd9714c11e5e2c88f548eb3164430f85150b511a8e0228ad089ab32bc54144a99bc63b8223cc86d27de4c52236c621181d0f7606280dd02650d565558a6f038a284a15ac65d146a0a662038a5e852f3e1c43740c38c56303200ac0150f2e1e3c14b80c30f361e6414c8aab262241f415a8acd172e11e42ad8fe11e4608e41ce883b15222dcc1fe9004856b296c9b98a4506f621bc6f587b3042e491a14cc797002a1d9c06192b8852f1e5c3c7801501861d9c14b8abd275a1a8c42942979e6e1d9c11e4151a0fe3d8200ac151002a1e5c3c780c31bc205843b38297005e0a6415a8a9113aa2a2452587bd10da2dbc5e78fb51b690ad63b3878f0f2e37840b080c3002a054414b802f053219f42c7802f16860ad45298abd13ca3f5c5e78fb51c8a387469a42b58b1e2d0c01787bd16a233347ec8c650fea1fdc0cf82df115a22c44908c27168e15cc1828355090a40ac114429993da2b1c55c8a57151a3bbc42683dd1096460c3198299184d0a5e3cb878f01861d9c14b8ac70f56213214cce1d1a6a22b214bc297002a1e5c55e80c30ece1a8c42642978f2e030c6f081610ece0a5c4e48a5b0f7a21b44268bcf0fee1bd443782b122a6404a14bc7bd10de1d9c3c787970be619f414b8de102c2103c3de886d0fea02745e78fb520261bd214bc9b913ea3e1c3fa886d16de1bd44378fd7082222dc456909d090a3f2211ed3f710990546416879b20fe37843cc87970f1e19a49df861302ee21fc8d7414d8b9a174c2ea84a8802b05340a885030eaa0a5c00a823d0db21c0a14bc1510f3646e20a8c14d00321e6c83f80c327e2054414b8765194a0a64047866b205d0a6600e91fa852f05343ef885d0029054614c8296829b1e6c83f814d010e325c81d8505052e1b64103414d8f3641fc0618de102a2184c9df86150c9a19a4336875500261b64091915108f605320c4cf83152105367c18a3519da292a061c82d08da030c6f081530f3641fc30a864d0299030e236864d10e237840a983fd17022e94061414d8eb22dc41e540c38f2e1e3c2368de1158e2aac56489f5137219340b0814d018629141bd9169031229bc20383e1238e2e9c7328b0f15a9062619086870d0a2eec2b48f8d07c20ad41878d928187054c0a683cd1d9e1934061414d8c9a054c3d78189148a030e0a68b6725362a4430c81871946326c66180dd08a62a0406184d4831327d44dc81610fce29ba0a6c1531f42004c6cd841b03120f2c3ac814c8fcf0e2c203832113d645a47c98ba7086243f40ed81bd1d291ebea14829d245606cc3b28a6f0aaa25e44e792d9148a07d44f5446d9bc2054c2368ecf0312184a236cde102a62d543cd8797162611b40438e4d0f5d11b658985030c2e05f40ad806d08da021a3dac58f16851be631983e5206a22b42f588c9170a07222f3c46b0bcd1a862ea8bde8c1b243424646078b3e25fa257c0ff19dd11861be8f3e86c7393c53582cb07ca016c76f8a9a859729ac4f689b110562b1c6568a9b02164f7c1678ee914810a8e729882884e71c6c5ad8b9284cf0e842ef8e41159e09cc4dd826684e7177c56784a51c8206cc0ec4267a46a172420f425983661ec211bc6a90e09055e66e89fb071228c205fc05b0e3a))) (q (q (ReplayFast.packedGroup 6 0x47041b54025804e262c52c89c9131a27f418992d1004a2e1239ac98b14b228bc68c93a08dc3262c52c8b410b5a27f441392b722520d141bd8a2e804f009c528882f0966296a013c98b14b200dc52484630e6a1b84013473581aa0dec1908fcb0b611b864c580371492118c06a8a59145e16b42d88591256e05cc5268ebf17490fb61bd832121a90e163e78b4a86fb0fb46c1884e84eb1f5411dcf7d0f2a329210cc40712a5024e50b8b21145d00de049823b006e294c38b8a570e3e285c3888a51131629644e4898d20920e3c4188979108e217410c89fd1d8228ba049c23b006e294c38b8a570e3e285c388898b149620c44238219111900de01b8a1704761cbc52b872913161b9c0068a4d1c1635843de8d63149611ec4368a5b0c9a3a8c1c24037931608ec373800d149a29641c782750e463d9401b8b6700ef198461140378476262c52c838f04ea1c8c52888890d62092482486d30a3a1b9c0068a4d1eca024c4e4898d06fa00dc4138325064e11744478077123219846ab887109de37da1bec98b047609d4391893484eb08ec4c582490dce003452687350dc2291a11dc27514b608ec525837d14a620bc52886b1256e32fc44642759316211c418827506fa294c11d867d1496291c4c58a5907162cea13ac23b14960df45298a4f004e0d34329859f133508ee11d8a4704ea20bc52d93d7181509d61be8a530476009c1a68dcb148e293c2588a5104ea17744fe898b14b20d344e4898d1a324d044bb4275931629641be8a530476009c5238a4f14a230fc52a8d79149a0d346e58cdd17a21ecc3e787bd14ae33bc3c88d190ebe44bc7c98c492682264c10b80dd142e09d42e682e512fd33be4e4898d14b643246538d8715f108ee4c58a590baa08ec1a68dcb1b8a19342e680dd189108ee11d8a2e926b211c418423b8baa0df449a8a570b0e0df4523823b0c9a19a433885e9149a3ff4370898b15bf20c46a491a68dc320bc6568a5a847717541be8a531e0e172c2e6847b092a041408191c304762d4c52a93c91ffa07d49c387670dc22cb452849359316291c5298a590fda1ef4436864d0b96390423d89fd1ac21bbc41788251b46296a1c2c027069a293c4c58a5913922634423882f1a3229441bd86b10b22186c2d485ab1d3e2cdc23280d5015e07048f188a9208a391c475822504460a2c0f5437d926a0df45c9849d209e2b7a1bec93506fa2e4c24e8707042e1ecc2ee8027131629644fe838510da19343c980dd18a90df624e837c99bb262c1bd8a5899b732442d48e9f208d24d666d834d1a32262c52c8a4707020d346e5893504d9336e5258cdb14b622364178a51004e262c52c89c9131a291c04a888d10f6295a446c58f0716223266dca4b148e009c4c58a5907164a143da8ad119b62bbc33e89c9131a102470183e7109a1be44274cdb9392263479f4c97833621c2632c3fd1d2d07b60f6820e97cb19647ad4bdf893a4e425e4d0c90ca63edc56888ac9317291c4e4898d1056262c7748a5a974f07ec4bc9014933727245178d1913352e9689489fc96ab15245aa4b7b8ae231d43fd8b6f16ab0b5c45641ff8efe07fc749407b8b2218042ff8e23028201ec2774b0f8c6a03424cbc19b0cca328a2b1c2a51f46295471d81510ac502564c58a59004e19f44e4898d148e0e2c04a882f14b60f944268c0b0c6a1ed458789528b7b2bbc18f8c271c064364437409594a22d545298a2f13162964523899707161fb42d980270b7a08e45908719196a018c3838a55012a470c3d9847b0d663fd45bd92b710623e0c896864d0cba0cec52685ad10de18ec6ed8ba30bd92dee5288a550d6629447c18b2f1062193432e8a49149a161c7ea45bd94a2291c2d989c9131a285c8248b7b27ee0f841f192b7126640542de9045217e16a25bdc34b203a41b4369851d01aa169c60585bc96ab262c52c8a470716009c33e8b55167629443588df115a22d9a59dc82f16752d9e12489c9131a294482486b1264a22243698ad50a3a05e4499845d01aa475a5abd23d15f120160b6880496ab262c52c8a470716009c33e858f167620bc52886b1167e1ac4568901510520c9c66489c9208637d446f822917352cee4e4898d14b6302c4a98ae315de3bbc587cad108121be257cd0d32831265e4c58a4714b2295c1c585b3256e27244c6899714b620bc528888d95b21ed480a89bb15a22b5444680550efa119422d80cd0b592b663bf83e10406407a568c40b1a6926ee3e289b7881221ba446cafd1d064c14193888c932f27244c68fb3179e1ed481a498b932e26dc4c58a46936f28bc4158a5b0c42293402d82cf0c32009c43e8715136e0e842f28844936f1c5443e882d008e43e47d685e10b0e409c24d86a517ea069c8e14997905646724c5c82b14b620b45288ae514ad19de1d082670bbe03fc719805b0b9e39042ac81b30ced172632685c917c925fe33a91c290a719648938686804f029401345ef9cc6316a052cc6f149d009e5278a2f14b620bc4158a5114b2009c0528a1720920e3c4bc8dff23ca16f61c78933139226341a084630b7a034c2f786d10d6e214c80e45ef88ba118c4998979139226342f79015208917be15c82b3068600948af45bd871e3ccc1a3834b208a209415c906c86830e3c73986d324f2391c15c9018814b296c4158a590bde296c4158a4f0492) (ReplayFast.packedGroup 6 0x1c0a33cc3fd04d60b4412084190e06136e6d98719108e1b04a12826b194e158c5be88490a3e3a6c42e442d9dca262a1b3c3670e150f1e13583c7101210b42e98f59099719bc3388012885b36cc13583f9207e06ec42383c710121b04645912b0b86509401e80dd020a040c08c870b1eb2085c009825522ae10b427f8edf1b750f1e6d9826b078e0fe638c82390e090f1e0dd942504d6211c81f86c1078e174c7ac864d16ce34e42cf8e3910e236ec205861d1d3a21721e3c0dd01fe390c2e142c18b3e2172135cdb30d5209ac37081050582202433885d31b661aa413586e1020a1b72160c8471b661aa413586e1020a1ecc6a98dbb05822d7a135c8471b6616cc35487b3174a1dc463e886f12de21b440483fd1b7619345c3932c837736cc36b81bb046f1f6c4a841bb8dae06ec4238db3092e1c5c38087b30246263437082370b8631f440485870bc60fe426d8453128a326c30c8621282a36ea11bcdb3092e1c5c380898d0dc21ecc265810d008e31f441f8808837736cc36b8717078e06ec354826b002506ee2658237008e170c4c686e11b6619e40dd883f92ba114c5b541bb931a211c26586c1207e06ec3b889a714a906ee40486e10ca606ea33ccdb30e2e322420d814e87f306344c686e1108e132c360903f241a147c4249425108e371c6fc84010cc6329c1dfc42f05fa217211bcdb307f208dc38b8c89099620fc1b583710482004c1df85870bc6073c2718125108e19e430c86a7035a41a241fc98d0dc20ff46118b73101108de11b92ef06d508de38b8c89046e0dc4120814f002508de1b0841b046d0f1e36b83f9108e132c360903f1b661c5c3b3847b160620fc2c38b0f0c16308c20f837104821bfc009881b06360aec1628ca502aa0f1a652d42507ca32943b88cdd9cea2952652d425134a27849ab8f3e984736cc2f185870e2e1d9c61186a92342004a611d42507ca073c0d990db0d4d2c3e43e83a11de520fe4c6883f0dc12c0e23d86d7131a1b84581883f907e3e0a581cdb30b0e132c2e1847b131a1b8442386c10e2e1d9c581881b05f650942c785bf1f062c3c0728663250a21742048435085e043c98d4b0387f21b763d982c18dfe0b021fcc98d0dc20fe423d86dc87f326342658db30e2e2c0c07d80470e021ecc42386e11b66308c4ae83f908a6326c4b78619279e36ea611c83f10d92c0e6d986a91bad26366d98717093a3224581810513192c0e6d984cb0e2e127476080470b86174c2e7864d0baa202431586850ac2034c58144cb899634a437044cb9b66317c42387b30ece308c0c684cb284a0e742e18c0b0a3e21bc43683fd0812198c615885d01ba313a62fc0631b65308e265839f0472478438b80130d520c5c40d88190b0e2202265c23923c21c5c6a18b63035e004c35482e90a52162c265881a974b21bc43683fd0c9a3a6493e9357170f0564812907f0c252d9e33a867300252d5e40c8da70fd52cee5568771156d272608580bf1337000c4c541bb9012066c55787770ef227846d987ed1a7201646138925037624dc2ba41bb93c2269455786890376436463e498d8d524424081497f89461294082815d020524d61ce888a9233173c2e580fd18bd223665a8012806b128c2528034911703fc5b1419b907e20249d78d391c72222c74e819a90132024550488b908e47520cdc86d0b3e21c46d987ed10ba2b440cd8d3b14ca1dc43c3888a90bb21745578787120121763bc877106f120fe2d9865324fa20263b88aa48e6b1dc43c389e915f22ada219c66508651b865458771150d1b5e53d877114ed1b063608ec514591b0681f86c1070e2992360d03f0ee20e1c53445c3941a1dc4504458d8e2e15f440b45639a4e46a490645178632465a169cc270502080c36b409397521f3c6724037810a2d5a013cec706d10056169898d139200dc524898b14b2009c00a882f14a2118c01285a9205a16b40668095108e080c3f28b2f0dae2954358877f0572294c52b834112da024a169c98d139200dc5248027002a20bc5288463004a16a481685ad019a0254613906325c1054619d8828812b015c28f851708b639cc404402588c6208c3698c030402080c0fd8e531136309c28f85190b621304069803e802b296c9fc8a5b047a16341a6898b106218649eb8a5b0c42293401280d313fa005452585a3019a18cc3628027006e29244e4898d02a2229445488bd12820b4c44786c10ed6025452a42d388fa40042e180ee812b009c4e488a912820d344c5873d0f121fb443f809482a31d9c15287831f46295c52a8563277e0b4c3ec815123f21d7c9c382ed08d20dc22c6c98b106218649eb8a5b0c42293401280d313fa00545258633004e29644e4898d145e34641bd87b521aa420456a8afd07d636444264015806e262c52c93f10cd244a42ec8613170e33f42e581a91efe154c8e1858d27b600543f09386804b009452d8ae3148d009652d8621149a262c4188a590ece21240128595064e16b41a4834508a607d41c786e5142e0c4e389800c804b296c4248027006e29244e4898d004a29545f68313068a209c19285ad08aa223a189c98b107d00963b38a5b0c42293430c82d3109218cc9eb8027006e29244e4898d0dc211542d08735004a0c4c452888f064a20a40f0834886271d9c1528783056e054452b834b1ffa4a0c1b9875f08d2)) (q (ReplayFast.packedGroup 6 0x3002279c077115a436478044db8e3e2e5a22bc48514b909661039179103506be3bf86d0820f127438887071e0a07c422b82591f86174c63b8107035e000c1e5801484b3115c38887071e0a07c45ff816b18d62d9c12c8671035a000c1e590b7149d115e5ec85dd1e8e1c4407e85cb0aba48c20cdc003033510b6106827687ab189c45243c78f823dd21dfc621146d0cae1e683db0786262a16cc2f7269909ae3108b68849b034c50240a78b6e262a006c847001a029c30540e78e56161c2f08821108a461473b40758c4217ba01bc2fb10390036a128833006e1b5c0738075185e36cc423826b001a1cbc0498dbb207e01dc899824c84d700dc36b8db3077e20242c3942501ce01d46178767108e09ac81f86c10656024c126840b224e21bc21a87b312c509ae13582d8877f039ca128cc9078e230c638932910b90cae577942485b30924a128075185e039c049930719920f1c6d987ed07ca302c8608953081621744568053100909ae1c59424810b19c4724403785b2211c01b80750656182ca1280e704d6102c893886f12ce21c495186610cb236ec40480850b8644a44aa843108c621242d4408580ea211c195860b284a09ac205886f25461e1c0738967072e329c042426b81ce50946648075185e0e141e3826a85b300dc2588075284a039c61783c70dc212147e388291dde4cfc8158d7325622d4c5688cf31b022b5405988e5189613c422b8448806f01d461780e7284a00dc98383c7070a0f5466482d9109e0ae41f4885d00de102c12a8871010a193499b85c31e6a202216cc84710920b6433e926085b3211c195860b01ce01d46179425006e0e141df8dbb109233241ea93070b66202489485c3072e0b6486088b707bf102c74d403780ea211c195860b284a039c6178db30fda1b8424285990b364cfc9838b8b0de60b84951838515a21e1c5e484f315f222c45d883e9113e213c01f8397006d0f56a1288470656182c03a8dbf0702209c0738c2f078e37241c28c3f21aa42046538ff112010efea1283c70c4e17d42cf88710816217216cd425109201d48608c2f01ce4c1c6d987ed070a21b43e392a310e21e1c2058085006e06fc0b88bf0810b039c03a88470656182c6179425072e0e1498383c71b661fb44f48aaf15fa2be404288ef081606e443882d908690cb603485850a5e406a195c847014f029c03a805a82df05bc68042c1869e20a212ac7791aae259c8098b52849b01d461780e7260e0f1c42e87350f922aba0d5c587232d04463138d8c81cf01d459d40a780ea30bc6dd8edf0b22316c19c882880eb044442380a71b7e039c3d980750c162b9c0cdc10b1315044642380a71b7e36cc07386a9031a1ecc1e38dbb10da21bc32f84130335039e42380750c1636cc0538dbf0e2a50946e48703042e3e4a03ad425108e029c6df83811b92329c0538dc9078e2df403a806f00e2217203ac0a71b9250944238dbf07023fc41e38db30fda50940d58afd124642ec4658c27125a230442380a71b7e2f143268dc916fa21bc4048381049a01e403a908105c20b5c4138329065a0cac5a2842f086a2bd40a080dd1092072408880e70dc2199c5c186030dae10f4260424d908e029c6df9425178a19346e48b7d035620241c086e7078e36cc3f6885d15a2449c0ce90d50dc210d45a2832d065609347e186d6849b00bc6138afd116a2bd4491822b2176093425f843b098106aea128847014e36fc1c083c7035609546e48bcb1b0e2f14653886f16fa1b84326885d05a20b840098b45094a30a20d5c847014e36fca12867d070206aa12ac847014e36fc16086e1077e170c07e808f284a09545e28dbb0c9a2d7c25183d4877f211c0538dbf031a50941c083c7038a37245c68ca7086a21bc16b885c85832f2ca1242558c9e187469c8e9d058106ae42380a71b7e0954194840d10121b9c84081aa85830f1c6c382c083770c8484041ab96fa21c41e38db30fda196442e804d07be06ec0d5425594aa06ee3b88a50835726b44a5419b89662172053c0a70dc2211c0dd83c7284a06ac81f86c1033619f456883bf00e20bf42048435194e21bc60c82e104aa00f458043bf8f6a2b441e383bf264e21721e3c7850eee2aba1dfcad10a3e1ed4135caef10b906ae1358c5e814f0f1c25181ab085a04141b88239207e1bf420f836b011a029c252826b037612c46d983bf108e50941f28e29029e371a216c0a703560f1c252847b037636cc4238dd900260dc41b482d101ba25fc07f83730e2a1c642e1860b207e00f490a84bf02323c5c28c89370859029e0d583c7094a11ec0dd8db3108e029c6ec801306e20da416880dd12fe03fc1b987150e32170c305903f007a485425f8b7d10e2046428c91f7085b05a442e43bf9af620e407c40a7878e128c0d5810506e208e481f841f014e12940dd884710e219341df83d502aa36ec834864f018a1c1440443bf835604141b88239207e0dac1b98b7d031a50949068ca71092147c1df41ab878e12941358db3108e0ff4a1286790026106c0d587190dfa40fc36084db05fa158c424842e83570f1c42384a50cf2004c0d5841b036604141fe84a304d606ec2588db30dba08e411f903f014e41a40628705101203e421688808e0b04140c685b3069a211c33e8f351af6170c305921501ea22f462d8b7d10e224c433346dd84d6) (ReplayFast.packedGroup 6 0xd241cd4079a1120f6c427851f03d20adc1898323112e0b2c4638829054610442008991055a01e40028af285470f6c42781e91b822ee40ee85fb00f1059e019908907b6213c28f81e9056e0af41898323136a29b42008dc1177207740b388a9184e250415182b70d921d143c441438bb2417205cc5a3105101e60f49089056e0f6c427851f062622a447588a511aa225c4638323040a31749db80b9028601e40cb880887ab1f1c3a543b980663754508439b9e860c8c18981e907b6213c844851f05964824414434983d2422415b83db109e147c15e8313064613243d7838f1e863fec81b42ad83d2422415b83db109e147c18983ef07a904c609681310bc6012a0f4c32307b60d2415e83132112213c28f817103d21b1440282ad112e40dc46388290e8a0ecc1dc819701563b7c0a142ad86460f6c1a4884f02e2422468d8033055a3c9c1dc81970156188460d8143118a23dc207840d08020e6a207c32307b60d24427817121120ab41dc80ab1e4e065c310814316f2306c3bc840f1a360c4c602837b1be6204c4ff8847075a20fc3cc932d13221a445908f2514be3bbc9ea483f8c560ff44238aa513422c8479293ad23b63bbc93a481386f628c21cdce290735201619183db0692168c42747b9820641a20f4c32307b60d2442785a303d109ae7fe875e83d30c8c4149089001a1cf41ed8349109e05c428f840f1a360af4019831304d62acc4d2903710260ab47938df316420ee455680ab0d7a1aec4498895118e23ac76f81e884d70f6c42781712112147c1898323202e405444b88a9118e23ac9db862104d5103e15e8033158a301453542bd9e3a1fb4844877b21960f6c6be884f057a00042078167216a20140ee90f711cd103e844877b07b6213c28f90cb1afa0c4c191889711520b2c46388d711d620a41028805017207749de426b89660f6c42790890646168c06688290286065c13542bd87b6213c844851f21960c4c191834902e2225c45488c711d6168c066882904d607a6207841103d20af2135cdc1177209ac0f443ef87b6213c31390890a3e0c4c19183ef0f71202670d8dc0900b0f6c19183b5216a0b6c70d47b9859620a23cdc62115291e163588a868bdf26d456b409f902e206438187010afe161c134809f04850fbe2fd8da103ba42d2165c2b7243e1ee2135c079028508ee3ea823b0ebd00ce135805b00660f6c4238323075a42c4776939514d61c5443e83ef108a0dcc1a289a701a6286416589fe87df17842eb85e5180d09ae01988470f323382019cae308021d9c6e0827f04d60fbc362800d07b60c8c7728ff71dbe00cc2f7805a80670f6c4238033152612ac3cd43ef84d61fb460584011772059c571851f06463c9c18988a912821e2439e882d001909ae60584011772059c571851f1b820c8c793831307b60fbc05588a9184e23ac460826b0b46050c03c81e910510fbe1a28349070e07741b188a915ca0fba189cce10c5618844ee89d9062627c402d878501a626f471382cb138237bc4e642cb89564e54165478580b601cc038806f00a20264026804f07b60c8c1a4882d06f208044e082cf138a30c44e645a5859e2712189c62113b218ac4ee83db064642ac4de83130b1e168c4ea834522520dec4e243138f0a270419183db0c4242243b3883313b220a440280cd069207d436489e1062616943724805864620a4844807100de013440288c511ce050c0f490b4900b0c8c414804f11aa1ee460289cc8f731b2470347858c424224419807100de01341ed8323071e38a41a28dc1177203342d181431052231c47481e8887f10fc754477180d6019c324474fa1a216ba2b4c39d171d15464ac80128a9b0ce458c4533851e41a2298c6b7229d133e2b487b91fb90fbe46b82048143028402e42b1904e0c9482285a8835f08041c783ef035e0ac4831915e87df22a445288fb113e26fc1f7447781fe0dc412080130bb2021212ac77704a911be382886c856b21b443782b51b490cb62c0846f09c90bae6428a1c84b309643af421599c2262a0bec0fd1af504a61e1854d08460bcc38141258786106c20c801282431cac43e8587024a04840358531191d0486092832d0bc21cac43e88450b0e048481386a50252073c0e88de91f5a004c2258be30f5a11da090c1250bc21cac43e8845065a0e842c3882b105a2fdc175844b00b63eb46f381210252173c35684cf012215449104125865a1784395887d108a161c415905f206204a435786ad0ab220b4299812517ea488400987d50cda19240339033191d0496395887d0b0e1784422832d206204a43578533105a417c3568559024204941d0882b00b646f46f3864900ce05f464782152066133c24a867120d2004c913942917c24f22267c64d0cf602346cd92210f66133a299c06b0a66323a39ac091011a19ea196c58710fa1cac2f080471f5a1394225832d105a11da072c0e501c22b5a382c3630f6e20ac561882d1d1a2b9474546e195361edc54c46dd8c363c3a36bca610c3a29ba360ca671352279451e942d08c117d659c84908337175c80485df0336006e80480d90c32006c2fa46798e3a26bc3ea8bdd16ce1d3c009401b8e3a20b465a8bdd00362d9c00987d50e9d17d642390090216262ca01882d272a49ea2f7c7d50ebd170e22e86d28b331edc6bf456387d63ec480e452f8e3e)))) (q (q (q (ReplayFast.packedGroup 6 0x423a450c04d23d12266015804d21c9225e01588a0912b01340158d54912700ac0268df6911f00ac6d04887809a00ac8264883805643ca0e5c02b009a072a43cc04d005625ca43bc02b12d121760268cb0907f01347db483b809a37d241cc04d202520de0158eca902700ac7294809809a3992402c04d0056387a3d7c02b1cdd1e56026802b10751e26026802b1c291d16015804d1d291ce6015804d1e491c86015804d1cb91c76026802b1c391b260158d928d8300ac7c64695805601347044679809a00ac7a5400b8056002a2fdc02b1125175e0158c4a8b4b00ac447458980562bd22a4c02b009a2b522a3c02b009a22c2290c04d005622b223ac02b009a2262236c02b009a229a03fc02b009a01fa20ec04d112d103e02688a880b3013402c440d809a22921f7c04d15f90e3e0268c2686eb00ac4434351809a00ac4514349809a2c520cac19514c50c762558120862729946058ab4861728943608abc85df337c15acab50ec236c43694213903a48b418d4149a38a2962058c04d00560ca45738ced081a219c84090d50a92382403f80b5016223ac4148d4107760aac77e411392261232018c02b0b3e11d2017cd37129e4352016c5910c3616aa015c02b136a084c0a48985005626d401889a9005e00b44cc8935022626420a4c999005626d41c782b513123f6c0a48981132220bc4dc90ff195a2684894899c856b00bc15a41578e3e12742ee8918805726644c8802b06262612015c2ef130200c44d4802b005a0b3c0ab900285df00c44d482ef005e00b413385df13120c84185898506ee0d6a185c71d0e410bbe415882d137200c44d4830b13622644177899d063a261405f90e90cf10c764c88313905a2694017802b24a90bbe177854713410c2e4dc882d134a1dec1778c1513410bbe43e8879136226e44c8882d15ca2692018c031260e1ac478c42b5805a315210ac66f1e69084e4c08391029300ac0169002822726242038b44806326d40898031005e1bdc5cd9307134a20bc4dc8991009a12cc1c58c0b15c6158c9384113805e00c488a4109809a328c07587b510e2167c1a88fee81833c7c21082f705dd025e14e829502aa052c27d806c80e702340478125084501be8de89aa80371c740378e690e021f7c0398d670bae177c00d40738e3a01bc38087b3059e01c2037c82b059e20b438e806f012e01cc7be82170182042c91d8109112227fc52f8799181d042651a89fb08da28da039c3630182042c03940c19316372c019935a812f01bc4d7871d0946129404080130092025c00d86710bae35ec8c581a30466474441c831c80370b3c4158363105a006c68883ff1b9d006e085899527ee006c4274097935e004c167882b0e3a1f547be8233231635ec04b810b0cea19e49cb841d0d2a042432540979056462c6bd87d5010234446e780970b9a20dc0608149175a2c1c8bf40c1a0d2036c0348589102e1d9c9374097905645240d690691aca0852037c47b059e26bc38e83a3012e1c0c10b823300de12ac0609109243a177c10980fd0b9a06b40d39069026a035c12f8bad0a4246f2060c82b0e72030452f8c3314c503060198c0b1316042c804406f86c601bc415882d00e6042c4c5803314de29141ba8d2080e701cc54f8a6f148a4154548406f80de487204bc7b30faa1f7c009806f00e101ce1ff879915ca1e6a038c0c1056901be41585df01fa21146bd888280a3264c94f875e809f01340158afe809b025c4f8830b009a016c4ec404d822627d4310804d07de303c4ea404d822627d40378071009e01cc02680510616391404b89f1062627044de840f13ba12ac1a489ec881f1d141f7c09713e2103c1f783730bf50fbe04b89f10616016c4ec83ef13ba273441589f50a8f0f945a643ef87de025c4f8806f00e2013c039804d00a20c2c722887910fa27d44f6882d201e0de21f7c09713e201bc038804f00e60134028830b1c8a0c4c4e08d5b105a27441bc805b13b20e6c4ee85d7108a1cb441589ed201e27d21cdc61b1a390d268078e2686170c4c4e0809713e216944e6811313ea0f941ba90c08227025c1a4409d81ba2e0a04dc1cf0d5d025e4e68097138a1b240894099810e01b204bc6c9013602644e6843507fa027418989c1012e02641b48371073a0e6a04ec3ef00de01c40278073009a014418989c10472391410b89cd0d92151c4fa809d106620bc1bc8c37186a1ecc4f4830b0d231cbc2c38ade8ad30da42b48370813b02744ee439b81ba21da04ec39b13ea026404e8789137a1a4434447898d92025c04c90ec8e8b27543298e168d930e2c4e6469180e601c40378051009a0274027864d0ca6275407f8e41105e174c2ee837908f6338c4e843ef93da3f643d983131382025c04e87bd13ca08e43858b9708f61c7c79d431387de27c41c7831313ea17ee4e6854787ca4302264c61910d10c4e027807300a201c4026806f105e0c4c1bc43ef87de103e41589f487df27341f283872181044e203811287b70034425439b8c563cb21a4c82b13e10c4e3628eae85cb1f543c8875f10321e54172831a86173cac4e842bd820a4892156c70b244a0db2151d1530615086e7d2821b1736151c245411b852a0f2208bc117031e046a0f4c5d517bd059e4548941184e07dc72980cd10523314781407982ce0924259807882cf059c1ed884f1be6) (ReplayFast.packedGroup 6 0x1be0ff806f03d22aac7a4805b095107a60ff806f0bb620b455a81e901ce16441bb8273059e2af40428ba10646296c8cf823084e707fc037826f281a09cc55e437780de07fc7a481ff105a2ad4a1b8ac7145a01bc0f480e70b222af480a87e3239622ac22e8add02f229ba037c06f02164c441bb805a8e0b11ec488406f985a2a4453780e703fe20b45e28df912de21c45228a5b0f6639c438283fd19ea1c6c62b9151092e01bc5f485390bbf05541e242ef88ca187c64d42b580ee167c2a441ff856a2bcc1d0882d156a1d84025943703fe0bbc2ef80ff1c662b3c720836d0e6644e2177c2ef101a2a045488c2d19663e0c55e847b188d07fe4168ab5150228b440680e70b2236c456388ab0da611640ff86b715ba16b23b0c2b515e60e8440680e715020b3c55e89b90ec245042f284af152126e6579880d056a2a042558aab1bc632cc33b8a9085df20b455a89b9158650dc17749b9856a0b3c15a839f101a039c5408abd25ee45045488af30bbe03fc720864d13712bce4168afd101b20b455a82b5101a28b4085898b1bde29ba406c2cf00b51d865798ac686ef20b405f42b5948a20b457f82b5145a006c1908760856b2bfc522882d156a0804580810b01ce29bc13782b506ee2b1c1848bc51f762034330865f07c20f8c2a488ab07dd0dde38a8f7d042e0ddc63d4b019cbe262a57ccaf903912bfe522805b01ce16444168ab5200e2af205fc01b017d2bf650980d31b622bf23b0c0bf0ec22cac0734afd9666039a57dc8a5071d251e49b8521128d2be623688ce95eb15cc02c892493eb27d45374af3955634446f18cc283d307a402d49f582163acc4c5465185da194206cc0d913ea37b2572c01b000503666f6810b01b2006c4cd46838d0610da56fc8e30a912b7606680d5135927d641689c892d738f44b5483394d60e04520449f893e351a37cc8bd0a8d09e613c82c304f511861ce8d8a848b2b44577858f1686302c4a98ae308121be2073c24501ce287c4198e5b153e29848358387114d09163968a9301ce20b454a89f5153e2b741228a6108c22b9454d887d15c61d9c56f841b08323ff4009857f221e084a56fc9f5153e298456e80e7143e20b454a872d15262b9454d887d15c61d9c122846115be2bcc54b81211db629ca56fc2c525520fec0bd8fa0848b27d454f84610e5a2a4c56f887d01ce2b744fa8a9f14c22b8c3b38245083610647fe80130afe0afc109424590fa35441e183c5052a0a6c6408af3048a0dc40d48ffd16da004a579c7150faa206256fc9f5153e20b454a8a9b15ca298256ec9f5105a2a6454f80e7143e351454a446194c2039c50f8a371b4a118256bc7c30a911cb633e882b153e066e6888ad681cf20cc72d80e7152e2a7c1678a3712622982073cadd1a222a7c4168a95201e2a6c396887d01ce2a0c0cd884514c20e7c56f40e795ba344454f882d152a403c54d887d09561b9c2d98af314e6039c3b38fe495e72b746888a9f105a2a548078a9b095642e45024adf926228da56ec82b153e2b5e6058a6093e3113c4f84ad593761e6a4c7c98f1f5d27d64198e5a93e3127c9a3454b8f1e1c943ae854b102d27b62a38b47045127a63d3886893cb040c89049e188323d4a4eac9d509dd277620789410f1927663b48a6493ab23942a449d18f662b6a1b2c36520d1273623d8b22938f14847e449c597ba1aa48a8801285570eec15583b4938738d451145118a2221563de8b6f10d9144664a89c316a2067c2a487bd10aa433c426884b02e60aac28883ee93871ef48a993e293831ef48a987f681131c1404449bf8f662b6c8d549bd8026106c163408981122b024dcd19306d526d69d4834293671de43bb838e936316942a349af952e304c53945fb8bf6231a2a7c3e30a9d1e163c28a88935b16241c7479b8a420e3a0b3c79b062500ae0158e2e821300ac084404d805601340b345ef809a17ba165c04d059526ae02690368143013401580a08563013401582b0835f013401581ae804b00ac0268024843300ac0268218812b00ac026809480eb00ac026807481cb00ac02680e484ab013412a42d3809a0b4a4d4c02b009a43d2279c02b009a13ca4d3c04d0056336a1e3c02b009a0f1a37cc04d00561be24d2c02b009a2dea1a0c04d0681116e026802b08b52686026802b16a92676015804d17851186026802b08c116f6015804d0b792476015804d123923e601588f8933301344e140c7805601340634281809a0a0236dc04d00561b6a4cac04d00563c0a0bcc02b009a05e24c9c02b009a345a4c8c04d00563aea1c1c02b009a0e0a4a9c04d0056254a2cbc04d0056165a46ec02b009a23724c6c02b009a41124c4c04d005631b24c2c04d170920f6015804d1079260601589c692ff00ac0268ec8843b0134015821c8c8f0134015864689030134015848092ef00ac56e4973809a2fb24b5c04d231125a602689b292c700ac026925892bb00ac7094951809a2bea4a7c04d1c8d252e015804d12d524f6026915e8cab013432a4931809a00ac77446c38056013436140af809a00ac057492d809a48fa0e0c04d0056070247dc02b009a25da47bc02b009a40d2477c02b009a24f245bc04d005622da473c02b009a380a458c04d00562ec2456c04d0056318a454c04d0056252a453c04d00563cfa452c02b009a4362451c04d0056)) (q (ReplayFast.packedGroup 6 0x36006806e8463119422e817923962b720f0cb790101061e2028bbb086102e60738a9d030e18d4319884710921e0c05c823107de495c46d81e112da0d0c80e832520ea08a43784231817218d4319878307de22743bd8a9501ce2a740c38a1f0c5625b41df8acd046208441a5847b14e600fc2d384bc8463039c54e8d2903ff091454140b98c6a18cc3c1840d11aa1dec0738a9d030e0b2c1028325017218220f0c7f1078e07762178191086d076631a863310520b2c42640cf81a6039c54e8391019e16ac2d684550c6a030c75a81d903ba20940f08da3068a0fac1f7840d1196235410281f197e63f4c90a41dd8c6a039c54e83911052077c19b83270b12045e4c2884c819f039c54e80d303b22a541c88823104e164c2ca8ebf019e0d1c1f58117153607c422f81dd132a1c9450f41dd83ea114c22f86e5081a01643b3878f0b4a247c54c81dd0e9a1d442a190b2822f034c0738a9d0722209c1a381f51d7e0fac06785950b26208c0ec8a95179e07c44ca83ef081a114c2d08a1f0b4a212c0ed87670dca1c4c54b86f30de212d408b83c683e3039c54e80d3108e16b42d888271b461e620ecc4630b5a340431a8024834f1d9c3c887a11532463454a41378baa04da0d0c2211689061e1ca862b0612069c0ec81a1085e466421a884907de327c67388cb124614fc2b99127030d06861ca830903b2069c31581a11f2238ac64f83ef1092232c21b8191039207c449188770a7a0b7c0be857283e30e5418481d9034221b20ecc3e927d506860d3840b0341069e3c0885083430b8c3e185211f660e3a0c3c3090392061c170817c832f0fbc45741878fde14fc426852107ce0e3a0bec3991cfd04de24e8717191238fc08185ce826b01fc479410b89d2187c2ff40bf8b0e02fa080cff121f62cb205fc87b0bc61abc0db81d1160a207443482fb1d01029e31781a0813f01dc7b2852080e3034c506405b82022c92028c30721c500ce0548358803701ac6d6400d80a200cc08585e5001a006c43e80a700b61c5442283a100e2027c38180bf0ece0bcc176832b109901c601980a70216006c43e85e500b61c5442283a10f6601c205fc7030e02090c00e84a680b700cc028882d02160034025801b014e21f42f2884700b6039c31080bf0742211406c83db026a3ff4048857f02ce2c1c0e88137030e1aba0b3c75f22f2207209ac0d90cf6004c09a81d10fb22c1c96792930ebd04d609b88110d5a1dc40c38bbe81b3073c07d8134814f0034085882d014e016c07380d901fe02fa06cc0a700b6039c019810b02fa00342f2882d0b9a19bc0ec80bf8c421644423830b01b20c4a053c033021605f400d887d00a2003402585e5108e1c545ee88451c6e1ec40098373006a2fd42e68699025e03146b2819680370d8c006882d02ce029a006c033021620b405f84ab01ce0d8c7ca882d017e039c657810b006612ac1b1882d017e039c1d185e500a21d9c006801b155a3d34705886d150e193425785cb0b9a4e9c64c89f122aa0a3a085c82d021602fc07385910c4239ec085882d017e039c310859100a232b42d4846314b9060e65689fe8217069c0c181a70216262c02d882d00664e5484493df0ece003443e87150475069e4168a0901a6014442381a701ce429c6dc41a7905a288c504838d01a6042c0cbcde51315060e073862100a2302c83241218cba2d0c15a860116f20502028c82d00a208c205fc0bf00b50146019884700a2048408580e70c4241cc0b3c10b01ce18841ff41218216178418e858710fa048435286ad0b3a1dc47bc8183034a43ba090c5e1063a21f439588450242042c33d8d9b034e14e46f390268243161c047859d1b5246146f440518216039c02880331e9204842c88cad14ce28c48038a64824321f46af812080a300cc2f08f410216039c310884718162162019c051069a07fc31580331316042c07385910c9e43fc438886d0b3e17fc30081970a862672028c82d00a102060558165028101460ff805101021cb4085898b00b62b944e440818c56193c9b18d1d146635e452e4051905a0144040805b01ce211c18581670b22036676f86b107ca32fc51840818e36020438d805101b207c4237899b0216244424d849710da33d43d987030a4e0a6c12141f1905a1c6c02881ff0c56000c4c5810b048e11ec24d849704ce1d9c00689591efa1f5412181f10a4d099e61984d4848f39a41ed405183fe18ac416805100360f6a028c1ff0462042c073864f105a515c67a864f28ae21b43d9873104ce0e8c0228051048d099e2c8862b21fe30344ff42318066262a0ffca630462281c882810b03fd08c611882670cee28e2133c93114c508c653180d9220a042c6fc898a83ff33644c5406f905601ba0f4c9f9143501be0ff806f03d208c418e81211e920b3c91d423194de07a4133827304620b3c94c427383d207fc3268f772529099e0f481ff1e924cf2118c1ff046229bc0f486e704ce2a440018a5b021609cc07342678462284c53781e904ce4a62139c4b112de167c2198bc51de22372118caab13ea039c6888e5483d307a403781ff10fa1784395884500b6039c2c8882d156a2af43588121073e32fc52241e983d22a4402d8aab1bc63444073859121c229bc5e28a4507622dcc1d08bb483d3016c5558de31a22039c2c88a6f181a2f1450986771489) (ReplayFast.packedGroup 6 0x29842058409080e211c0268a83071a321c33e8a95030e2b643be846f07de24b445d8549181e3a7c77b418794c2102c2048da5009a2a0c1c683fd190e2a5456c82ed06c6152484c842507de42743fd40cf871a0ffc0ff80cf153e29840268a8307fa321c33e8da50812102c835882f23e62a542868ad906c640642378187034e324474f82b10c8d11be98280d50d9a26421b1ca61009a2a0c56c8c8705da407c29083630a8d0ffe0ff80cf153e29840268a8307fa321c1ff88690ece3694204840b105e2a5417685210a8e2b6480f836383f608041b183da87ff033c1ff8a9e83ff033c54f83cd03fe0ffe32283fd009a1fb483583c3240a20bc13f8a990dc22c9c54a41ff9506298402681ff193610941e680cf153e321c33e88690ece1024205882f152a118c23282ed138e1fea0ffc3cd019e2a7c30c88690ece29842128a83009a4264643867d0812102c4178a9505da1fec290909d034e0b4a067ca6107ca213c0268a610172213205fc40b116d013605f838d01ce298433e8a9d03fe0ffc54a80bf1536013451b816b14c23cd450280cf04210ffe53080bf07ca0e34605884d0c6a18cc3c3838f20322e9c4098829064e2634179d2cb0b5902fe54f838d017d069e2d391471259061e2d486d3040624b205fc04d153621ec0b58a61030e1024205882f152a069c5418c870f6a40542a38521117a0bcc08683db019a03bc2d285bf08ba4004243924d14e62a5c30c80bf17461aa21edcc91228e16b428d845d071e16941938e8285e72984502824d181e2dac8a3851b08ba0e3c0728c4e834f013451b8187105e2a541fe80e702d63cd40d3810506e2174c1b5821708f60eac5cd8239152d069e54d804d146e21ec0c3906b105e2a540b58f35049a00845028a61081610241fe82f313b6275c54c81a714e60e8e2c385d50b39069e54d887b105e2a540738a9d034e118c1d186df16810bce0b585370afe15242ce88370baa347c2d64187953621ec0b58a610cfa21bc3d9818715060bcc4d4818d224e0f6c54b896715321e441958a4d1fe6414c7d484d30c8a13dc89a43db809a28dc54d887b14c204dc53981a7086a10c417d83cd103a206443485610e1a1c6430c8a95143e3ab4231885a85e7013451b87b3153621ec0b58a6105a233243e68a9715321e44590905302ce16142bf91bd13b608b608285d2830f2a6c43d886f0f6621c453081870f9a0b5c54c842f0f220f344348645057e0bca0c3c18714c22a6c0268a3721362b4443787b310e220bc54a822d152e22a40318a1f227a19e2116ca9514c2039c54d909b0f66259c080878917362a6450f869123e1061e0268b7d14c22b442a38b472136163c437882f152a405411689ed02021e22026c32101ce2a745308381153619f41958a4d009a2a7c43d882f152a101c1ed8a73034e118c74190fd004a061c26485a887b72984203882f152a21ec19080e7153a0e041a6816b0b0e310c87e80dd17122a0c6438d690bc61a9430c864510c2269c28b91ef143d076604e8c42809b29841f2832101ce2a741c08c0b109a18d43198c1113d6168c15b804d03b10efe3de908d090a2e2c37a86bd13d9065e290913b1161061e6218321079a47cc2188345030e14340878169032d0d766d28b50848b2a0c6438aef059d05ae53080e7153a05ac1c683ff150619f4122416b94c2039c54e838b07b628dc54f8a6101ce2a740b587ed07fe2a0c4938be70c9a20bc54a8c871f06328c23d80dd06e2085c1df8a73135e3e7c231835d19364c142d68b6b143e3c2c100913d1ce6025493c88ee877f05ac073864d105e21ec1ff873517ce161c6eb8a971aae2a643c8869102cd05ae0b58a970c9a333454d435d9f06328c23d80dd0e021c2c6838217112228da0b5ca61077e05ac54f8a9b14c20ffc5418be70c9a3e0c23d835d178a28da1aec70b105e085c11c8a9522da287a0b5ca6115360ffc541864d1bf232544dd887115a221b48468a4d153236943de846d0a422a5c467892717ce2c2414a80e714c22a6c1ff867d06ba19ec2aa92ed02d61d7411c86d90ece287c39d84b1175d0d761c6884714c219f46cd83cd07f62134427816106ba11ae4c281c8880b206434b881a87ff0f6c51b8a610996249c5f3864d065629347a78a9910da1f1c54b83e7a6ee09042e443db978e29821e3c1c90861092e1f28f930642092a1dfc0e707162a72011d1cb1fce1da4629874b0fee1f9c12d802321650e8e30c8645054a118c5d38c6111590e8604988b6873f161c391881681331f2435c809310be259c6ab819f1339025e3ae829b052a025c00984f70a0202621b3cdab19160d9c4be43998c9a3f0a1c6c0e7153a0e2c530437789963cd21bad0e70a8d0d8e1a68a1f049a03341ce91db1a862a0c54b87bd06ea1bc46f881db13d90cae1e783ad01ce2a741c5906b063b33ec3ca8df886271fe43fb82b70a320fba185c8ed06190bce0738a9d0716293419183cf068a41ac332842f08623ce40b4888301563c4a067c0e7153a298450281f5019e0f945718a7316821d9c39189f685db3bc45ed42e381da0d640cf8ca2859f2d0c942879a859b27ec518930b145d0a3e35491a884e71c4424e8105020611ac166845084130824389916084cf1f5440d424783623412121c8531d3a2672018c853006108ee9dc83ee80df1ac45cd8d7313d9))) (q (q (ReplayFast.packedGroup 6 0x118600684608ea30034784473b801a4a020a4c00d02911cde00687928bdf00342f74143801a050a39ac00d1ed517b600685ec8e670034569460b801a182a398c00d1839133600684cc8d3b003434e472d801a509a395c00d15951c9600692e48e3700349894715801a490a379c00d25991b8600689de8dbf003479e46d9801a3ae21d5c00d07551ab60068a2a8d3300345544697801a29b2348c00d110919e60068ac0875300341d443a7801a0e9a33bc00d1485191e0068ac48c630034440462f801a20c2301c00d159117c60068a7e8bcb003454745e1801a17c22edc00d142117260068aba8b47003455945a1801a1cea2cec00d0e6d155e0068aa9159214fc820454398e2167c290453f801a4d9205bc5ff0c06066405b405b80b61c02295c72f1069149e39780450bc6458a280c6b11f1113de373832112d61e1441444ed931e1b9204bc0970ebd13a623a894c89b3186c66144d59bde289a00bc01714f9134e2958a648993186c78a42a1a14210d45be807715f107be0f782a0850f2b7c14344bd96361bda25aca19127629a2257c61b14c512ae07587ae83ef07dc2eb4365811e02344de435d9eca0ad2195c323027a0ed2179c1bd081610c2145c98b14b107fe27584e9135907ae6ba87630ebe108c2ab812483370e2c84240e78f76136205ac3e50716302c42686310c5e1de445383ef18e210241ae404d809a066c54f404d81ce2a74530838b065601345498c7106ca2a5c4618cc90a92238c73386b103fe1cf405a82f3064a07ec0f591e305150bce53080b5009a2a4c6388365152e332473386b11736230c2a4883710520c9c2eb843b05e507e641d832726a902d60ff873d01ce2a741b28a971cce01345498a6118e233244618547117a211c05a8871178a21b466686ed03f212ac4f68a83110e3c320fcc6b107160c9401081fb0146478c7ce86d30a3a253a05ac0e7153a399c530838b174e013454986531bda039c54e8365152e399c3588a6118e233244618547168e1524290838b095212ac2a7886f071e1bb43c4893f045207e41908c4306a602d434a44ab842e2984073804d15260d9454b8cc9118631c41fe8da5080e27b41b883690492445a254c6b10716478c0808203064e21ac36985d708762e720ffc365152e399c0268a9314c231c466488c30a92238c1958a991aae1f9461a902303fd129e11481e30012310224bc2490756332c61a43659cce013424b8ded150629841b284070812039c54e8a9318e20e2c6518c870f6a4054290854707b622f4066849b81a603ba24bc3651b4a0cac52683fd108e039c54e8a61071601345498497140a03fc8ed8371143e3b0410b8a73024e19344178a950402416c1008ecd1ca2118c1a044978b6629841b28407081201345498c71038a2e342a48547117a3d7c2138e9f01e912461f18c4f23b203d2213cf5f101203d41f091d886cb0134549832b149a2dcc4388a830c9a109c51b8127140a29840268a9301ce1182093c0ff1c82174c25192331c660dc420f812706ca05546ec4461821a3d7c06e8792884f039c0268a9314c221c43268b731506310c06e879301ce2a74530838b009a2a4c19090fd03762dcc4378b7d0a9e31c408680ad8d2a00143a24033815a00ca195c32b14c102c65be83290162001434a44038d6a12421ffc2b71d060e3c4ee86b103f60e36409882886c70c9c2d2419b908e01340cd435d86b2195c2a4435986a221b20ffca990d7207fa158ceb70ba507fe0268a930cae2a643e3886f1cfa1d4c5a992c105be110c27688e510b9069e37886f50d76122a050c4630d6215c4597900b0402080c0fd80a10982031c404924882d70b7c4ce40cf8ade3e5a05cc4131729017e05485d6809b017c0268a9680bf02e402f816b1f85013602f80b90baa01340b587bd1a1e05ac02f804d019e28dc05c8b89104a069c5a840b98172013453080e7153a29cc12681fe8173039c54e8a61009a0e2c60580b915c509361c5805307c63a0c06a834b104e0c9419385ad0b56118c22a816d0b1210dc4688309040909163de8825064a0c9c4dd89930ddd07fe54f80e7153a19f4530804d14e6399c0d7c38b15b2061a0d3c0e7153a29841c5805f01ba03fc502824d084e42aa067c0e7153a2984026838b069a086419084071d060d6406e80cf06ba2a5a067ca9f00be05ac7e180cf14e5061e2318025205a16b42d480cd012a24b2067c05f02d620bc2e68a950bb2118c012902d14090186893843480bf061c54f8e6700c2017c51b8a6101ce2a741c580cf009a2a0c84d832b030e19f456c892d1936324474f8c0f10f2118c062824d05620d0c53981af0bc6287c851839d08c2011409981b701ba10d465186650d85018602f8a3714c2039c54e838b019e0134541909b190e015c84e8061152a22ac3be8465202a287c3fa80a1205a402c2d687b3152e03345cb80950e3e29ca030c1871235017e53080e7153a0e2c067804d1506426c0c38a9f0cfa310c02f832101d643f40d3824500c207fc465424581ce2a74530804d030e2a7c0d38a830716033c19090fd188603ac7ae909b0806428c2a481ff905e2a543be845a834f039c54e8a61009a2a0c1c580cf064243f402f8f5d213619f41f788cb039210d485186c2830f0134067838d14c22a0c8cc8ad113760912067c0cf009a1fb4073887f105e) (ReplayFast.packedGroup 6 0x65c52e872f008a178c2c3916313fe0e942a9855b0b1e05da1dec1d10bce1a9a0bbc9ff0bc605dc5a985bf14d2037435181d11759065e018839113fe002c39586d900a6299c6f98177032d0cd62e280130afe1aac0e88b0510d2184c1b583bd0841065e3f6867d066a208c0498d73032e0dee3328c971a750cd66098cf3210606748b5819682ef11ec89583a508ae297a005c39113fe014c533872b0062002c52e817708f612148958a5e82ef0e444ff8df30e5600c40bb83338ec6297a0bbc0310e560dec36c839100a6299c0058a5d02ee0b445358dfb182633cc0ce83be82ef29ac4ff837714be37ec6098cf30cc606743de8b8b0dea1af488989ec80170e444ff8df30e56014c0188373001605dc199837714bd0cce2f1804501b2004c1998453066a422c1ee85ac866b16cc41188270af90cce2bd84e50e52299c5328b9f14d5002e0298a670e5637cc018839113fe11ec8958a5f090e178c0228a6b0b1e002c35886e90d7a29943948fdf09c6114c2b085a90b5a1fd49dc851f15b9002e535872b00620e444ff800b08f644ac2be400b80a6299c3958df300620e444ff847b2256297c2c784870bc60dcc02280d909620c9c191832506660cd40058a470b5616b448584530a36119c26e8b7519f216042bd876114d247cc009829b024915f68968a5e8623194c2be42a385460c4205bc827016d181e32986068a971f5c2a540978d1a025a288c76b0a2118fe03391228be717cc33d46158be6192200cc5f30031142e2f9850a8a0f17cc283404d8c2a0132309c6130099056e0ad804c89ff13fc026463d8c8201320a9c153009905660ac804c89f313e4026463b8c7e013231cc67500991846336804c8c1f19ac02646098cd201322f3c63d0099171631d804c8b8318e402645038a0601322cdc673009913d627a804c8a0b141402644fd89fa01322c6c01d09463c1204ac51b012901ee310807a8afb1ef44a5421b8012086a0ddc37b037515963db90908ab3024469245298f56180a26fc38b15b1042e2c8810a89870e2c30444ad8fb61632234c7110bcd0dbe3888c8c867b1cbc42142e9826e1c22156c5d5233d09ee419864684f34f2c2e4423b92aa19e20f9d2030cf1075622584c2838f069490d41778e5637cc1c889ff00621d8c52f8235008a014c1b9836907fa0ba413d8c3d213e0132029c39113fe00c46f9872b06e6014c0bb8a5c80a701142f180d900a505de1b9872b1be60e444ff81f306e61cac6f98177038e3bd443741c78e561ecc0318e8a82ef0dcc1c889ff111612c411c8177148e350c7c08b63055a461c6988feb09422ca42344177875a03046a140538472011429440319be61cac1b9838b0722298c4ff803114ce014c535888b032a222c52f823918fe29a40bb80dd01f648945eb85c082ef08e45b8836e825b011438f827880a71cac6f9838b0062299c11c839113fe018c49a86a9032a2dc48024031871600c402981c714bd014e096838b02ee29747df87cf00a5071e1c5839113fe298c6f9872b23b6125c1fe878680a704b41c5817714ba0e44395834d090a34ec60988230b3635cc64b8968806304b4029838b02ee1b9c1c889ff1be61cac1b98c990062156425681c71f02476c3c48496838f291c03c8a6f038e17a2018c12d00a60e2c0188a6f1aae29a40e3c791199d00c6096838b14c60e444238079148e00c46ab86190dae29a467a8b12825b0e2c0bb86e7072227fc39583730c9a065407f85d308f632640ea812d0ec2213c19e85ab06da208c684412d82ee1b9c326838b032a1cac1c889ff01fe37cc2e98c9908f6014c5318b530c9e29a40268791187a183c57b863f0632215c4d140538716298c0bb8a5d0dce0e444ff8df304921cac5358571031e03fc096864d0ba611ec64c8cf119a212ec25f845f007e226c44e889f122e23340ea868b0326071c4d2805309661e320eac619095e05b6307804c825b1cac1c5839113fe05dc52e8a6b031e03fc53185710dce37cc1b98bb7198606dc30c816d08f6326425f803b196e04b42e28d6b095e0646308804c82db0e2c0bb8a5d14c629ac5db8df304920e44661816d03aa06440c789ff0e561e1c24b41d58ae2071c46588cd113e00fc2b284c10d921e743e0823a831f298c52f81951a763efc7b48bb70f821efc0c786c882ef0e2c1c889ff1be61cac0eb819502ee1cbc3d041779be61cac1c5839113fe075c3c9838b1be61cac1c889ff03ae06543d0877b1be61cac2be838b072227fc0eb8a5f008a06541b9808f0b1e3e0c23d84df08a6326c2d68619095e031419a804d025a20a40ea81770d724a6c534477b8f3237cc395823510820e2c1c889ff03ae06543bd87a1999a29aa3bdcdf30e560e2c1c889ff03ae297c3bd876100f21e8420d8a468f432e44395479987160e444ff83730e5637cc1b681d70f2703740ca8ca314bd14a638f8b6304f214a46e947898366156442047879be61cac11a80ff0ba62d9c5b0804c8c2f185c026477b9be61cac1b9838b072227fc07d877b16c6299a3bdc72b07160e444ff80fb14c602341b9858f105e29943588895009a384452394210ef629a237cc4851f7a3c343e787d10df11dee3c8912f00261dc620d836a8a5f450c0264279847214bc13c90c71a851d8e79a84cb046a125a3b0c603071629ba24bc0ff073a0db2006c00d092d)) (q (ReplayFast.packedGroup 6 0x69430181c3071a366c20d814f02da0b642f241a58262182c386860303860e340558767034a1b941fb85390592023420d8361048e32240a782c70bca0b640ac42478896075437f847106e2131412343618e1a018c59192a903aa206a164c70d0d522c8c8a88be91da50696098860b071a0b240d286a903db018c0f691a8834b0e3409882c9011a07bc0d242d98c420fa20d2c08f07ee0fec39890dc83031c343548063164645445f492fb0942483a0bdc0130d523d62098c1c30ece02ac43d8869071a04c42c8858f0bca18243098f351ef21aac2c291f30fb104c60e18767015621ec434813107e21eac14541318ece070c055887b10d20a341c683cd108e1a5c0d2858500da47cc0bd8181030a0a2c191813105b21ab436c836085b30dcc6a182d900c50dce191869282630c8c34b85870be2211c291813106da0dcc349c39d0b7f3fdc2ed437386e61ab41b0ccbd23d904c637386e104720d84098882f0bb600442d1452386e20dac12082390756004c025812f0d2606d20d2c767038602ac43d838d034a207441086a90df63fd435581b315d506963b380ab10f6070c434828d071a148c18b8013034a06cc0d88c2a834b1aac0d181a51855148e3b380ab10f6070c434828d071a19e43568c8f06361c3438b8807011a48b412085a30be21dcc3ba83a30a4648e47ac4523908e19f42f985bf193a342c0b8892c87471aac352921b025642b2146c0910afe1f6c40e8817058a1c6418d41c3871a02ac3b38619038615fc3c3887b0b8a164414682c3095a20ca146c0ab071a070c3c386790746171434b86190c8a148c32e85e510f60a342c8884723da17c410a8fed0bb5148e2c8869a87471d4405587870c8a21ec0e186970ece193429182bb058a21d41fe840107860a2a161c091011e1f6c38691f516462b6c40d84a105860c6a146c08f0d4203fc1d141c38156070c32686190d2e19e414686090ce21644418838d0cf2182c4168d570b910a3633c80ab071a1a5c0e1864d051a17942c7861907d220c634d864487d319e434b83e90c050a36146882a8c2b100443a42f980d6019c30a41c39062070a146cdf905161cc4812815900260a3418a886d0f661d4412082f887d3197442783e913661d062cf84f28387070c2f2858f0c321a5c05586790c161714322865d0d3718042ff81390e8221d41fe8401204a0a2a0e1c38d01561d9c418860b106a191443d81c3010a41ec34d85d5102e207418c859c83873cd42e2859110f6168c30c83a3038520d62e285910c3204dc419c7330b5111462518450906320bc3c3c6190f0e180a161cbfb05861b92416c70d138920ae2e085e700d9003e00780128f7745042f847a182b2184430945298afe183c355438d8cf21e8433b80ab0ece1a5c39583211056182c2d187350a5217143b9877510f621a41e68e8306420e3c3dd838c90571cac39691eb114e1a5a211c2bb062a108a3d0c7e30f42180a408c4130a4120364b785e48fc718843c347dd80f20a2a227c44f1ee11f66304816d0c2605ec8d68b890ba6113c64c84a50a111f2632686128f8314a421091ea8f7707ec4f547ab9c2220bc39a47a1905e164433b8735197d1e7675086128ef7185c309852519511636009815d040e1dea1ecc58d07b22fe20d6c23917a5053e0a782c7094606a40d685d28f33085c44847938e5a21ba3c4c73b1aad0a1e16d82868eb314343ac8e7c8f0f14fc427467391ce259a055c0ab0ce647b23bdc15b07951d6613f91f3078519ce34b90ff0d3115e65a18542815702ac33c86c50a521dd43b986990af2259c33985c88e5321bc3e6870998e22df42a446a3811a07bc03945798cf21a5c4138699081610242bc852123ca0e3a2bcc7cb212502ae33c87750ee602ac2e487510af2163c2f286a307fa1a5c39687090c92176a384c0ff23220dc2351c0ab0b92259c33c45799f9a19e209dc54911ca1acc58f8c4108862d4a055c13b0cf21a8c34c861b0b22193c3ba87730b56352c0b2841d118e16442ff8d4b0e8202ac2bc81408d4719e435986a30d9b44b42f246a38d8a04ec14585290d9a0ff4351872d0daf049c07f93770cd91a8e34b86a30e591b3636285290cf21dd43b986730d311a8e33d866d077519ee65a8419048219d61d583688ce71a5c4378b7d0cd61ecc3e681bd071e16fc798466b98e22294437464981a60e247418cc700420e3c36688130b590f6633687dd22a10eee34c85db05071cdc06e8f5e82771b1433c85290c161dd43b986b30d320c8c335864d0c9e196432b86730c9219e409d83b307760f6457d413b875a19e414182850a920fbc06a83d90e3604e409d86130c2e17bc31d843912ae16fc1a246738ea219ca1ddc3bb0ea604e427386168bc317842e5467399f61a5a336c6390b36004a335c64910e119a62c78fcc8c93100434b46419d82070e64e85f0837b070c0de879a8b7f1cac36c80630d5904f61d983bb133204f22c0c3cd076d04f609e85488af7283c0e28aa68ab729ac4ec8a688aa72a34545876b152114a633c86470ed2168a272ca8b0ed22a1a22bc5291425108633c876b0c8d0f76311898c8667122c48789130bae088c23a428f939e0a3a013c23f004d065e29e909d0eb222da0bbc7f70a321fe2029c2ad0025002e018872b1be60e444ff833300621cac6f9805314ce0e444ff800b0b66) (ReplayFast.packedGroup 6 0x278c7b38aed192a3a9c00f824d0abe2f4437f838f125a067c79a893711663a7c50487f901ea034c21581148f7f1b4410181fb037d1dde1d687770b2220bc3d447ab94d650c4520886f0642229487e8e83071d1ea655f8ab10f0f1acc00b477794d60eb433e8847003e20bc53e8abf1562118c35987e5174e3184456801701d224b237fcc951d4e067c3db87a885df20bc1d6867d108e1bfc00f87ab0f0e164400b88251d121acc177865d0f6a29a415a819b1d060fba00bc7771052005c597833b1d611e1e00f87870d6629a453d8abf049a06ba3d5c6ff14ca2abc53b8a8715623a347b38ad10f6a1ea64dd824d15da1e6a3c3c7770ab6005c5978463056e49cc952858f0a3e11bc49647778da2080c0fd88f5037e300c53d41bf992a3a9c3db8b6f033e06fa37fc5a30cf217c461d86468abf29945578ab10abe28ea37dca5327aa3ce46fc81390f910d8e192836289d740542758892888740540fc4007800e110c44946cd9b9a297a2fec153078917ce49a85da8abb0dc411c83aa89d713ac2eb41b38366298a27dc4fb0eb9013627e831b009909de11a8276876b17a432e8a5f14962c3454442fb8cba297c5258e89079e100470885fd076904b61ce812c818303ec0604291883606d200fc38b0015006603691f3052200641e18609003e14240b641bf850e2c9a0d9c401149d06c60df842f08620bec0db8821103a1aac2ae85f320f606cc0d88c6881c303842cb45558802295a0dfd09f14bd06e62178431037206fa285d09f15190f064b7886d0c9e2a1200cc291078201cc00c445188a2142c04785551a291b265318ed117a228e219fca4f067e33ea34dcdf91d1d13fe27f8a6914be257c53544ff89fe2a2c5468447888e292a27fc65d213e37e4996895f14ad097e27f825e8d272a2c51a855f15191a1e5b0909f150919ce339839716c2298a339cb61140d199e5358cf914c9190e35887bf1695145e1e691f3085e10c428681bf837e1b0a262ca650ab61b3a256c1a910f603b482b82bb8c9a3b5a0d4c73d00d6145c2e4882f0b4606a438b918d0be106a639e882f098a20bc25682bb0516145c2e486450f52171443d88170f661a5c41a81a90bc913162c385c6895b20bc15d85c50b22052439e84c48577145c2e285910e7a20bc39a863f0c8a1ea443d882f0c8647cc2e485c50b22186441987170b0e12b441082bb0249145e32287a910f6199c2c385170d5a20bc2d1873d00d62222337c82f1a46168a333c82f01db168c39e806b0d7203b231fccbf0ced182e97485e4876b4d841da8a4a8b8f01ac33c85f1231a168a291c5050eb90dce1b98686898b1cd441444bd8bca1cec7c244979aba125c35d85a4892f357437886ef044e264a225c5d912b20cca1fdc5d906650fde6ce886d10ee21ba1f4c61102d9098e281863f04c50e8e03e8666871b1f1456b43739b3a361c43687c30d9107b63ef81ec866b0cd43ae43618eba0afc19ac4fd00d90cce2658c72863705647fe809685cf1ed469b854881db1ccc36740eb81da03ac2f7418b82a63b3c0c580d70a0a0132164c03512310a8e281816c84e32d442e4426582a6184a131c82b04c3140c12fc60f02d904d632c865710d61fe49dc9153026a0a8a123c4fd02d907be3de86ef105233342c9858f0b2a151432c833283db140c3ae41cd82a60132035c06b0f81070e24385888353197430a41a59c3242a20a1c5c502d9024630c90a50b89003ea04800e80d701ac3a88091105e19e430185c902861a5a0c0c54516a5050e3bb87790d7219cc5778cfb10de21b403e8541025726cc41c811f897a1d4a06cc15b0c25024603585c903860e3405587670c1621ec43480d90122047c307855d0cde04c40a1411f8afe0244047887b0d561a9490d811f025608542f1833502871eec2f240d980d61d9c055860b10f6070c43481810fd60364098c587103a205c162872f06350366035838d0156182c0c087eb00261d9c0e1887b0cf221a42e48697026203640a185851a56205c20d827104c20da20a1c2c5079a47cc03681a5035207340c285db04ba097c81e40d98ece02ac035860b038621ec43481310b920e340c087eb002619e41e686b90d2e2d5c40e858523e60a2c0d281a90646176c131826501b2050c414418180d60e34055860b0ece070c43d88690b46172433c811d02620c5c11a8767023a17c443d808d10d20f3434b8181035247cc1f987310b0a341c1d183690c9a0e74659901b0b8e17920d4c6b905160c8c0d285db092e1b320d2c28b06463fda0c0c5f110f60f3441088190b0a0bdc8f9828b064620542f291db0b7d04c643d85a30d2e1ab42ce801b23e637bc145411d90f6161c91681310356207417a811c826321ec2c3922d062e0b9c08ec58710f60dc41b483ab023a40e2035c1310c1601ac0d4820d0d5a1c3436c876701560e340c0808d03de023c0fa81a50c060494598828a835301ac3b380ab071a04c4305870d030202340f781a50d2e07b43d9808f024a0b620c0c6a900c64544009857f2042206a035c1310c161c341c687670dca06a441682c900d606020d4c1310c161d9c301870d0dca0e340478945035246a411f82470fb906a60d2838d0d2e1ecc1b086ff19f60a2c20d83c503520dc21b0c1310f661d9c305870d0dca023c4a2838d0d2e322412382d999f60a2a123c08d0262))))) (q (q (q (ReplayFast.packedGroup 6 0xfe417803f10dd0a764bb86c30efe06e657a87f88317171407b8fa909d103de3f087df00c3004c0ac8612807f0b8c07a87b301ee00fc092806100ee205430485c514a205ce86f8612824b0e541cb8381144628243b18a3a80c30b8c1c680f501ee00fc53b87bd155a16cc3e287c30f66018414484a3094a049452887c90f2e26644e181b90ec62822092c8710c9a049c5048517024a0a6c14e80130836177a030c38d0b661f143e187b31476018452887c901621e5c40340619f5207443cb852d049a43f41f7403f8b661ecc0b98077102a18242e286130272449c030801f007d018679c8a48807f1f0c3de843500c2243c486803e80c31fcc3f88ce30806300a01fc89b00c2118c3f987f1061213046018b4f007e03243d741738f8a1f0c1c687bd0f660dfc0b9838b03151f2633e89a8831714842d9867d031629244d481698b221c4c4cc89810862188c0b485aa82e70e2c23a89250a4216cc33e818b14f221642c888710c9a049c500871303721ddc0b980d08eef0a042dc47138b2237f22dcc5730d861fea1bfc7c30f8a151c5a3838d0a421ef43d9867d06fe0e2c2d9818b149229e45198329135216442e3437f8e561f0c3e28547168e14841c685b30f7a1ecc33e818b14f228cc7d481d10b220c842e3418b88c626a42c88797260a0fbc14090fb1d2503de07a82e30f7a1ecc07b818b150e427c42c8a511bf219343bb8289955a3d443858199847216820c5c0f505c603dc3d9818b05122b4452581991bf10a2603b8858831703dc3e287c30f661cf433e8847071a062c1c5837f11c614842c7909f21360a040d78a490a62260402b8465051216b438986ce831719f40c5837f90fe29c20c5d09f10b103de3e1873d0cfa03dc017838d0316294453b8a8714760ca46fc83810b722362017c37f070200ba1bfcad11469062e3e287c3071a151c5a3818b149229c4519832906fe0e04690912d213608747f4418b8f920e040c58a348f93148443f887903171f2451740f78f6603dc5438a3b213e3ea42e284e9066a19341f98d6f0316282207bc7b3110201dc0c68fa909d20cd430783f302a603dc00948818f8a1f0c3d9867d110229c484f8fa916ba13a2440c72b108e21fc84d909f035d21fe2318521135216443cb887da60a0b4a43cc58f21363ac4140803310b71ebc601433595d20cd242ccfa909d21844307885780260a6c428c4191611171e1ab882916ee3fa412485a083a31824274418b83a2062a274c5c5028613f428291f300da03640a98ece85c720bc1c588470cfa03d439e84e914ae155453e8b7d19f621c455882e30b6620d42e38193108b24ac21848358f1633ea171ca7d16fa33ec558846310e21cf44238a8d2136326c33282e30d6220c60f9878b85ae3f8a274c0f509d20ff42059431081248143c5882f14fa19f45588463106220d4421c86d126e151467148358b6619f423a8925106a210645b886c906b2ac4231867d0b221e5c2bb8ce308f644ac419d02d141d20c64238a8d257a420c64d896f260a11b449486370a1a47cc2fe806c8f170ff49028645108e1ecc4358dbd105e1ecc53e873d1562118c98f807f03e62504358900b19662cbc3b382b7151a1e2c3cb86090a460362274c0f509d220bc1c5886f14fa2ac498f87b30e7a19f442388310b6620542e387b305a21f4416b82e109962ae42178127079a283c0be8a29047236ac9178013024a106c14e85de906329f455884630e7a211c546850b2136326c2e282e30d6221c455c864d028614147f58c8b01b113a613d8a41105e1cf442384e910de16cc5588a7d0e7a19f442387b30fa6205498f85c6902b063403b86090b8a10ac30982a309fa054c0098ae924a601b23e9cab114fa0b5c6c490a1104a209c1718c9c8b8f118c03f81f31282402c080878b0f2e26a2274ca7d1562118c54692bd2106426c64d82e3104a1ac411d886e85c72ac453e8b2f11ea24fc87d894e84770b8c6c481f389d21f4a07ac67d01ea171c33c8a6914f62afc52a932d10e221bc4dd911b16fa07cc11d89bf144e0e541849245086a42841e89127120211b422f8197119e39e40e4423b96fa29a44dd886f10e208ec51f8867065243542a485b9102a02c422f8807933206e22dcd09b0b723f3c4c041f38cf229a44dd8aaf08c61f2440381f3144e0e541848061102907ce5458aaf08c621bc3d98a69047224d40f98815224e10d43f987f119c6300c23d932a902b2df44dd89a90a9216443cb93051301201e5be886f047628fc433832921aa02c44d4854901be16443d788288f93118c5be89bb0b1e2b4498285ad00fe1524290828111d61f067498c031c361c4e4128f730f5d06b63898adb1d2e0bdc0d647878b22197c38e862301a1171e41785c68eef3fac0a145c781ea171c8148ea718764d5a2e3c0f50cfa211c5358a7d14ae1554558887108c61acc47a8c6119f61dd43e685c70eee16442799305071d1dde2d9867d135206660cc8f388b8f13fc95e92a5260a24b207ac82f01ea171a215c609028503d607a842b105e2aba37fc45506c510ae07a877714f629a433e8847049a137c0d7879700ee47fc56a40f5905e03d2177c5731c5503d63bb83ad01ea1644177878714ed0bbe3cb89e3192a197c37f40f58eee1edc17788470c1217140b684e701ea35fc53b40f58c121edc2d9867d1876) (q (ReplayFast.packedGroup 6 0xff42a38c2b1672037477f4245a02a1f940df41df83be2a2c5468a871d121efa0efc0a903be29a4532858f1f9a199c1928203037d077e05484b1012e2abc746801f0f6a25842af8ea71376151c1fe889f25d612c4124812d141230ac02180f581a63d5a04bc0f50b1e1fdc3fa89610602427404b41af99f23f340ef81be81eb007c071c4df0b1e1f143e18ba715a20e342a3852107b60354066845a815329ac55f8ab119ee1acc124801f251644b45208327025a283c5b580d308ba26448a38363066e072c47880e2812f0bb44e3403f92421dda000c82f007e191c2f8869701ea168c00080a907fa1cb4205840108120a2c90281d1012e17243de86b1173a2cac241847f064a0c9c2f740a9807e191c05482708193171421581d10c12184c151850507e20a540ac801302b60f0c17b93868153000401f85a30e66191c2f886970dce032414581af01521bca0d7c5c50c1205ca054c67d0b2202a43b1902d0bb5032607a86e7000200fc2d187330c8e17c434b867d019202a404bc1af048a1fcc4ac868d012e132c1e2812723e60fcc06d84fb0f7106be20c87310fbe12941b340a98b2219dc395832101521b3c5e285a90efe1df4330865f0c46192436189bb054102a635b86b501822df44dd80771886342c05485ee81832df44dd807706ea2242000c03f0b46191c2f8869701ea179400083fd0e5a100414581af01810aae9878b2e835f062c122896f0f661d747f581af00b509165748ae11aa20f141e1814b010e1d5c14d801309421c040d7c6df1a861682000c03f0be217942d186470002030674385c8800300fc2f2909f007e03d432387330b4617940d7828b0de60004060877d0efe17942c7867d108e16b406a892d0b51030636785e5035e1a5c2f28b6b0bb6091411c839d16c603041b44245a11a19dc075c6b50d6e0a2c56889bb0a8e03ac5a38fe906bd06be84f818b8b8a062c26086110c1e3ea419a801307e6054c16a418787023482064c609031500fe07a803f14ba20bc535867d108e299423180c9048a372c5238fd7082206bc43682ab030e1c4c2c8865f260a1484157871c830f297c0c38a4685573f5c231858f211a326c4b786db260a148447e863705023ca20d7c41114d63f5c23187c310d60e34290805f14be06bc0c3c4630cfa211c3048f3513fe002c5a08e8507ae061a02fc58f1f3e328c758853100bd091653280c907fa29ac23183ad048a0d3490282e310da210c326819f0556267452f82df03a22e642c88a67205a0b4a171c34d075a0ff453587b31d221f0c3e2899d10b22c244cb85910536297c81684cb05a7049c4ff4245819229ac2318a3108261054122886d0c9a0aac16987130b22197c9828521071e0abe14087f7055e3a4a169c64d0cfa22dc0c5864328590aae4b790670316299a122ca31082a104c53587b30f8621ac2908fa9024a297c0e881af8e26164443e41258b1e0422064ca6b08c604944378b7d10e21f140648a47035e091438985910cc24c1429082d2848b21c43268a5f0cfa26a479a819d032627fc0058ee6835f21c45be846314620ca40d787130b22198464e93050a4217e4155838e835f28c433e83ed1351032653588710c9a21bc3e28e9116fa049452f8463035e062c09385910cc227fc75893050a921484064837e835f28c40928a5f14d61ecc3e187c51f5207442c883ed19d23124758854901521eba092c46314d61cf42c7908d213e3ac4982886f10e210cc74887c5071a193429088e303160a043e08a46807f20bc01f840105c603d4242801507fa102c2048407080619f41c2920503a221b4092865f14ee151c23a8521100e1c4c00f892508ba1ddc1b18e82824b48140e885b30cfa211c2ae87f3035e2104092824d048a1e5c8ff809f071e1b0c2a483e106260d0a420c4630c86201c42041af955a118c1268807035d157690281d110b61e5c2ae886d23fe0914126864d06f23cd41f0927e870b16cc2038409081619f451d8a3308c6201c304818b10da50b445b86b107091fce3f087df001e004c23b83ab020a30aa242c03f0802005407a82e3007e0ff4205840708061ecc3de87c3071a1024290846d117e11d4492886b0b6619f42ae8485146621647a784cb1e6a280438984910eed15766de8a3b155a0a2425184a50206003c23b855c890b23945bc84090816148420083fd0e7a118c90281d10b221c4c758930501020a043028e051805100e20384090802102c1fe8403090a294452585df149112163f9848514ee29c42c7896f0b8a130453c86b1167e110443cc54706c644b2242c7f30e7a211c902864510f22a1c846896f00fe25042608aad0e1e0efc2428825193e3f3c65c878c89831f843ef84c101ed21e633e8463100e21b4326818b0bbe22dc3218a888bbf118c2c785de8fe71fcc538887914651fce3f9920510b62a1c43cc96f10b1216e231880716ca13a2403c5910e2621b4982865f0a421b0c14087f68fe728ec51a904b08c6177e84693050a42145e14089768983184400944038f661ef43e1886b071a14845bc88e50982145c5288a4b14924adc201451787fa1cf442c851714ee29c4070c71311ba038465145178b2236f43cb85170eba139c7f586050512020475845178e7a2ba457083c50272021c90b8604898328ec51a8a332096100e2318eb1260a3c2c1bfc28110b5) (ReplayFast.packedGroup 6 0xe3403f88df155a29940c38999248a288c26d8a3b0702426c4c04187955a163c5328c39032e1fec67392dd09b628ec19481871052079c11541258f660384000812514d6297c5238e910b1e10cc1c683371462002c0c5433789b616da0c5ca5f0652219c255857c824b0384004812524021cf456884790cba198c0c587bd04f20bae33187c50a4221ac84d828101c5062e2c78a57157214c43e886b10a9220a447283311076175c22e8449070e402a092c7b301c200040928a8d03160e541c08a1d09b628d20c5ca4b08021f143e187b303160e340b487c88317292c200802f224e136c175412595a2002409287c30f8a148400f858f066e038a092cad10dce1cf452b85550f1622a2070c0e10bca04942d186470d2e00244b7818b0b921cf41e141b982ee06e21ebc5490a420fbc140846520150f0e4b0896f137642341ccc54911ca151c358858f202a20a40fc836308ba112436783878a2613c2092c0e10bca191c00480010f661ef43e187c50b9204940c543678f8a1f0c1c6852116f200fc232861f1ec602042d741258cba17242c785a30d2e01dc84f82b50e5a136c3568201070e405449987af0b8617ba070c3ad001203845328a5f024a25bc0c58a670d6230dc6f881df8b1e21bc219928b02d50496535858f075a3a443e187c50316197484f8433024a2672070c0090e7a211c0ef80e106ce2a1c00f896f03162ab41c2c44112c2163c3da89bb0a92151c1b188291d061af44bb85d712663a7c28f83fe86cf03840ef8009000212c41b3801f10da21bc4dd8ba70816101c1bf8a890f0a30dc04989ed040208c45a4437f89be1b9c0c5859123fe152423a85471226123c1ba88250f5e3a0c49980cd07de1b2c30f85ae86eb1644414836308ba112436985f71e210d9e00084b10cfa25842c787b5137614842a389210a2e0154982857308ba1fd4363836310510d7e0f2822881c3077c1d68009000212c43de87c30f8a03845438aad0b1e062c32e8f8300ee427c089c475000e044a070c7c50f861ef40708a8904f2163c56880e30a420cde237828081c31f143e187bd0f660eb439e84b10316164403b838d00fe239446f80e1003e405419b8a1d040224cc3d785c30bad0cde12484db04560c4e4488a3481c301dc84f865d080e03820efc00915622a3495e801f03be25bc4b0818b15721ac43778cc90885077e5588a8d1de2405456881df15721f4435881f90a4211b42a3928b1052422c45f83db064e126a12dc60f0025077e39e86e7031607cc204850a80130004004825b03bd0c0624e858b05ef132c7e1425b84b60bdc7458a6914d6156c52384b10cfa3a9c7eb841106250bde258867d05ee0c0452a932d0d360e6488d43018ed21edc19b42f794ae33ec8d58a5707321a6a0efc009000219f40ef869701120b620efc1df04b729947468cfb14a1077e258825b05ee29a42ad81de85ef0bdc5458a55265a007c1e788710cba1e5467d42f784b612c43b481de84b72afc95e890714ad095e5358cfb14ad09161368cfb025a27f20efc7b710da314c3fa853d0a2a15cc490859909fe2454287402388ba1f344d840098002077c2d984b10cfa095c61791ab004601ac2ad801f048a00245578ab7173e43c423d8a3f018e44ac50640c78efa1dfc06391370c9100263b48bd110da21bc17b89bb155a102c12486f1012622dc2a389ed0b222cdc0048362848b46ac6178ab115720bc46288bd110de2e9c66482490126102c4f640238002077c12b83ad09620c041718249235630bc2d9802314d22abc55b86d1186e07ec12d86cf173e1f9c878845d091608a44708912804746ac617802314ca2ab43fa886d16a2270443b88e30e9a2bb481186f0804746ac1af8a6700461644122435f8cfa46ac19bc86f1376102c189c7f518a624dc23289c686030eb48d58c2f0c8e29ac55f8ab11572007c4368ba720161f943a6874b1992247212bc5d5075a12c433e849d05420b8c035855b1be60bc417b8aaf144e1dfc3be83090402416c12b821700761c2c3d98e2b0ac2137422986d322ca1adc35a8adc85ef1edc3b4876d1d4e26ec96e840b0ff224dc4e342f1957e2ac451487750d6608045d389330da6263406a899085c733dc169c2d30d2e19e42d185650d590b4e6f982d314d22abc51393e709be41b410088ab08ba209435b8add068d0b4e3db87f7096a0c1c96e82af974e06fa150c49d0baa3f0c85e871f0ce2132c71f85cf0b164f6c08182f1210e0f2a0efc0010cfa025c0ef828789ca2a320efc8470cfa000404b806b003e156c25881df050e2abc746876f0eda25843da89bb06f2152429090991d060354469892106960c942b98e2b04090a1e2c787690efe1df423782718f6a26ec568890083bf163c55f8ab10eea1dcc80a89a708de0e3c496865d0e81025e1d684b103be30bc04b86970b46179433c858f0c8e02242e4885512c226ec2a388291b86039e22e8362812f46ac04b8a5f15162a345438a8910aa09145a8886d1382164405f4097a35630bc13887f7012e29945578aad01ce258475386ef0de2007c0fc84252221025e8d5896f185e025c534802314cd09c68d58c2f157e2ac455c8eef225a2cb4436832504061994867828712cd077e1d681df0d2e19e432385a30e6a159435685e50b1e191c34b8cbf0cee2b44367845d0dce12c475389bb211a))) (q (q (ReplayFast.packedGroup 6 0x6863ea879110f6256415f864510d247cc2c28b3502d71c640b34125905e050c0b581a10b8a0004092858710f651540c341a18e56515c32e865f146a2a242c8840709ed062e000872f0b0e21ec2e28169244e061c3078013062e160c40f91f31b3d061e35286ab2022184a0b5c16b024a000438b858710f6061c2e2826d1b8a1ecc3268dd7102e05b43d38cc0830f0bec6e2416b824a000438b81430b0e21ec11b8bf5002605a40b58187244105ae00081250b0e21ec38b8bf5046e004c0b4814302d6061e3d9886f080e0e4a0b5c00110f62fd440b8d0310c6365409441698b8a1e82092c72b024a050ca2b816b10de05a45d583b502e70f3c3ca416b985e39b4a16840710d650ac5c58a34824b050c0928dcb1b8a193417d85c502e60052092c143024a05a47368407146628ec50a846326d905a6000872b028621bc43887b30c9a05a484f8e8919d228d20b4c87b0b8a184c0a98b05006f21a41e691f3085e161401b414394d229942268a5e824b04947368407146628ec51a904b1d62118c35986d3067644b2092c0010e3221bc43887b30c9a1c0c02d82170286427c1894001905e0002089c6091e690386a188a41145211cc55c40c9a3b610641bb40c190da197c3308b37064a30d466489ec807f164432e8ccd1f061ed456888711376044a004c54706c62cda000c03f0c8e1a5c000800901c203040c385c90f7a0b642d181870b921ac432380c90b2220a43588325024a08c466a4125869a2e6419280cb80ee3d944dd89ec818300fc33b872d0c8e0004070886f0d2e1ecc3de85c90f323b5201fc01f007d01560b48a0a807f032c000800901c217542d9867d007e2994060834d030e299c74886b1173e2e648e5847b024a291c7eb93ef10de024c32684110ba222dc1eb80ff00aa1e1c4ff4125875a03248ff886f10da03d60cf816a818300fc5328001001203840658a3101ea2b9c52380c923fe16446ce886f10da067c2a485470182299c35882c11731030659c80c90b6612c437382a1091e286410080c106e903d601f8a3114ca000400480e101961ecc74883011daa2864328875f0ece0fb4100906d071a030649987ae813b18242e5403f807e000400480e101960274060935710de2d443d98125155903062ea80c119f621b432680f51a1a358207ac125057a2e0a060c7b30f7a1f0c0928a5327aa03d403b80c082d31d8c51240f58b8a1bea04ecdcb1b8a09b45a8864d01ea294451d8aad013a12e207acb5116fa26ec2d9867d1f86294c51e832921aa26a4060c169071900fe00480e10192000406585b30e7a12c433e91ff00ee26ec2a3889f167203d4060803f155a3d345a881a707fa085c1b4837101ba03fc50483ab01a60924857403f869a26ec8ff80770a4224842a38b470a9212c433e81a110da16440c586b1007e2e620c5c5910c9a2ce42d9848f031506868ff89bb00ee151c59c854911ca0eb42d984b10cfa1ef4247859103420d9c02a86230c0217fc0b284ef08ba16ba0d0c5910c9a062e1ba87af12663cd4365902d141503062d980c1147643c455640c1a2ba26ec8ff80770a4224842a38b47018221bc203942d0d622e642c8803f807e062c41440c1a3fe26ec03b8547167215243de886b091e28f41908ba706ea3a0c621889101821ebc06f821c81eb0024070800101ea061e09287b318421fca092c49d1eb20bda07ac0e1000203d49b18a3b0c9a101c0ec40f58002002407082a1093a032c06489bb23fe01dc29089210a922de41d685b3096219f407a87b306fe21b207ac70b0ca21d7c3ff87650ece058427385b90b22119430f874e819729ac1c58ab114d6000407080cb0aaa295c2d9867d1bf219347e18ab901ea449c42240f58d6221bc3e889a90b223842065c0e10012000406480cb0a6e197c436887117521ecc1fe943115723b0418083ab001d032e065800901c203242c88ab10b660004258886d0c9a198443791d30812151c5a38b391f862ae43588b9d186e20a46898c1706bd032e0708009000212c43d980f5102a049455c87d10a92151c29088c916721ecc40a80c90b222ac42d9867d0e260684514821b030e4c14311845d0b56032c2d241879562061c1f7810d130e07242f541a1819216443b18186819307443cf80c8830f2ac4358883301ce20a2092c001001203843d98ab10e7a1b9c18081f317aa28a207aca4128621ecc558800101c217540048815024a2ae40c380f51451020e21a80830861061e0d0822101ba2e6c5d9915c824b002439e86e7037607ca07aca4128620a8455c86b11f260c84450882881d714ec29e8f8280af0a743be8976807f14841eb8057007d038607080f50d2e0a2c67d80f50bca038432387bd0f66168c07585c90002136c37940eb8c8e1f0c34b80eb04921bca075c58f0cee0524075882881eb03840048001024a061c5358a6514be291c2c787b50a6221bc1368fd708660ff429080f514ce1ac45ce883b066215f207ac89b001616dc2588249025a30ac02180f513fd061e8ca873d030e095c0f38a4b28022a220f3ccfb15a225bc4dd908d0732294a0c5c35f00aa0bba0c3c18719f6292a0c3c4b10cfa33ec568886d10de295c33184090a42226c490851700aa15cc71587f9142e010c2148ee3048904960708001024a2a1c7a68ab10f8a1f0c528935714ca1ecc33e8ad11bf2) (ReplayFast.packedGroup 6 0x4fe2e2887b007221a48f9858502d2061c307811d002503b62c2813f003e1614076413f8e5e06ac0c38817062e183c3f540ed985e03b41fe840b081204fc32692ab029321b46ab8a89024a44b209fc61302da13d49ba41258f9621ac3e3867f0a8e2a247cf836281db21c4612843080470064000802301da04940a481370b2204fc0e88aaf14a24d5c67d83cf064638443a483b283a316440c5890709a9062e4a48a54827f24d400f813f14a228241e78c08827f16440c58401027d062e5248fed13f905ee2c880770e2614c45be886f0d661f3445288290a8e152419885a51332117421793051b860acc1c74125800200640768023024a05260ec8a68824b03b401186e70fda05ec6f9812526ae10040a4417b847204941fe84011496197489f8ca2824b164484f8e891c22292a076c02310f617140e980ed0c1210ac79a8613089e3de42e98529020a05ea076c02301da29a45328a4714be0c8c33440ed90f6008c2e281d301da37cc37387ed0cfa005420083cf0646049467d8b7d1fc610c416b912713521cfc0f94125824a0c745284125824a1acc66e8a26824b41b450e9071225903b62e287190472018c38386a9089e0fa2011c0ed0b22008c5348a650d66049409b8a5d08c60aac59541258d66164452f80e7143208047e68325064e1f9436983dd134d039e03180e708361aa2011c0ed10f6008c1fe818b024a07441d5867b06d2003c26592a9047e15fc3ed82c7103a3de443086aa83a3085423b418b81da008c204840b07fa007c2c883ad0dce1fb40738149150e2abc32e8f83194603743da841f26ee001c4b78547058e0d8c09c912d0e8e18120a4c409081616440a48a8b0cba2d0c0f9886c82931acc0a4820120da1dd43b98ba70da6117456e899082931acc2048591143a44b432e83270f6a13ac15a40e790f61c640318239196a1aa43838371200a15a47fa900d204a19142f64023803e164437387ed0cfa427c011813700ee21bc5be88710f6619340318f3501ce2abc53b8a2314121f34816883d0a8e11542fa40e783d2080475581f30a8e3f3407392788047427c5438a8b1d1204fc50e8201174e1b4c499807710de2df4011413f96b6018a092c719047241bc4e240ed90f617140b486a900c600e443483f123e60a345f785850036506c0bd82130dfa131c38a84f90a6900e60b485c5160a218c0a982d504b6184a00cc00100721cb400c882f0cee0c8439587910e7a1a5c43d809d0b92049414583cf099a1ab40a48d21097225ec19582270e360ecc0768d1b027e03c470d88e9117d0526145867706421e441d9821b04fe184413541258b461ac41908b2b03cd03b632e914110ea17c43d985870e5e205a04ec7910d2e1f540d0875f051609fc5ac4019905e00e433c867700021cd400c85c90ea203b4145809d095a1792076c0390b9200040d4872d10f604942f280ed057621d2092c0390cee217c356872d01da21d432e818a803300e439a80010032052404e85e51656074204ec1492259006601c87350cee0c8404e85e51656006204ec3210e6a44b201cc82f00020494115809d007229945188a670b22401a09ec5d50f223fcc156833280730004092822b013a04f4395873d0fda08c46e58d19047628ec01c8a3c8477088413688d906ae1bb4375859106a508c604e872b0f2221ec7f984cb046228ec51e85910d6200dc41483fd0816102404992050a8e19141b18ed708ba0aac51942318e56101c01bc79110f621bc3d982bf0c8a00da115c001027a1e44092887b0faa0684735875f1b9609fc41782750e321944385847b002a1cac1158a6514ba2864231820112f2405468584591ce638c4671851915b908ae00a8d1916b1088603b815ba10222a209ec82f027a056c6e58221147e259c51e4221827a0004092809d02b630bc136859118b22eaa09ec15b1b960494000882f03a2346409e8a3b1b6e28fa09ecd190e561b9c3f6826d21aa42043d988a91dba04f40ecca65148e1644483413d87021b9c1368b7d00ee0764412908111521acc3a48a5114ee1e5c09e41d987021644414832914aa292452887cd08c61e5c5978549260a43ec1f741d190f61714304842b0c26074c22781d10b95074e69589e882b70004417812502b6027461781d319d228c20e9cc2f03a628ec51f8a3d0b221f1c43680c10cbe1984664906d0a421dd43b9817901aa0e3a0e9cc2f19d1027643d85c50c1210ac3098ed7193202740e8c5d30bb231da0adc001105e049400c81d102b629a453285910d6632fa0adc40702b507461748a33147628fc23186b30b2216b4369833b1655056e373872b0fda21bc5be80770f663b742c883211052420445490fd1d061acc1bc879714ed0066000887b0b8a18240b486131efe054c0ad80190b0a1a9435585d903a50496417812503a20764000872b1a32372c5be88710c9a086c84f8a351512164427b421b8f2221ec2e288690f3a00520f3c79110f61714026913483b3000409287911fe621ec0e881d907fa50b4902864510d247cc02681e702621ecc1c9896f0531079e0f38407064229942808a5e83cf28cc8a08a3483b3000409281d110e221bc32687b3057e13a484f8a350f0a33a20e8c001024a1cf43f686e70342372c017cd190e5609b45be802f14be08ec518402f9a321cac01781f305ae420421783cf145d)) (q (ReplayFast.packedGroup 6 0x2c000876700370eb417183ad00362a845588e8d0abe31d411c8b3d14ed006e018801b14d229ac3338203055d006e00d84df0072015626f89bb18e242545d385490e8a20dc8f24039855e2a9200dc249154e2afc35988f51806055c47d8a0e801720bc01c859100020eb400d86191d3e16ac1e0868700320354746840b02420a1c0054039905e000400d86190c7a18ec03682a515e21b9c00590d7050e30e464d8c931ede194c231845d01d60e3c3068f828017002c00c401b80021a4400d886923e6143457880190016435c143858f1ede008c55f84df04e1008e32987750af20e3a00dc0010ece00640058af080333a2c861400b80320eb41718249001612c404b812d11f6283c5068c7f1405002e00590cc80330eb439581430abe1a4c2c7800b012e02a46ff8f6f09be31fc1768a3f1a6e228a005c58f05fe124c3d48dff1ede33c432984808003000400c800b0d2e008c41785a30072006c1458323079e01546f786ad0ec616fa02ac28b0b921ac4305401b8002002c0118039105e1e4400c8ff30036015443d886923e6161408e84cb1e6a061c355921b038e3fd40d18d0706d60974410401b8002008c3c8801a80ab17943c88ff303ce00e42e4869710f621a41e691f30b0a1eec09887b31ffa063402a85e3013501562ed8ff70bca1974193832510ea102410d40398d2e0684145840106460272011c00b0cf200040d4806b0d2e21ec011828b007217243a880550c2a193432e85e51dae19bc2f840558cf21d440d4806b0b921ae420088751e721d2c326813909ce064201cc00b00460a2c33c803900161644423890723d900e6005828b000219e40d48697003221ec0e9882f0b4600e430486131e6a37bc3ec8f790d5a21a43fe80628073002c41787350c15008e00580010cf206a40358019108e20bc8f6873500461d4401c880d023a015201cc5c9108e47b4417887b027e00e40e881690be221a42c2818720ce179430480c924361aaa011c00b000220bc39a884723da01ac00c8023026e015660185f0806f20a498786d4804720bc39a884723da01ac073906d0d59006e322886500230a540f5400b80020064011882f10f6004400d803714ca299c523800b0d620c8c0b18ba71c22080c1008e850b22163c409838f1432171452f893f0ec6182476b8b1c806f000400c80230022006c39e87ed006e01dc02a8cc91eca15244718015080201be19183cf1dd6301202ad3d514a620d445440378f2221ec00a84011bf233ec32687b31e5e03b200dc82f0f221cf443d87ed108e079c7f9859100362994533800b0d624054414871302920244193886903820f348f9894f05660adc2c28b2f0da60d2c52e845d01a604c42c489ff127a1f5c09e85e30a56286200dc01f03ce20bc02a8cc900ee3d942a38b390f223fcc43d803707fa4814322886923e61614037801b02ce061c3d98ffd100612c44b781a70bc6085c33a406f8b0a14341e68cc900ee3d942a488e50a4216441d6873d069a09240a4838f000e01bc5438d8112de165c374800503f101be26587630d5628240db80d3188a0d2a003c5470a9240540cd84a900de001c1b14055905e079c2c887911fe621ec5568279202a1c4c01b814901220ff443483cd23e616140928a0b00aa006c0b381871ffa178c401412581a647644c4834a80ab092402a8a0b15120e740d2401180020064011882f0f221cf443d87ed108e1b9c3ea81a116421d7c1728df304fe1c5c00a812514ca286452e8e85040238c40088e931d5a24cc04a894e824b000401187910e7a21ec3f684011bf233ec5be864d01da01dc41840ed8b8a184c43481390b01030607f800c804720bc0118c2f01da0304092859112e9049606080ed004604920d5c33d06ed04962c88c2f105204940d5832314a906ae4b381ab26ad049655b8279155a4f540bd8a52818303b40118c2f075a03045348a6514ce002c3e3859110522e9c3f2814903d20c9c61a81ff1172408c58f411d8baa0472060c019024a007c076802301810476042887b0b0e0ab4009841903621abc08e8b0510c635320d8c64510ca2592060c0770b2230bc414867d01822abc55b8713064e05240498cc90382240423691470bd6233c48140c18b220d340d885d5055a0214009841903564a8c556886d0182193479a800c836301dc2c88c2f10520c9419381ab25462ab453b86ef1992264a0d5c07703d2085445289b6824b007c0768023000216440928587185e20a41928327042606ac00080770b22006443d8713012221a41e681b1081208545458ab7043720ec6c0421589e607a2109ca87254625ba0f4c1490e2607663f2838e8293164431191ce824b30bc03b859110520c9419381d903d210240a481250cbe19743878547151229c44c9837483d3427c4b38a8883b32a2c32e92aa8123186432280910b520a9422e8adc83571d9c58286d10d9e05840e540ed804630bc00c800110f6171407686090856184c76b8f3509ce32640248f790ba614a4355810500261614284801d03a21f644348767253e202c40782771a9e06ac1ea8a6883a3171443d8039226903b60118c2f01da074452392e914bd07460768023035717142f4864d0c26005409c84011e7103b62e280010046006443d803902d221a48f9813f030e03b45348a6714be41dc52e40ed879a03b20c3c59d0035) (ReplayFast.packedGroup 6 0xc8c7428ba7126a1d1410189708067005c53580010f8a1f0c3d9801b003229940ca8a5f0b1e3e0c7c7847b0e16085c11c8a1900623dbc100825104a610cc182804e8037006400080170016006c6a98d3f148e430c04487e10fbe004c336815901ee185c31d87550eb647cc0f5401b802e28c400c800114d6299400587b3003602540188032812b33b452380890c36052472b837281133ea419a863d07e6054c30982d50cd900ce19087c50f861ecc326865910d60e3403f8ba71892237c41b80dd0b8e2f6439b401b802e0004532819514be163c69b8108802f00640058001002e022400d8cfb14a2354c01980910cda0a6c3f088508123049c1418a0880672f4451d401b803200cc00d40898002005c00c801b267600ce0008090802f006400d800b0dce1cf400086910f6600cc1a68031011216cc02a80951bf2294404b8017060e0f84217843707fa07142698b09024e0a6c78d84d90cd9025e3e18542812b1f14326865910d60e3423088e3141201bc0938a5081131ecc3738055150e49f41178df908f629441448fa9096200fc19a863d07e6054c0e6917510d1018e6a581e1056900ce00d87c50f861ecc00c803300c628ec20383810a5a224487e854f042e3b543858a7708f615c425d84bf17ca117c02740638002024400c4033803600640198a3b17962a1a019c7c50f860064019877f0efa1fbc5f2838d007306f4404868a8067000400c8033146a00c407140338702015200dc0191562002c000801b19f6295c05e8031286600cc36e8a7d08c631c45d3886f10860ff420486d70a9220dc4194033893a00e43f087df1aa619b411680128037006455886e700161cf400087b30066006c01c86dd14fa4c7c0188c7103e60b4420482d7106a19b421a8a57024e15ea01cced517261274120823f1d82283c697866d0ba64ad40828103093e004a00dc0190f662ac400586e70e7a211ca188a4104f600e410b82e10e163b5423d8a7d19c64c7c00d856b03e63fc432c8ecd129d00e64488a4080371ecc55884b10fa6006a019c7b30032002c39e8001108e4a3c54692bd006600e461c8f831d9a00c423d894f0e160adc15982170472094451440398f662ac43738dff1f063bc4766847b0e161c0410b8239145216841ca84b1227a0fbc487848d1ef62c42019d43110e100664178001154e298c0058aa1003221bc43681b3080e193451c80330072031c0938a068073327c01c8a2100af34a453a403390de0ff4902886d0c9a102c4dd8a850782177c3da805702c20cd4036863b01ed00663d98001154e2a8453180190066018c4f38a7500721fbc25d847b0e16066438040639daa136c10b8a21072a45b201cc46300ba300c5a78823104a1adc35a8171033640b456e80cd012900ce3e287c30f662a843738d99150a2b4423a85490a42244c492803305024c14231845d13ce123426d8f8314420e541754033806629d426d8a2117fa339a019cc031d6203343d7401980022a9c3e287b31542298c51c8d3d080e0e0400c8033042e1c2c76a847b14ea338c3f7801a806700041fa401b89622d3c6018033104620943d788db0b8d00661c08d99150a10cc175400b905e002a00bcecd071e18a47b6400b8002002c34b80170032191c33c86990112168c5f585f10b9201ac42a879319f626ec638852111361594169804303ae176c0e2838921d9006633c87890b91005e417800b0c8e19e400086990112168c5f585f10d2e31fc3c985e5002e0a2c2008ec11c02176a00bc00b00021a64323867918fe179404487930b462fac2f8806b075a34a4171400b905e002c61780012356005c5348a6b14ca156c53384c500c64e4c5938d7f0cce270437883ad03c60aa448e40178002002c8d58017003616cc01c8d5300322abc048c03100a900664378c9515da31c44dd90950a9211d447288091226425c2b88019155a33442228d130b51006600c8c52807346ac67d8aa51542435c9d88aed0071006e000800b002e46ac00d809115162abc55b86531d9a0c42048d1ab19f630bc4368aed18fe49f494882870de200e605181be803733ec5528aa11b32435c57681ae802f46ac67d8c2f154e2afc5588c511572355c43782df112a024c63885490276238c0f184a92045002e41780010016005c0008063067e425463889bb0a92238c01c90950035005e0318aa7157e2ac42aa8a57002e1dcc3ba8cfb0cd61ca43a1838f133220241d983b702ca2c62031ca631d1629a45358a65148e133c5938d851fae21bc1d782850a9220dc7e64039a65a01bc52a401b98e226ec2a488e50f6e32547538cfb0c9e4d5c97a8019a166166200bc017154e2afc2aa8a5718e221c4437866b0c9a23b43e68ab10d662a9c47a849d0b96174c2ee80dd141e15ec1cb8c67086a020c08c83d307a2093c402401780320cfc9b7801718fe111a00bd28f0d36295a005c82f00160eb400080310036435c2ad80170c323a7c01c8ab1155e1dbc64a876d137631c484a864f08da06f41bc88c707c603540a381748073156c02a855b157e0bc43b9824918e21eac49a8a0f20c223ea00bc00100161a4401c801b0ab60eb401890d710d20f348f982f30a1a005c5588aaf0ede32544dd90950c9a193c0de83790c2618b406a813902e9005e2ad82f300aa40642ad8abf05e21eac49a8d29141e005c0698ebe8073)))) (q (q (q (ReplayFast.packedGroup 6 0x21c41fe80bd07ce19b202ec00f0dce002c3f68039151621b42cf8c710f6a07ca01ccecd10da31c445280a0804b3af489680b301dd008e1a680230032280a011cebd1f06037423d836b07f20eaa00bc4d11d9a005c2d9800b0d662f14436859f18e21f2c2368549117e00644fd8efb1466009459781511d6100662138caa802f002c3f684d11d9a1acc436859f178a31c436687cb20963af44148dff0166008c4b48c03038a251c3444011801e21b4000800b001e34f45508aa50d661ecc3e587cd002221c41fe81b3080202f436b867b0cd900460008d99150a0d34005882915a221c46518f8307fa0374059847b06d625a41fc810d0755003e000800f0c9e197c32e866114c62a94542859100222a8c76886c917a22cdc96089671992085c0f283fd13da03041b84011801e193c000865d150a2a845528a630c9a002c0088bd1147233ec05e40118c9e2a84359865d150a1984326886b114a00446748a3880232a845318011072a19cc49a8a2080231c4c2c886b302f60044527838f024e188c0688a06801f003c32b8659011230bc00b8a6914ca299c3e386ef25824c2416f885d0032267409d83af050a20dc414401991420b0200bc089185e00e400786590cae193400587ed000200c400b8019155e4a8c556886f19920ff4019c07f08ea237c48f834d0dde4b0423d84a70182174a00cc00100161fb400780890062195c32c8017185e00640198095156d00ce67d834d10de102403f847511be23ac48f8033012230da019c4090a8e0ff49ea80a30eb201747224019806230bc32c865710d600cc3e68018802f005c5578aad187e28ea00bcc2f002e21bc04a942c802f005c019c033156d0246253813b1c1a408a00bc86b0cb2195c3e387cd114a28f42a48381002d022601c800f0cb2195c329864d001600040488a6914ca1acc018808910de026c51880b1017a25d439c8593106e23944cf409b8d66104c190846d08ea152441488bf123e164c41b8c4103f600840f1830f1f360d6a044c03114ca29a435986590cae194c326886b0f9a11b42a488bf011228c405880bd12ea46ec1918837126a07ec4b840899892443406e808901e1024601c800f0c9a002c000809b155e00c40488cfb10de294420380b11475024632c86570ca6193443587cd08c228240548091126a4ab2054c0a3147614b487e80ac813700e400786590cae19340058001013633ec05e80a91cda21ba054c86f0812148405440bd816202f449a8ec1031502f639b80dd12b502c609387370cf6041435480131dba12942f040a98062028c050cc6103b1026e3738039001e196432b864d00161fb4000886b0062026c0f982d7037611847f18a3f141a049c52a409b90d6196432b87cd114a1ca435987ed002d025e43380b101ba022608687368073003c3298a8b1d12194c5438001032a196432b800b0062028c01c8cfb10de4f1c1fe84090a8e14843ac838f00bb066c3ba882706c6015e22e80368073065401886590cae1fb43e6886b003322942a48017924231840088809071e00e40de857502de10c2008c77521f61b42007c00114c62a9400885b3001e2a8c4b3840b0812060445b400f802200045508aa514c600c40078a4f036605cc67d400f806216cc531864d002e21bc1fe840b0812101c45b8a390a6e24dc2a28127001e338c02b83aa802f16cc32687cb0f9a22dc0c9819d1a66049c5038b17022900460008aa500022a1455086b30526000454286650cc6366455086b314c6211c0088031225a0c9443783fd08121d6423685470a4224a41b183db08ba035431b8c9a8023000454286650cc636643598a630f9a22944358547119200c4896832507b6426c0698339078d002e00c886d002e006400086990d2e002c326864f19f60a2c00d80110c7a0992008d1f300162ba4008806c803718ec1234019905e005c2d1864700021ecc3de80190b921a5c39586d907121ab437085db0e1624d425e40198002002c00b86970032002c00b864700021ef42e487c50f861ecc34c8697178a19dc43883fd0802102c145801b0c3601542c88c0d0bb63b0466185f080ab1a6430d85e50b1e303466988dc80373ea419a83f30bf9006632387c30f661a6439d864f0cb221ac044838d05160f3c21784310a9e26043f8868108ca017200bc82f002e000400c8a6314d629947488a6710da02845cc86b10cb2195c43781ef069e0b7c191899c8033005c005873d0002211c01880190036025c02a8aad10da196432b80a310de332404e809a814703a48f2409d8c5215bc84b409b86f21b0c9dc83e10d050156423800100161cf400b80310032006c02a809780322ac455c886d012b1ac43778ba710de332442e8837095247946ff88388037211c000800b0e7a005c018801900361ef402a8aac8037000400b87b3108e002c39e803100322ac455c88950f9e1f4400d803327de022452b40338fa21f3c32c886b174e153c0808744803722545468c71073100665538aa31cb22a844dd8ba70d6230dc5a8809310da0e148e5840b080e22dc1eb80cb01aa05e200bc82f006621b40008019002e29ac53280331aa6002c00d80312186193432b8095148e022409387e10fbe1fa439b40959fae013a019c01b069a0064000801714d6299400587b30f861f140198031009e291c044861b04862d82027cd852376) (ReplayFast.packedGroup 6 0x1a5c42391ed0d32002c641828a80170eb430d864f00ee3a7c2c885a908ba40542fd800e800f186c01c4005800a211c000800b003600bc417873d0fda001c01b84af007100de39e87ed190600da003ca63154201dc2c890150292001c74f85ab0b522634057845d033630142d2935f118a0134007400794c6001c2008f390bf237e2003c0310e2605242c88a6300ee0d343f68a4f009a167c438804f15463d941ae83ef000e080c8a385a70681013e436859f0e7a1fb437381f30f6a4c7c5428e6b14e9013638981490b22405453180770c9a197c32e8a8501622a8c664809f0a9212a41c740398c9e16444298899005216a42ff859f1eca10f44ea40378c36193c2c88853006d00be417802e806f008c44c402f8036002c00280010e7a1fb401793631a7a164444a861b10a62262017c72b0e7a1fb43278a63154228e42c88321080e20a43588220803720bc00d402b8cae1964450805c80370014005802b0d2e006c01780371bf20a2a017c02b00021a6434b800b000a006c01b828b080238042ed864d0e7603fc72085d30bba00dc1458401005e326486f8616805f00dc01c828a803700ac3968871005619dc190872b0e5a000434c8697000a002c3f6864d0e76196400d804d005e0a2c26683cf076610bc67d82dd054e2684185402f8f220c6c8f9811b005d013600580050f2200043ea804f1cd61d7c3ae828b1e42000c38c8cb51a06206c18c829e8037193400d402b800a002c000802b006e01345318a65148e00e45338d85230600c4191805e809b002c002802b009a00dc2008014809b002c002802b006e1cf4000804d00aa00c4036918300ae1c22036ca510202153c5d38b7d18e233243a24055801600140158037000200c402a8a5300c70f3c18e4055806e00e400a404d805600040058005006e293c4388cfb006205ca01ccb21000500de3c8831b006e18ec02640379f4247cc1e283c908360a54009806d0a0618f40e6402f8036184c31e806c8057001439e800b0fda0004018802f00aa372c68c802b14c629945188a4714ce1ac41ab8e111b0a230c450402b806e09b46388b7d00721f442a4802b00af238c0374055805e00040188005001601545318a651462299c19080570826105402fc6b111862e9c41488370a91017632b865908da01fc45f88f3010607143408f9b0b550156002800b005e0004018805518e2015ca168409080e230c2a385491476028c3588ba7106e1d1441482030b860d8a02bc79110de21c43d9864d0a461a3406c863d06c101565508a3915461ac42038cc907da4a2c4d4402f800200c400580050f221cf43f686e70faa1d7c13f804f1b9609b46e2802f00aa19342d98a631462291c32c809680ab3464018826d00aa31c44548d8905ae3f8c517405596b2293a027c00500161e443ea875d09fa148c18d89590d1a0d848f983c516fe18f406c402b945e29441c086b1017221c432b86590e1204042a38809005620a44508c788057209c883802a807328f45298381065233b432c815a806f2a8451c8a4f15460e0419486b1017244b486a89a8805318a401440238c36193c1ae807716f2003e2c8800e80431ecc4e64019880e443443787cd06423e4c2a790fd0d2a25fc0ed830e800b20bc00080050d32006433c80210cf235642e4402180021a642d18021069a186c2c886970dce30342ed86410d32193c638886d0b3e1f2c02a40218c9e1cb44384019800a00643a885c90b4619e400086990d2e008c2c985950f121e4c01c80371aae195c32c80d3071200842f74023800a00642e485a30e6a19e400080ab0d32008c34b40398bb6135c07f82b0804720a46ab86590cae008c01bc40912cd008e192832700ae17ba00cc0050e6a19e4005800101561a5c00c858f0bca008c01c828b0162166c3368731006d00e634c8401000638042f940238e5a21c4396858f0bca168c34c86970c9a0eec77d8733004607ec36a4023906e1ca200cc019000a1cd400080ab004500de36b867a8047168c00086970d323b344148037064e072c3684019800a000439d864d0e6a002c31f80b11c220a2a007c5ab0102352a002c005001e002c3f680010b3e00645318a6914ca12bc085839b0d0a214c4a34019800a0004007886d00ee37e400c8aa1155e186c2c887cb00c616aa00cc005000201dc007800b0fda006455285910c36225444c40198b3e0852002c00f000a21cc002800f2512008c2d98001001e00146179457002200e455b8ed91d9a37e41a68c71012611b42a385490062231c45f8019174e051407987450176080c2e185a480470004007800500161fb46179457002200e455b8ed9069a2a2c393858f091232cc6ff801798e220a44a380b30d1207144b44011954a355c551400580220d340028a6514d21acc0008a63001e002c3f6887110da167c3e5801714be0224018804e802f167c2c784331d7a3e0c4148dff0a922674198832f00be25a447c8947021e1a22008c00514ca003c5188a690d660004531886d0b3e361c3e5854900620c844148ba7106d0016000800f0022005c5579363069a002c6fc887110da167c6388a5107fa1ecc3e5846d0a9222fc00285b300321b5c5044005806211b445f85491d9a0d345438023045e3af4086847b12d20fe40028933144607f43a24017801e004400b8df900ba0226007800b0002)) (q (ReplayFast.packedGroup 6 0x59c7a2902b1f9e15dc25d84550caa03940858063020100ce081800300ae1e3c1318ff30026020439180330056018c20d81212852114c2764033896219f41248033008604040a181211dc6146c31b400f89661e3c1318ff300261844040800f0c26018c41582a500bd003e13180130c22003a031cfa1002618440e780fb0521003e031800f1815018e52f89ff181e003e30c800e8067161c293402d8f1e098c04086090c26185c2f3882b0a0a0d8414a8ffd24ba0532011c6b9012603d2008c01100331f74084401780f20422008c0110006005c08180e7023a018a00bc67d00f24fdc5238a5314964a140b48eef109a18d447b82b70566388410881dd19922be2008c7ed0006001c304810301ce02ac19183cf049242ac0158f350201001e03c8014800705bc00180f114c632b400180f114c60f9400880571816213431a80790166229c52783df081200645428d990f6a0b3c2908e21119211aa001c0110fda000c3278007020600b430d885301aa03346a58c831d3a05045bc82b4800f1b9c00b40038022001c02b870d004600cc00180e7021e1c345ee8019020e055c2ac886f0f6603e2011c011000e015c6378023005318ac605860714bd008e0878019020e49bc3b380a10312061c05a8a3080331c34014882d0c720072003c05700221c3400380330022001c3f682490156040c63880570e1a16cc5ee8cb5002619b40ac80b10c26055c085861916fa21bc1908e9f08c21a52003c0570e1a1b14637800718de015c03680a70032008c0c440a78e1a2e5c566862b0d5234c44278159170101b66c78b210c563be402f400797ba32d433680130162056430986170c32045c29280eb02c2212c42782b91816001c5188187031100e63f68074803b05641b2801d0ef500ce01c80ec8047214c0c393d306b10066a2e818728b5005e30e864f10da167c4298e9d06b207ca008c0110006015c36287ed002e2a8c0788a4f14c628841f28bbd109e28e431986350c4249bc66483df04aa2a944d5802903fa158c5428211012601b200bc7ed0022000c00c813101e6040c4618023199231c400b802b0052045409686b912ce355c1fe864d006500a604080288057055c09c40299f42034406240198c56029c0b4401182de09243f6810f02d6006455180f114c60f94605884d0c6618d40598953043233241ef80291da22a9400886b91f4626cc2de8839116a150437b875303c608a2014c0f114c6302c31086350c6618641f2884d00ae1b143f6873d0102152c4d58fa1018a158c15b800f150a366489689330c9a16ec192883a80331fb40b58249014e03cc08188c3199231c400b85b30052045435c8019019500a63f681031992005c1d68023021e092402b80810a9600aa00bc8c301da04dc0a8811917963e0c659886d00521ba400b402b820633241d680230b6603140ab810b10e20c841ab802b188503167d0801b0026045c20d83c4814f015c3628c150c56213c1e682b91d3a214c1d690ff09661534533860714be001c93b93090d721f1c6ac80a6800f1fb439e80071356020428c851d1d9e1a142d8864d018a034c30b89ff0a0a14ca0b5c16b049231bc055418b9026089437b40a7966e061c053899d0b26245416d8c4082d703c403c8a4e814f363c053816a830f363c0c341899cda254c53441879f46029c0c3838e82d73e8c1c740f592ce355c07a8c3481431f544ac875d01423c840b541879b0e0d44436886f0cae2042000c00105f105ee000845682f300040c441758002154a0b9c0010ec105c60008ee082df00042ab4169800246720b3c001130505960008e7082c7000414b415b80020d520abc00104dd054e0008d9682a3000499e4147800214e20a2c001250d050e0008e4a827f00042da413d80023cda09dc0010d1d04e6000869c826f000494a41358002500a098c001258904b600092f6824b0004392412180024e7a08ec0011cc1046e0009310823300041d84117800236ba08ac0011585043e00086308217000452241098002180a081c00114dd04060008a1281ef000456340f380022af2078c001155503be0008a8081db000454840eb8002192a074c0011459039e0008a5a812b10348a982df16720252071c349092e21ac1ab40d18cda140c30b40cb80022af40498547168e11d448f8ac325ee35642538c34815b08e40568dab189a215a063c3f70ff103063c08624817b0b2402e40bb8f4202e60f685508143028440b405380f2014a059ca631472101c45340af80b60732056c159020a18e420d8ff5036902ae0008a6f14b6398419183cf19f637e47f183df05ae268447690fd061902a6203824a81433c843ae409b9092434204bc7d50b0e1c5c12c4095a202069a03ec07d22a606e2048c6190c4218247d5806e81132d4c61a896705be20ea040c153160e0c6a03fc39109663ad4606902d10521154192832706c6162420683eb022d01be30485d50b0e1a9c7bc861280db163c4148327064a4a2c0fc89692115018621982ce80bf017c52f82191469017e2c792850f6a10cc1f788f70a9206ec518405d8c12173202bc0010c5d01563048fc280a7254c523404f82b201363d09025105500e632987051f05002e2ea800a806f0e44801402f8ae204d200dc66d001f0a8c030400b810a014a002c5470a9216941f7861f1d3d0006000801b000a) (ReplayFast.packedGroup 6 0x41411f836b265e036c034806708e2083c372401d803a0a2a00cc0190f6609b4632886e80331c0c5cb82171b9634641ab82cc8023015c3868bdd0d52004c41681230f6205747a391090e0632d41348207042e012c1d38011003200ac3d68087079500ae386881b03aa13b200ccd1900321d9c00a801d2112040c98581008033346402b870d10360754372801503ea00740bd93f71369004638691090bb200d409985cd01ae1eb42024005811a1c345ee83fa8003001c00087e3021100060008007007203cc08180ed0cba427c777817910da102420584870dd221e2000c00700760004008818d0032001c0018039020603bc2c8879702923d94664809f0a8e2324476838f07c2001408085d9005a02140154005a05a1bfc7fb4001800e00ec00180570e46161c0088019000e011408180010066011c01540018b2217540c68001010a04040858c0d0642188c85588291c7a0f8435e8f6519920012023c3ab006d01160018011000e32b40234037820a1dc2019c671006d00062ea8671039e03f402286a7000200ca023c67102a6164460689ff006f03f45c44033865a44740974011800e00ec0198011000e000c33e8039020603bc0748cc900ee027c464879702920e3c1f0830303fa10dc6ef81c88067001c01d80110b66006400380030072040c0778f65199201dc04f8547119223b445e802d020200cc1a684910b221e5c816838f08aa0f841b190aa8067040c03b8f6502ae042c62188710642037c71e80e2805b040c124867d0fda043406481570216020c19080328023000c2ea80570e46161c00c8007005a00ec00883ab008e138c24c8495002601340158003006e015a026c9e113c90046008824909621b140268103020204542c880d30d723034414861f064a0c9c19085ad19923d9403b895d13da10ec37b404d8c4216446068182805b001c016803b81e632b4533402d80ae000c003802d0baa006401d802b01fe1a84009841906e2390417a864d1e9e051201dc0570006001c0168019006f18841d68c0b143202640089276805b1c8c2c381ab074a12640098037005a03cc533942d114d00b6016815712ce0452016ccad005900de3c7920a803300ec01b8103079e04740798019000d00ee03c80378016001a00ec3b902110066218842f0b220c8c1a280cd1c2238f435e85d71105004639185870f1e3ff41cf881b055a057c009400b81ce18840b440078006015c005870d000e0064008803b006e179434b85db0c22328433b800f0039006600c800780ae002c3868003000e004401d80370c22056402687a10c2e18642f38feb1396050c42787ad0dca0f34035404d82b2184404780570b0e1e842e085e710561eb430b804d008e025c1b78508809b1c3418c820d04ce2514372403780761c343548037009a179c41587ad00ba018c009404d806e1aa402f80110e1a183c02640378d521c342c3803710561e9418a8319255208dc14740378b0e016c023836f006d016e44691e10c1e097c11980d880770044386803b0c22056402d87a10c2e179c7f589cb0f5a1b9409d806b9cd21a8a02dc1cf02b21844047870d0b0e178c23483bd0d4e1eb42e0882b204a106c02d82670a12185a01dc70d0d5200ec02e801300be179c41587ad00c70c5440c869f1035017e354870d0026004402680af0e1a1eb4134840480bb0044386857f0c1e01342f3882b0f5a1e94161805b858a108a026c05b02d900ee2c385e308d200de11b803680231c343048bdd00220f6401b81590f421dec2f387d50f1e0d8201bc70d051e1632008c70d17ba182402a8cb5002605643d086170bce20ac4e587ad19fd001e00586e700061fb40088007020603b4073811d01560f3c6fc8cfb15a20c8c7f1843105fa268444188a9119200dc08086bf1a363fe40fb40378cfa0434019ce830391008e3da88f68023000c00580570e1a004400381010206039c1e793388023176405e400b8006015c008800b02121a5c4988677001a003e3c7808104c63fcc398804d002500360358ae2801700441d6800300ae003c005800d01e62adc5338a8907ca4a1442687790f6a239c4a9400d801a040c07681150d7244b4192832715a20222006c67d0d8a1fb400683e509662b8c6058cc907be147c12a8a8b1356017c3da8e21021a2be2006ca5f14d24a1435c87c71dde44b4192832709663e8c0ef838f03861bda005c00f0006182400580f3156e299c1f2800d14f2302c42682190c6a25cc51e8f35141648a437f8b40801b299c07982191816024451e400b8b66003c001867d0046040c09681150d72002c077886d0dde120c66480bf12cd002e00180570baa1c8c0818609187e259c08583fd1f56003402e810100de002c07480dd006e20ac11a8317007610b2011c003001e00441d680570d8a1fb430485b30cfa00cc1a68f350966008c6058ae31992254c30c863302da139c02f86b90f8e3e8c0958d5680bf28344d582b70421008e0118a68806712cca2b802d07ca2b8c66483df135222dc0c4886b0a82151435c8fa3023e26ca016d457096628c45349309064206ec18f8fa3166e20e40c5838e801f004400180570f1e098c7f98013001e03cc5338c0b0c321e82007c00300ae1e3c00882631fe6004c0c6802d010219f43f6800f020603b40a88eef199211b423a85211252249444d803301de))) (q (q (ReplayFast.packedGroup 6 0x12cc0104013801600140068013043228f2009c3e50e561ef4028801916a100460008a6714623a44573805b0065002e002872b00160032004c60900d2006c06c8fa704163772002c0030002015c362800502e6040c07980f702ca2d44436819f081200440a880ed1dde0e1422080088023000407b8b510c9a0ff433e85b30022040407f85d906e22f042e840118206000407b817316a210240cf80d300260074008830707c2416415b834a803b067c0cb81770fea109428e8b4080273a0c0a48825074100460cf805907de20e44a1854919a21e345b74005803e0d340028013000619f4865801114ce2a245e780228023432c3de8b5110da00741f28c0b15c6332428f8aef005e23dc43b8010803b2d4403c80570d8a297c01591fd0071004e001867d00022ae45358a8d07ca3bbc9428c0b109a18d447b8ad11992001e71082b70a4208448b740058006001400990cb000e299c51288a707ca0f7c5e7802f0612239c1c69334800f432c3de8b51000e0f9400ccc0b15c6147c4738aef126e00460498e2b0021001e00090cb0b6e0d3433e8a19000e12cc01780350225004e124800500ae1b1400180792196004c5338a5307ca2f3c57780c924521034505832511aa08141084013a19609241a6867d0f7a2d44436864d1e6a001c1f28c0b15c6147c4738aef01260046165901c800f2d44865807913fe12cc0178f8b005900160008a6b07ca2ae402b86c5000601e44538aef195a302c5718a5719920f7c1fe81130c66283c0098211130a21b415b8521030226aa001c16f0062001400680b30062001400680030022092403c800b0432001c533400d8002055c0064011800200c400280e1219645740598d8f0cb201146ce89bb1461002e0009431114e29aa002c005006200040058011020603c40ad80f702ca31c44dd8e2b193e028c2f586c08023092403583ad183e0eac018834d00ea49bc86587bd16a233343c083fd06d2085c37886f5104a0df441c89bb003a298a005c0310002002c08180f101e6056c07b8165020231c44dd88c302c643b40518521013a226c4b18042801701ac1d68c1f006201d493790cb0f02001c5318a071b4623dc4128092800f2d44666819f2196363c00c89bb008d00161a6810d0022001c00284b1001600c4039926f2196225c846878111ee298a003c001000d0046008810d00620004014810301e203cc07b816501d22d44436809d0812102c32b85490a42028c8818062805303fc0378031000200a493780750f021e0c0368a631cb229d4715856711ed01b60368b0b10de21b41fe864d06e22f042e9406f805200c4000926f00ea432c3c0806f14c63964715886d0a7a23da037c06d10da19347d5406d800201b2014ca1921fe2882008c10d069a0004124806f002212c400380058052001203ac001154e43fc5354073800201cc54640118022002c8658073211a01d403d8a6715464a442a1883e80f70dec0c789bb077d01d653a8d7114f101ce8658a8514be363c4dd8c710089002e0008ab9251e29f40058a8c80df00048ed83fd10de059472c806da1fe3a42035c00100d604f4079406b80f20292034c6090a5d019e282816c80c724f418283ee80bf193406c405d887e13bc32d807a80b747fc0178d9d07da1522026c0d303e101267a38be70091012e0178548809312743888c8904e6174a023d0cb1b1e011684a85491f720fba01dd1ff01821e6a007d0cb001d004e3d991ab1e9e2c240098295105500ae08880c1219614443de8b5123fe21b40cf83ef071e103c20688ff0a92230448a88d71b3a270411182df0056223c3788205104a1aec1a1834709de026a01cd0cb005e00b63de886d033e23fc016841705be4ed403e403591fe00aa010d0cb0041003e5e7802f071a003a019cb510f7a21b40cf90cb179e12cc0198413116e24e40104033805a00be8658bcf09660fba016c19f11fe24bc1d1841680571ef45a8886d0cc2105c4e9821f00fa3e6425b86f480431ef46ce800e80271e84130801280331ef45a88019019e104c007401d8f7a31f43de8b5110da196432b90cb1b1e033c04a899c803342543de8ccd019e31f432c802f07de267448782df034d003e1f78951018d00360b180f2800f04dc0b84005800212cc72c8a85154e3664865807d00c100060038109000a0004395869700ae003408487ed00f201d4007828a802304dc07680f301de002e1bd86f8800f007c000400582de00c400040039462517460540018002000c00380570fda01d4076896f00423602001c057000600040038011000a006400583ab0ce21c345fc80371f8602343f6802b0f661c0c10b8651003a1d9c09483cd109a040c63d810a805721bc03a8156803b1c3432889050dca11c40a381288033015c0018001000e0044002870d0ce23f0c024800b003a0ea4104808d00321e3c3d687a31b2a00b43d98801005609f43718450805b052c884918b20d206140394019809200741d48209011a00643d987d50056128c045814e8057462c0aa906901b605fc61081b4803b106c74b40198e1a2f748848d0302aa462c83480db030a01a428384710dca1d74351400b80ae000c00080070022001438686711f860074005801917f20eac016802b0ece08f4081810106461382016d1a90f6609b4082836c805700641d5821713e600ac68c82cc8057) (ReplayFast.packedGroup 5 0x248ff80770b2214842a4854711362d1c7168149001a0f841f787970c3e3034020400d803e00040048005020601dc07b89bb23fe14841a6800300ae001c00880e906121b9c2a38b471c5a05244648437009203bc26493f280130014081800101ee000c02b8007002203a4184800901de003408083ab01a648545e6817c800f040c001800101ce046c4e88cfa800b005c0098007000a0f9400f80570d8a000c3738001109e003c30c8ae321fe02a43b380152695005e0038dcb00a5005605d80b28027001c002801f000250c4453401195b62b346988e96800f001c6568004801f00141f2801f109e189c86583df137600ea003c00f0022007c0008005000e432c1f2884f15c6147c3b38619000623dc3da8073017605d2008c01f000e432c00283e5109e2b8c28f80790046292a003c001000a0f9400f884f15c6147c54688970f6a229c1ef863511ee1024003400f800600141f2805700f22b8c3b3800f26920054008800d075600dc05c8071141a00242618ebf14f6209403f400f803e00141f2800100f2213c02b8a57026a229c008800902260ff45148a7d0756283c1b580d301ba4852002c0131462007c0008a6b005e232c03c8a47000a0df402b80031b3a0fb4173800f071a011c2a48a5f04920fdc5318537020e1fd452e87670ed601340c4844b13fd004e002801f00020df453590cb179e10744638059123e01e4523801302a63e2c76f8591109633ac4ff83cd0ece29a400b8a5f1922326c02e90d0802f000c4ac90c506ee298a009c01f000201e45238a6b005e432c002837d0006004c52f88970b1e10cc5318061071a454c43793e30fee0ff45348767009e02e2009c01f000201e45238a6b005e232c5e7800506fa015c001800914ba00344ff89710022286439080c3009900460018001015a06b2006c1270dae106433640098006012402b400586460c9c1928827000229ac8658bcf0966103420e85a5118e00140a98edf016e0ce421e85ae800b000441284b314d6432c5e78059123e0c9c192840d0b4a00bc413800514be225c846843300c20e348a9807d27c6115423e8064800b0c9c19280010646291c2598a6b21962f3c20685a50872209c00283390b560c8c5238825064228c41938325000212cc53590cb179e10342d28439000a209c001884924de01540898a5d00fe27fa002c00114d6015c4278d7d0c3218ac534800914c5000e0028001024a000c00b828b0016001408486970b92000432385e50f7a00bc4dd8961211a1522005c1090a7e1a5c000884d181632b421086190c12019c0044005800a000c33e8001001a002c0098a6714623a440088383250a)) (q (ReplayFast.packedGroup 3 0x22448758546800f0d34002801f00020024076815101ee040c02b80030dce2b4484689bb000e151c2368549117a2d1c467800d01d20c24716800f049a00f400883ef187215b4673401195a20f840fe8437203a00940e4400f8006015c002800902a203b40008007001a03dc08189bb15a242342a38909113e0eb436280ef007e0104388810d027e2dac1d586190a36009c233843900be3a92006cadb04722b34698847b13dd002600280090216040c20383210006000407b801f00ae3a0c87e83ed10de22443d9838d042e3d1c1f7870b1fa203ba004c34d000a000407b8103003e015c00186e71376001c00880e90612) (ReplayFast.packedGroup 2 0xa1a5c08480030002191c2f28ad1211a26ec0254003800a1a5c0848003126219da001c0570002001400186f3000a1a5c0848c0b001618ac34c400380062b6c65d8e96800b001400f8001001203b407b8103000e042c190928b1eba3a0c846840719ae2f2c448821d1eba000c373908d1376)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313024 : (runProg 6 (evenMask 217) (s2313024,get4 s2313024 0) p2313024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2012 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h2 h26 h42 h44 h52 h58 h59 h61 h63 h64 h96 h122 h127 h188 h191
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2313024 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z2889,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u26 Z860 26),Z4020,(R u26 Z860 26),(R u26 Z860 26)⟩,(R u63 Z1538 63),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u71 Z301 71),(R (R Z3313 u96 96) u127 127),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1005,Z4111,Z1005,Z1005⟩,Z1751,Z2439⟩,⟨⟨Z513,Z3610,Z513,Z513⟩,Z1172,Z1890,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z673 70),Z3943,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1382,Z2048,Z2767⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2911,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z907,Z4040,Z907,Z907⟩,(R (R Z1584 u96 96) u127 127),(R u42 Z2335 42)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3372,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1053 u69 69),Z4140,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1784,Z2477⟩,⟨⟨Z561,Z3689,Z561,Z561⟩,(R u57 (R u26 Z1220 26) 57),(R u70 Z1935 70),Z2684⟩,⟨⟨(R u71 Z714 71),Z3963,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1411,(R u42 Z2122 42),Z2790⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3095,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z942,Z4073,Z942,Z942⟩,(R u1 Z1650 1),Z2365⟩,⟨⟨(R u65 Z405 65),Z3441,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),Z4159,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u57 Z2506 57)⟩,⟨⟨(R Z601 u5 5),Z3816,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u26 Z1286 26),(R u7 Z1973 7),Z2703⟩,⟨⟨Z752,Z3981,Z752,Z752⟩,Z1468,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2813⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u122 Z3201 122),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z984,(R Z4093 u96 96),Z984,Z984⟩,Z1705,(R u63 Z2398 63)⟩,⟨⟨Z478,Z3506,Z478,Z478⟩,(R u7 Z1129 7),Z1849,(R u122 Z2585 122)⟩,⟨⟨Z633,Z3910,Z633,Z633⟩,Z1353,Z2011,(R Z2750 u125 125)⟩,⟨⟨(R u1 Z802 1),Z4001,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u26 Z1492 26),Z2266,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2896,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z875,Z4025,Z875,Z875⟩,(R u63 Z1543 63),Z2306⟩,⟨⟨(R u71 Z309 71),Z3318,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1027 u5 5),Z4126,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1763,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z522,Z3635,Z522,Z522⟩,Z1181,(R Z1901 u69 69),(R Z2645 u123 123)⟩,⟨⟨(R u70 Z679 70),Z3949,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u26 Z1387 26),Z2059,Z2776⟩⟩,⟨⟨⟨Z88,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z88,Z88⟩,⟨Z919,Z4044,Z919,Z919⟩,Z1592,(R u42 Z2340 42)⟩,⟨⟨(R u1 Z370 1),Z3378,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),Z4144,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1795,Z2484⟩,⟨⟨Z570,Z3746,Z570,Z570⟩,(R u57 Z1229 57),(R u70 Z1944 70),Z2689⟩,⟨⟨(R u71 Z723 71),Z3967,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1424 u90 90) u96 96),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z2794⟩⟩,⟨⟨⟨Z189,Z3178,Z189,Z189⟩,⟨Z951,Z4078,Z951,Z951⟩,(R Z1661 u161 161),(R Z2380 u106 106)⟩,⟨⟨(R u42 Z425 42),Z3469,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u70 Z1100 70),Z4165,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1831,Z2548⟩,⟨⟨Z607,Z3823,Z607,Z607⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),(R u7 Z1978 7),Z2713⟩,⟨⟨Z761,Z3987,Z761,Z761⟩,(R (R Z1479 u89 89) u125 125),Z2214,Z2819⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3208 u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z990,(R Z4097 u96 96),Z990,Z990⟩,Z1720,Z2409⟩,⟨⟨Z487,Z3522,Z487,Z487⟩,(R u71 Z1144 71),Z1860,Z2606⟩,⟨⟨(R u6 Z644 6),Z3920,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1370 u89 89) u123 123),Z2019,Z2754⟩,⟨⟨(R u1 Z811 1),Z4005,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1497,(R Z2270 u106 106),(R Z2857 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2902,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z895 u90 90),Z4029,(R Z895 u90 90),(R Z895 u90 90)⟩,(R u63 Z1550 63),(R Z2324 u105 105)⟩,⟨⟨(R u71 Z313 71),Z3322,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1035,Z4130,Z1035,Z1035⟩,Z1772,Z2464⟩,⟨⟨Z532,Z3645,Z532,Z532⟩,Z1189,(R u6 Z1914 6),Z2676⟩,⟨⟨(R u7 Z694 7),(R Z3953 u96 96),(R u7 Z694 7),(R u7 Z694 7)⟩,(R u26 Z1391 26),(R u57 (R u42 Z2070 42) 57),Z2781⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u122 (R (R Z2998 u90 90) u106 106) 122),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z926,(R Z4064 u96 96),Z926,Z926⟩,(R (R Z1610 u64 64) u160 160),Z2345⟩,⟨⟨(R u1 Z379 1),Z3385,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1071 6),Z4149,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1799,(R u57 Z2490 57)⟩,⟨⟨Z576,Z3753,Z576,Z576⟩,(R u57 Z1235 57),(R u70 Z1950 70),Z2693⟩,⟨⟨(R u71 Z730 71),Z3971,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1440,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z2805⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z973 u52 52) u148 148),Z4083,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R (R Z1687 u105 105) u113 113),Z2387⟩,⟨⟨(R u42 Z434 42),Z3488,(R u42 Z434 42),(R u42 Z434 42)⟩,Z1110,Z1837,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z613,Z3866,Z613,Z613⟩,Z1334,(R u71 Z1994 71),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z778,Z3991,Z778,Z778⟩,Z1483,(R Z2221 u123 123),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z995,Z4103,Z995,Z995⟩,(R Z1741 u106 106),Z2415⟩,⟨⟨Z496,Z3547,Z496,Z496⟩,(R u71 Z1152 71),(R Z1876 u5 5),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z651 6),Z3928,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1374 u89 89) u123 123),Z2028,Z2758⟩,⟨⟨(R u65 Z830 65),Z4009,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,(R Z2275 u106 106),Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2907,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z900,(R Z4035 u96 96),Z900,Z900⟩,Z1571,Z2329⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3328,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1043,Z4135,Z1043,Z1043⟩,Z1777,Z2470⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3665,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1202,(R u6 Z1921 6),Z2680⟩,⟨⟨(R u7 Z701 7),Z3959,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1395,(R u57 Z2078 57),Z2785⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u122 Z3091 122),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z933,Z4069,Z933,Z933⟩,Z1640,Z2357⟩,⟨⟨(R u1 Z386 1),Z3422,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1077 6),Z4154,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1812,(R u57 Z2499 57)⟩,⟨⟨Z580,Z3769,Z580,Z580⟩,(R u26 Z1275 26),(R u7 Z1962 7),Z2698⟩,⟨⟨Z745,Z3975,Z745,Z745⟩,(R (R Z1453 u61 61) u157 157),Z2188,Z2809⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),(R u122 Z3197 122),(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,⟨Z978,Z4087,Z978,Z978⟩,(R u42 Z1698 42),(R u63 Z2392 63)⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3498,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,(R u7 Z1122 7),Z1845,(R u122 Z2578 122)⟩,⟨⟨Z622,Z3901,Z622,Z622⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z2002 71),Z2736⟩,⟨⟨Z792,Z3997,Z792,Z792⟩,(R u26 Z1487 26),Z2256,Z2836⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3302,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,Z4107,Z1001,Z1001⟩,(R Z1745 u106 106),(R Z2433 u127 127)⟩,⟨⟨Z504,Z3602,Z504,Z504⟩,Z1158,Z1883,Z2626⟩,⟨⟨(R u70 Z664 70),Z3936,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u26 Z1378 26),Z2038,Z2762⟩,⟨⟨Z849,Z4015,Z849,Z849⟩,(R (R Z1530 u90 90) u96 96),Z2280,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2890,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u26 Z863 26),Z4022,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1539,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u71 Z302 71),(R (R Z3314 u96 96) u127 127),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1019,Z4123,Z1019,Z1019⟩,Z1752,Z2444⟩,⟨⟨Z516,Z3611,Z516,Z516⟩,Z1174,Z1892,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z674 70),Z3944,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1384,Z2049,Z2768⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2926 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z911,Z4041,Z911,Z911⟩,(R (R Z1585 u96 96) u127 127),(R u42 Z2336 42)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3373,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1054 u69 69),Z4141,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1786,Z2481⟩,⟨⟨Z563,Z3690,Z563,Z563⟩,(R u57 (R u26 Z1223 26) 57),(R u70 Z1938 70),Z2685⟩,⟨⟨(R u71 Z717 71),Z3964,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1421,(R u42 Z2124 42),Z2791⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3096,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z945,Z4074,Z945,Z945⟩,(R u1 Z1653 1),Z2369⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3443,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1095 70),Z4160,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1826,Z2511⟩,⟨⟨(R Z602 u5 5),Z3817,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),(R u7 Z1974 7),Z2704⟩,⟨⟨Z755,Z3982,Z755,Z755⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2196 u59 59) u171 171),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u122 Z3202 122),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z986,(R Z4094 u96 96),Z986,Z986⟩,(R u42 Z1707 42),(R u63 Z2399 63)⟩,⟨⟨Z480,Z3517,Z480,Z480⟩,(R u7 Z1130 7),Z1850,Z2586⟩,⟨⟨(R u6 Z635 6),Z3912,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1354,Z2012,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z804 1),Z4002,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u26 Z1493 26),Z2267,(R Z2853 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z2897,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z878,Z4026,Z878,Z878⟩,(R u63 Z1544 63),Z2311⟩,⟨⟨(R u71 Z310 71),Z3319,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1028 u5 5),Z4127,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1768,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z526,Z3641,Z526,Z526⟩,Z1184,(R Z1902 u69 69),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z682,Z3950,Z682,Z682⟩,(R u26 Z1388 26),Z2060,Z2777⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u122 (R u121 Z2973 121) 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z921,Z4045,Z921,Z921⟩,Z1595,(R u42 Z2341 42)⟩,⟨⟨(R u1 Z373 1),Z3380,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1065 6),Z4145,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1796,Z2485⟩,⟨⟨Z572,Z3749,Z572,Z572⟩,(R u57 Z1231 57),(R u70 Z1946 70),Z2690⟩,⟨⟨(R u71 Z726 71),Z3968,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1427 u90 90) u96 96),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z2800⟩⟩,⟨⟨⟨Z190,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z190,Z190⟩,⟨Z952,Z4080,Z952,Z952⟩,(R u65 Z1670 65),(R Z2381 u106 106)⟩,⟨⟨(R u42 Z428 42),Z3470,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u70 Z1102 70),Z1832,Z2551⟩,⟨⟨Z609,Z3824,Z609,Z609⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),(R u71 Z1988 71),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z763,Z3988,Z763,Z763⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2217 u105 105) u123 123),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u63 Z3231 63),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z991,(R Z4098 u96 96),Z991,Z991⟩,Z1722,Z2410⟩,⟨⟨Z490,Z3524,Z490,Z490⟩,(R u71 Z1146 71),Z1869,Z2607⟩,⟨⟨(R u6 Z647 6),Z3922,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1371 u89 89) u123 123),Z2022,Z2755⟩,⟨⟨(R Z814 u145 145),Z4006,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u26 Z1499 26),(R Z2272 u106 106),(R Z2858 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2903,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z896 u90 90),Z4030,(R Z896 u90 90),(R Z896 u90 90)⟩,(R u63 Z1552 63),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3323,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1037,Z4132,Z1037,Z1037⟩,Z1773,Z2466⟩,⟨⟨Z538,Z3651,Z538,Z538⟩,Z1190,(R u6 Z1915 6),Z2677⟩,⟨⟨(R u7 Z695 7),(R Z3954 u96 96),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1392,(R u57 (R u42 Z2072 42) 57),Z2782⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3052,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,Z4065,Z928,Z928⟩,(R (R Z1611 u64 64) u160 160),(R u42 Z2346 42)⟩,⟨⟨(R u1 Z382 1),Z3386,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1073 6),Z4150,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1800,(R u57 Z2493 57)⟩,⟨⟨Z577,Z3754,Z577,Z577⟩,(R u26 Z1271 26),(R u70 Z1951 70),Z2694⟩,⟨⟨(R u71 Z732 71),Z3972,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1450 u61 61) u157 157),Z2170,Z2806⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z975 u52 52) u148 148),Z4084,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1693,(R u63 Z2388 63)⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3489,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,(R u7 Z1116 7),Z1839,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z616,Z3868,Z616,Z616⟩,Z1336,(R u71 Z1997 71),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R Z786 u96 96),Z3992,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1484,(R (R Z2222 u105 105) u123 123),Z2829⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z998,Z4104,Z998,Z998⟩,Z1742,Z2419⟩,⟨⟨Z499,Z3550,Z499,Z499⟩,(R u71 Z1153 71),Z1879,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z653 6),Z3930,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1375,Z2033,Z2759⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4010,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1517,Z2276,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2908,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z902,Z4036,Z902,Z902⟩,Z1572,(R u42 Z2330 42)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3351,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1045,Z4136,Z1045,Z1045⟩,Z1778,Z2472⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3666,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R Z1210 u96 96),(R u6 Z1923 6),Z2681⟩,⟨⟨(R u7 Z703 7),Z3960,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1400,(R u57 Z2080 57),Z2786⟩⟩,⟨⟨⟨Z141,(R u122 Z3092 122),Z141,Z141⟩,⟨Z935,Z4070,Z935,Z935⟩,(R u1 Z1644 1),Z2358⟩,⟨⟨(R Z391 u137 137),Z3424,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1086 70),Z4155,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u57 Z2502 57)⟩,⟨⟨Z586,Z3773,Z586,Z586⟩,(R u26 Z1277 26),(R u7 Z1965 7),Z2699⟩,⟨⟨Z746,Z3976,Z746,Z746⟩,(R (R Z1454 u61 61) u157 157),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2810⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3198,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z981,Z4088,Z981,Z981⟩,Z1699,Z2393⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3500,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,(R u7 Z1124 7),Z1846,Z2579⟩,⟨⟨Z625,Z3902,Z625,Z625⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z2003 71),Z2742⟩,⟨⟨(R u1 Z795 1),Z3998,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u26 Z1488 26),Z2257,Z2838⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3304,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1002,Z4108,Z1002,Z1002⟩,Z1746,(R Z2434 u127 127)⟩,⟨⟨Z506,Z3603,Z506,Z506⟩,Z1163,Z1884,Z2627⟩,⟨⟨(R u70 Z667 70),Z3940,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u26 Z1379 26),Z2042,Z2764⟩,⟨⟨(R u26 Z854 26),Z4017,(R u26 Z854 26),(R u26 Z854 26)⟩,(R (R Z1533 u90 90) u96 96),Z2283,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2891,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z868 u2 2),Z4023,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1540,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u71 Z303 71),(R (R Z3315 u96 96) u127 127),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1022,Z4124,Z1022,Z1022⟩,Z1754,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z519,Z3613,Z519,Z519⟩,Z1176,Z1895,(R Z2643 u113 113)⟩,⟨⟨(R u70 Z676 70),Z3945,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1385,Z2051,Z2770⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2927 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z913,Z4042,Z913,Z913⟩,Z1589,Z2337⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3375,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1057,Z4142,Z1057,Z1057⟩,Z1789,Z2482⟩,⟨⟨Z567,Z3696,Z567,Z567⟩,(R u57 (R u26 Z1225 26) 57),(R u70 Z1940 70),Z2686⟩,⟨⟨(R u71 Z720 71),Z3965,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1422 u90 90) u96 96),(R u42 Z2126 42),Z2792⟩⟩,⟨⟨⟨Z187,(R Z3103 u123 123),Z187,Z187⟩,⟨Z947,Z4075,Z947,Z947⟩,(R u1 Z1655 1),Z2371⟩,⟨⟨Z421,Z3445,Z421,Z421⟩,⟨(R u70 Z1097 70),Z4162,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1827,Z2541⟩,⟨⟨(R Z604 u5 5),Z3818,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),(R u7 Z1976 7),Z2707⟩,⟨⟨Z758,Z3985,Z758,Z758⟩,(R (R Z1477 u89 89) u125 125),Z2201,(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u122 Z3203 122),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z987,(R Z4095 u96 96),Z987,Z987⟩,(R u42 Z1710 42),(R u63 Z2401 63)⟩,⟨⟨Z481,Z3519,Z481,Z481⟩,(R u71 Z1139 71),Z1851,(R Z2590 u113 113)⟩,⟨⟨(R u6 Z638 6),(R Z3914 u96 96),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1356,Z2016,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z806 1),Z4003,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u26 Z1494 26),Z2268,(R Z2854 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2900,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,Z4027,Z884,Z884⟩,(R u63 Z1547 63),Z2317⟩,⟨⟨(R u71 Z311 71),Z3320,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z4128,Z1032,Z1032⟩,Z1769,Z2462⟩,⟨⟨Z527,Z3642,Z527,Z527⟩,Z1186,Z1905,Z2674⟩,⟨⟨Z686,Z3951,Z686,Z686⟩,(R u26 Z1389 26),Z2061,Z2778⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u122 (R u121 Z2974 121) 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z924,Z4046,Z924,Z924⟩,Z1601,(R u42 Z2342 42)⟩,⟨⟨(R u1 Z376 1),Z3382,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1067 6),Z4147,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1797,Z2486⟩,⟨⟨Z574,Z3750,Z574,Z574⟩,(R u57 Z1232 57),(R u70 Z1947 70),Z2691⟩,⟨⟨(R u71 Z727 71),Z3969,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1428,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z2801⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z957,Z4081,Z957,Z957⟩,(R u65 Z1673 65),Z2382⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3471,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,(R u70 Z1103 70),Z1833,Z2560⟩,⟨⟨Z610,Z3825,Z610,Z610⟩,Z1322,(R u71 Z1991 71),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z769,(R Z3989 u96 96),Z769,Z769⟩,Z1481,(R (R Z2219 u105 105) u123 123),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z992,(R Z4099 u96 96),Z992,Z992⟩,Z1725,Z2412⟩,⟨⟨Z493,Z3545,Z493,Z493⟩,(R u71 Z1148 71),(R Z1874 u5 5),Z2613⟩,⟨⟨(R u6 Z648 6),Z3924,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1372 u89 89) u123 123),Z2023,Z2756⟩,⟨⟨(R u65 Z821 65),Z4007,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u26 Z1500 26),(R Z2273 u106 106),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2905,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z897 u90 90),Z4033,(R Z897 u90 90),(R Z897 u90 90)⟩,(R u63 Z1553 63),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z315,Z3325,Z315,Z315⟩,⟨Z1039,Z4133,Z1039,Z1039⟩,Z1774,Z2467⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3661,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1193,(R u6 Z1918 6),Z2678⟩,⟨⟨(R u7 Z697 7),Z3955,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1393,(R u57 (R u42 Z2074 42) 57),Z2783⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u122 Z3089 122),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z929,Z4067,Z929,Z929⟩,(R (R Z1612 u64 64) u160 160),(R u42 Z2348 42)⟩,⟨⟨(R u1 Z383 1),Z3388,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1074 6),Z4151,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1803,(R u57 Z2496 57)⟩,⟨⟨Z578,Z3756,Z578,Z578⟩,(R u26 Z1272 26),Z1952,Z2695⟩,⟨⟨Z735,Z3973,Z735,Z735⟩,(R (R Z1451 u61 61) u157 157),Z2181,Z2807⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u122 Z3195 122),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R Z976 u52 52) u148 148),Z4085,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u42 Z1695 42),Z2389⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3491,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,(R u7 Z1118 7),Z1841,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z618,Z3897,Z618,Z618⟩,Z1339,(R u71 Z1999 71),Z2729⟩,⟨⟨(R Z789 u96 96),Z3995,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1485,Z2254,Z2833⟩⟩,⟨⟨⟨(R u7 Z293 7),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z999,Z4105,Z999,Z999⟩,(R Z1743 u106 106),Z2421⟩,⟨⟨Z500,Z3551,Z500,Z500⟩,(R u71 Z1155 71),Z1880,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z656 u142 142),Z3932,(R Z656 u142 142),(R Z656 u142 142)⟩,(R u26 Z1376 26),Z2034,Z2760⟩,⟨⟨Z845,Z4011,Z845,Z845⟩,(R (R Z1528 u90 90) u96 96),Z2277,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2909,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z903,Z4038,Z903,Z903⟩,(R (R Z1582 u96 96) u127 127),Z2332⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3352,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1048,Z4137,Z1048,Z1048⟩,Z1780,Z2473⟩,⟨⟨Z559,Z3668,Z559,Z559⟩,(R Z1213 u96 96),(R u6 Z1924 6),Z2682⟩,⟨⟨(R u7 Z704 7),Z3961,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1409,(R u57 Z2081 57),Z2787⟩⟩,⟨⟨⟨Z161,(R u122 Z3093 122),Z161,Z161⟩,⟨Z937,Z4071,Z937,Z937⟩,(R u1 Z1647 1),Z2359⟩,⟨⟨(R u65 Z396 65),Z3425,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4156,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u57 Z2503 57)⟩,⟨⟨Z596,Z3810,Z596,Z596⟩,(R u26 Z1281 26),(R u7 Z1967 7),Z2700⟩,⟨⟨Z749,Z3979,Z749,Z749⟩,Z1457,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3199,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z982,(R Z4090 u96 96),Z982,Z982⟩,(R u42 Z1701 42),(R u63 Z2394 63)⟩,⟨⟨Z474,Z3501,Z474,Z474⟩,(R u7 Z1126 7),Z1847,(R u122 Z2581 122)⟩,⟨⟨(R Z627 u69 69),Z3904,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z2004 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z798 1),Z3999,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1490,Z2258,Z2839⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3307,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1003,Z4109,Z1003,Z1003⟩,Z1748,Z2435⟩,⟨⟨Z507,Z3606,Z507,Z507⟩,Z1168,Z1886,Z2630⟩,⟨⟨(R u70 Z668 70),Z3941,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1380,Z2043,Z2765⟩,⟨⟨(R u26 Z856 26),Z4018,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1534,Z2289,Z2887⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2892,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z872,Z4024,Z872,Z872⟩,(R u63 Z1541 63),Z2304⟩,⟨⟨(R u71 Z308 71),Z3317,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1025 u5 5),Z4125,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1760,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z521,Z3633,Z521,Z521⟩,Z1178,(R Z1900 u69 69),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z677 70),Z3946,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u26 Z1386 26),Z2054,Z2771⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z2928 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z916,Z4043,Z916,Z916⟩,Z1590,Z2339⟩,⟨⟨Z368,Z3376,Z368,Z368⟩,⟨(R u6 Z1060 6),Z4143,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1794,Z2483⟩,⟨⟨Z569,Z3743,Z569,Z569⟩,(R u57 (R u26 Z1226 26) 57),(R u70 Z1941 70),Z2688⟩,⟨⟨(R u71 Z721 71),Z3966,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1423 u90 90) u96 96),(R u42 Z2135 42),Z2793⟩⟩,⟨⟨⟨Z188,Z3158,Z188,Z188⟩,⟨Z950,(R Z4077 u96 96),Z950,Z950⟩,(R u1 Z1656 1),(R Z2377 u106 106)⟩,⟨⟨(R u26 Z424 26),Z3446,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u70 Z1099 70),Z4163,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1828,Z2547⟩,⟨⟨(R Z606 u5 5),Z3820,(R Z606 u5 5),(R Z606 u5 5)⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R u7 Z1977 7),Z2712⟩,⟨⟨Z760,Z3986,Z760,Z760⟩,(R Z1478 u125 125),Z2203,(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3204,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z988,(R Z4096 u96 96),Z988,Z988⟩,(R Z1716 u2 2),Z2404⟩,⟨⟨Z484,Z3521,Z484,Z484⟩,(R u71 Z1142 71),Z1852,Z2594⟩,⟨⟨(R u6 Z642 6),Z3916,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1365,Z2017,Z2753⟩,⟨⟨(R u1 Z808 1),Z4004,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1496,Z2269,(R Z2856 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2901,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z892 u90 90),Z4028,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u63 Z1549 63),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 Z312 71),Z3321,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1034,Z4129,Z1034,Z1034⟩,Z1771,Z2463⟩,⟨⟨Z528,Z3644,Z528,Z528⟩,Z1187,(R u6 Z1912 6),Z2675⟩,⟨⟨(R u7 Z691 7),Z3952,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u26 Z1390 26),(R u57 (R u42 Z2067 42) 57),Z2780⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u122 (R u121 Z2977 121) 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z925,Z4063,Z925,Z925⟩,(R (R Z1609 u64 64) u160 160),Z2343⟩,⟨⟨(R u1 Z377 1),Z3384,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1069 6),Z4148,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1798,Z2487⟩,⟨⟨Z575,Z3752,Z575,Z575⟩,(R u57 Z1234 57),(R u70 Z1949 70),Z2692⟩,⟨⟨(R u71 Z729 71),Z3970,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1439,(R (R (R u42 Z2142 42) u58 58) u170 170),Z2804⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z963,Z4082,Z963,Z963⟩,(R u65 Z1679 65),(R u63 Z2385 63)⟩,⟨⟨(R u26 Z433 26),Z3472,(R u26 Z433 26),(R u26 Z433 26)⟩,Z1105,Z1835,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z612,Z3854,Z612,Z612⟩,Z1333,(R u71 Z1993 71),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z772,(R Z3990 u96 96),Z772,Z772⟩,(R u26 Z1482 26),(R (R Z2220 u105 105) u123 123),(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z994,(R Z4100 u96 96),Z994,Z994⟩,Z1731,Z2413⟩,⟨⟨Z495,Z3546,Z495,Z495⟩,(R u71 Z1150 71),(R Z1875 u5 5),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z650 6),Z3926,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1373 u123 123),Z2025,Z2757⟩,⟨⟨(R u65 Z824 65),Z4008,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1505,Z2274,Z2862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2906,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z4034,Z898,Z898⟩,Z1555,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3327,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1041,Z4134,Z1041,Z1041⟩,Z1775,Z2469⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3663,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1196,(R u6 Z1920 6),Z2679⟩,⟨⟨(R u7 Z700 7),Z3956,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1394,(R u57 Z2076 57),Z2784⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u122 Z3090 122),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z931,Z4068,Z931,Z931⟩,(R (R Z1613 u64 64) u160 160),Z2353⟩,⟨⟨(R u1 Z385 1),Z3390,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1076 6),Z4153,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1806,(R u57 Z2497 57)⟩,⟨⟨Z579,Z3757,Z579,Z579⟩,(R u26 Z1274 26),Z1958,Z2697⟩,⟨⟨Z739,Z3974,Z739,Z739⟩,(R (R Z1452 u61 61) u157 157),Z2185,(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u122 Z3196 122),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R Z977 u52 52) u148 148),Z4086,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1696,(R u63 Z2390 63)⟩,⟨⟨Z448,Z3495,Z448,Z448⟩,(R u7 Z1120 7),Z1842,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z619,Z3898,Z619,Z619⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z2000 71),Z2730⟩,⟨⟨(R Z790 u96 96),Z3996,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u26 Z1486 26),Z2255,Z2835⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3301,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1000,Z4106,Z1000,Z1000⟩,(R Z1744 u106 106),(R Z2432 u127 127)⟩,⟨⟨Z503,Z3583,Z503,Z503⟩,(R u71 Z1156 71),Z1881,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u70 Z661 70),Z3934,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u26 Z1377 26),Z2035,Z2761⟩,⟨⟨(R u26 Z847 26),Z4012,(R u26 Z847 26),(R u26 Z847 26)⟩,(R (R Z1529 u90 90) u96 96),Z2278,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2910,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z905,Z4039,Z905,Z905⟩,(R (R Z1583 u96 96) u127 127),(R u42 Z2334 42)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3353,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1051 u69 69),Z4138,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1783,Z2475⟩,⟨⟨Z560,Z3670,Z560,Z560⟩,(R Z1215 u96 96),(R u6 Z1925 6),Z2683⟩,⟨⟨(R u7 Z706 7),Z3962,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1410,(R u57 Z2083 57),Z2788⟩⟩,⟨⟨⟨(R Z162 u2 2),(R u122 Z3094 122),(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z939,Z4072,Z939,Z939⟩,(R u1 Z1649 1),Z2363⟩,⟨⟨(R u65 Z399 65),Z3427,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4158,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u57 Z2505 57)⟩,⟨⟨Z599,Z3811,Z599,Z599⟩,(R u26 Z1283 26),(R u7 Z1968 7),Z2701⟩,⟨⟨Z751,Z3980,Z751,Z751⟩,Z1462,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2812⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3200,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z983,(R Z4092 u96 96),Z983,Z983⟩,(R u42 Z1704 42),(R u63 Z2396 63)⟩,⟨⟨Z477,Z3505,Z477,Z477⟩,(R u7 Z1127 7),Z1848,(R u122 Z2582 122)⟩,⟨⟨(R Z628 u69 69),Z3906,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1348 u59 59) u155 155),Z2005,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z800 1),Z4000,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1491,Z2259,Z2844⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3312 u96 96) u127 127),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z4110,Z1004,Z1004⟩,Z1749,Z2437⟩,⟨⟨Z510,Z3608,Z510,Z510⟩,Z1170,Z1889,Z2639⟩,⟨⟨(R u70 Z670 70),Z3942,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1381,Z2045,Z2766⟩,⟨⟨Z858,(R Z4019 u96 96),Z858,Z858⟩,Z1535,(R (R Z2297 u61 61) u173 173),Z2888⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313024 ok2313024)
