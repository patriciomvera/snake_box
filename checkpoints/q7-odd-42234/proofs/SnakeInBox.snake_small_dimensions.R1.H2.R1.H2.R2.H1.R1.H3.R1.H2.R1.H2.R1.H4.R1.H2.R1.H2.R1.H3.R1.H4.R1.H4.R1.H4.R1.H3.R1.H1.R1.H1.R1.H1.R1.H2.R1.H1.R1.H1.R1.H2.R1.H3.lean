import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3424597) (lf 548899) (lf 548899)) (node (lf 101716168335497) (lf 138554169589866) (lf 101716168335497) (lf 101716168335497)) (lf 44535120453701) (lf 15772475619)) (node (node (lf 1433759) (lf 14228168788) (lf 1433759) (lf 1433759)) (lf 12148170915) (lf 62128917192777) (lf 62129856897103)) (node (node (lf 18143619768329) (lf 14228267092) (lf 18143619768329) (lf 18143619768329)) (lf 105016045559987) (lf 136903762043081) (lf 1024107)) (node (node (lf 53328528793625) (lf 126456320278586) (lf 53328528793625) (lf 53328528793625)) (lf 12685090993) (lf 9298167940976811278492) (lf 3178765))) (node (node (node (lf 565253) (lf 3473761) (lf 565253) (lf 565253)) (lf 129204361715875) (lf 7969930299079227113608) (lf 131407277777063)) (node (node (lf 1234000593027235859) (lf 16912523388) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 103916265447573) (lf 8855446076609772716176) (lf 140203773485287)) (node (node (lf 7969822190145161576596) (lf 16644186232) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33539064504365) (lf 9150562459341049888920) (lf 16980345020)) (node (node (lf 15235080355) (lf 139651399532616) (lf 15235080355) (lf 15235080355)) (lf 15235326147) (lf 69825364418591) (lf 3277079))) (node (node (node (lf 79791760533807327459983364) (lf 3342701) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 846773498580123812) (lf 981897982156300482) (lf 136905372803273)) (node (node (lf 29139004497941) (lf 14228185172) (lf 29139004497941) (lf 29139004497941)) (lf 104465954128038) (lf 1531274456545656852) (lf 1657386792661942320)) (node (node (lf 981871590655615122) (lf 139648178307096) (lf 981871590655615122) (lf 981871590655615122)) (lf 16980091061) (lf 999920078253801626) (lf 17249067261)) (node (node (lf 99517413531813) (lf 131955757547606) (lf 99517413531813) (lf 99517413531813)) (lf 117111478853827) (lf 140202699579551) (lf 3522857))) (node (node (node (lf 1417349) (lf 3219847) (lf 1417349) (lf 1417349)) (lf 1450033) (lf 5436465223) (lf 130857655943338)) (node (node (lf 47830433718291) (lf 16644104312) (lf 47830433718291) (lf 47830433718291)) (lf 2039993) (lf 119311441748167) (lf 3080313)) (node (node (lf 14832607389) (lf 116560312827956) (lf 14832607389) (lf 14832607389)) (lf 17114325167) (lf 123709890977949) (lf 17248952545)) (node (node (lf 15503532199) (lf 136354475212896) (lf 15503532199) (lf 15503532199)) (lf 98531217785703672605851654) (lf 123710025212121) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (node (lf 128104984289417) (lf 139654083887216) (lf 128104984289417) (lf 128104984289417)) (lf 1477220814650114056) (lf 15772442787)) (node (node (lf 1187857) (lf 15033171973) (lf 1187857) (lf 1187857)) (lf 1466515) (lf 132505178595533) (lf 69826438291535)) (node (node (lf 10330428900450345598984) (lf 14630920282) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 103916399648923) (lf 136904298930389) (lf 1040475)) (node (node (lf 15100813471) (lf 138550948364346) (lf 15100813471) (lf 15100813471)) (lf 17248526497) (lf 53332690034775) (lf 3293453))) (node (node (node (lf 1613957) (lf 3391845) (lf 1613957) (lf 1613957)) (lf 1053937981860438178) (lf 8560262142083443753096) (lf 131407143297191)) (node (node (lf 14161191059) (lf 1187975) (lf 14161191059) (lf 14161191059)) (lf 846777897163571364) (lf 14295916691) (lf 140203773485231)) (node (node (lf 1269787) (lf 17046839422) (lf 1269787) (lf 1269787)) (lf 11658900734477227884572) (lf 12765570287955624935450) (lf 141304358887647)) (node (node (lf 1351717) (lf 14227898452) (lf 1351717) (lf 1351717)) (lf 14161633475) (lf 123710025195679) (lf 3490073))) (node (node (node (lf 7379382255801213173892) (lf 3457393) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228243495) (lf 5436448837) (lf 1117024664621465800)) (node (node (lf 99516071190675) (lf 14630838362) (lf 99516071190675) (lf 99516071190675)) (lf 104465551376534) (lf 121510330671253) (lf 132506789224625)) (node (node (lf 4093878293) (lf 116559507521576) (lf 4093878293) (lf 4093878293)) (lf 139100905971869) (lf 53332555817045) (lf 141304358904033)) (node (node (lf 810742502202318980) (lf 123159932829786) (lf 810742502202318980) (lf 810742502202318980)) (lf 918844288368394372) (lf 9371954918371161129118) (lf 3391797))) (node (node (node (lf 1679533) (lf 3441023) (lf 1679533) (lf 1679533)) (lf 11879702701) (lf 14966989007) (lf 8389533803)) (node (node (lf 87421443301523) (lf 17046757502) (lf 87421443301523) (lf 87421443301523)) (lf 12416622761) (lf 999917878962176198) (lf 25233924152)) (node (node (lf 4228112407) (lf 12080414772) (lf 4228112407) (lf 4228112407)) (lf 17114325179) (lf 139103053766861) (lf 3195139)) (node (node (lf 15503581351) (lf 15704342628) (lf 15503581351) (lf 15503581351)) (lf 118211393167559) (lf 123710025179297) (lf 3342663)))) (node (node (node (node (lf 1335443) (lf 3490135) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 128107132035271) (lf 1892455)) (node (node (lf 663569) (lf 15435874309) (lf 663569) (lf 663569)) (lf 31339638464533) (lf 123709085556937) (lf 140203907735787)) (node (node (lf 101715094462613) (lf 1187940) (lf 101715094462613) (lf 101715094462613)) (lf 105015911211163) (lf 136903762026649) (lf 745531)) (node (node (lf 15100813465) (lf 119860189937736) (lf 15100813465) (lf 15100813465)) (lf 1153025970829459616) (lf 53332690001999) (lf 3244303))) (node (node (node (lf 581639) (lf 3359079) (lf 581639) (lf 581639)) (lf 368677) (lf 129206509478091) (lf 1071984270166769830)) (node (node (lf 12013756563) (lf 11275395112) (lf 12013756563) (lf 12013756563)) (lf 846777897163456660) (lf 14698569923) (lf 9372026984762366017710)) (node (node (lf 120407194837147) (lf 116558433779736) (lf 120407194837147) (lf 120407194837147)) (lf 16980091067) (lf 121510733439179) (lf 140754603065566)) (node (node (lf 29140078370853) (lf 136353669906516) (lf 29140078370853) (lf 29140078370853)) (lf 55530236715075) (lf 140202833862863) (lf 3277089))) (node (node (node (lf 630801) (lf 3375481) (lf 630801) (lf 630801)) (lf 16040468655) (lf 14027432139) (lf 1117024664621220008)) (node (node (lf 99516339658901) (lf 1106020) (lf 99516339658901) (lf 99516339658901)) (lf 66524279119897) (lf 990909030104334484) (lf 1153054011731607728)) (node (node (lf 10537361557) (lf 11275108392) (lf 10537361557) (lf 10537361557)) (lf 11732696719070832476190) (lf 51133398294557) (lf 141304224751841)) (node (node (lf 56628003282983) (lf 131956025983066) (lf 56628003282983) (lf 56628003282983)) (lf 1630279) (lf 53332690051105) (lf 3277117))) (node (node (node (lf 647185) (lf 1187973) (lf 647185) (lf 647185)) (lf 16174686383) (lf 16040714443) (lf 7584129069)) (node (node (lf 118208171548823) (lf 11275477032) (lf 118208171548823) (lf 118208171548823)) (lf 136901614280873) (lf 999917328870719638) (lf 136904835801273)) (node (node (lf 14966595743) (lf 138550545711156) (lf 14966595743) (lf 14966595743)) (lf 17114325151) (lf 123709890928797) (lf 3449251)) (node (node (lf 10920688686960707141640) (lf 17046683748) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 127007486173379) (lf 141302345474209) (lf 3457353)))) (node (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (lf 102815948431523) (lf 128107668906181) (lf 131407277777123)) (node (node (lf 1712273) (lf 16107044869) (lf 1712273) (lf 1712273)) (lf 1387141674136010772) (lf 8265082710607389065360) (lf 132507192058063)) (node (node (lf 119307817394325) (lf 15704662122) (lf 119307817394325) (lf 119307817394325)) (lf 855787295844155546) (lf 136903761928345) (lf 17181941980)) (node (node (lf 11476967587) (lf 128656283091016) (lf 11476967587) (lf 11476967587)) (lf 4765294659) (lf 69825498701855) (lf 3195157))) (node (node (node (lf 1630343) (lf 3506535) (lf 1630343) (lf 1630343)) (lf 12684992683) (lf 120410416439491) (lf 132506789404841)) (node (node (lf 29138736029715) (lf 12483354682) (lf 29138736029715) (lf 29138736029715)) (lf 12819308695) (lf 51132995510293) (lf 9372022478413690945710)) (node (node (lf 120407194820755) (lf 126454038577176) (lf 120407194820755) (lf 120407194820755)) (lf 139100906021037) (lf 122610245001371) (lf 140203706269886)) (node (node (lf 88253503491431971867082756) (lf 123159664394326) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 55531042054213) (lf 122610245099679) (lf 3408169))) (node (node (node (lf 1286289) (lf 3473785) (lf 1286289) (lf 1286289)) (lf 12819226791) (lf 14832771277) (lf 131407411765419)) (node (node (lf 7822122132367603810436) (lf 15704580202) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12416622745) (lf 188022797295686) (lf 1859763)) (node (node (lf 12684894365) (lf 136350717116456) (lf 12684894365) (lf 12684894365)) (lf 17114325179) (lf 105181121531399715726917660) (lf 17249050849)) (node (node (lf 11342766243) (lf 15033204832) (lf 11342766243) (lf 11342766243)) (lf 56630687899719) (lf 12986944728738600452128) (lf 3350935))) (node (node (node (lf 1695889) (lf 12482723845) (lf 1695889) (lf 1695889)) (lf 16174686377) (lf 8781650092566125297862) (lf 1957999)) (node (node (lf 14429708439) (lf 12483436602) (lf 14429708439) (lf 14429708439)) (lf 16711622809) (lf 119311441764505) (lf 136904768684216)) (node (node (lf 12819095703) (lf 117660227125306) (lf 12819095703) (lf 12819095703)) (lf 12819308721) (lf 139103053717661) (lf 3383707)) (node (node (lf 97318121824421) (lf 138553901154406) (lf 97318121824421) (lf 97318121824421)) (lf 8486430125394151096454) (lf 9445746397716005191840) (lf 3178833))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473749) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128105521160359) (lf 139653681234026) (lf 128105521160359) (lf 128105521160359)) (lf 40136939708425) (lf 15504007363)) (node (node (lf 1695903) (lf 14362386518) (lf 1695903) (lf 1695903)) (lf 12148170899) (lf 101553901283135817486237712) (lf 62129856897071)) (node (node (lf 31338296188937) (lf 14362001425) (lf 31338296188937) (lf 31338296188937)) (lf 105016045559979) (lf 119311441666201) (lf 1024091)) (node (node (lf 53328528777241) (lf 128655343566906) (lf 53328528777241) (lf 53328528777241)) (lf 17248526521) (lf 9298154428528259072156) (lf 3195149))) (node (node (node (lf 1122437) (lf 3490145) (lf 1122437) (lf 1122437)) (lf 129205167055019) (lf 8560226109437932765320) (lf 128108608413863)) (node (node (lf 10134659219) (lf 17046683653) (lf 10134659219) (lf 10134659219)) (lf 101716973625493) (lf 14430150867) (lf 131407411994831)) (node (node (lf 7969822186296669536392) (lf 16912449553) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33539064504349) (lf 9150593986187843141784) (lf 140754468700348)) (node (node (lf 12013887651) (lf 117661971955796) (lf 12013887651) (lf 12013887651)) (lf 13624729795) (lf 123710025195735) (lf 3326231))) (node (node (node (lf 79791760605864921497911300) (lf 3211631) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1433647) (lf 1053955576194228418) (lf 136905372803241)) (node (node (lf 46732801155093) (lf 14362001415) (lf 46732801155093) (lf 46732801155093)) (lf 104465954128022) (lf 121510599237829) (lf 141303419363561)) (node (node (lf 1286173) (lf 98967321215016) (lf 1286173) (lf 1286173)) (lf 16980091053) (lf 990912328639266970) (lf 141304358969585)) (node (node (lf 774711505958748292) (lf 136353804124246) (lf 774711505958748292) (lf 774711505958748292)) (lf 117111747289283) (lf 9371954918371161194702) (lf 3178801))) (node (node (node (lf 1679493) (lf 3416479) (lf 1679493) (lf 1679493)) (lf 11215841098488869093392) (lf 7449862223) (lf 129207784521898)) (node (node (lf 47830836387863) (lf 16912449543) (lf 47830836387863) (lf 47830836387863)) (lf 12416524441) (lf 122610110881991) (lf 25233924152)) (node (node (lf 1302559) (lf 117659824472116) (lf 1302559) (lf 1302559)) (lf 17114325151) (lf 121510733455565) (lf 9482770506747171700960)) (node (node (lf 11745419427) (lf 138553498501216) (lf 11745419427) (lf 11745419427)) (lf 113812943986883) (lf 123710025212113) (lf 3211591)))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 1204359) (lf 1204359)) (node (lf 6789194545579406164104) (lf 138555109113976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1477224663142154248) (lf 1053968771877191842)) (node (node (lf 139273) (lf 15033475168) (lf 139273) (lf 139273)) (lf 12550824099) (lf 123709085573321) (lf 69826438291503)) (node (node (lf 10330428900450345582600) (lf 15033171985) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 103916399583387) (lf 123709622493337) (lf 1040443)) (node (node (lf 10805813401) (lf 139650460008506) (lf 10805813401) (lf 10805813401)) (lf 17248428193) (lf 53332690034767) (lf 3326221))) (node (node (node (lf 73735) (lf 3457381) (lf 73735) (lf 73735)) (lf 1053944578930204834) (lf 1663051) (lf 1071984270166999238)) (node (node (lf 10403111059) (lf 10200743943) (lf 10403111059) (lf 10403111059)) (lf 846777897163571348) (lf 14698602707) (lf 140203773452495)) (node (node (lf 10404224882845128286226) (lf 92369177608216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12685107381) (lf 122610379350227) (lf 141304358887615)) (node (node (lf 29139809902627) (lf 126458065109076) (lf 29139809902627) (lf 29139809902627)) (lf 15235375299) (lf 123710025162959) (lf 3522841))) (node (node (node (lf 7379454313395251101828) (lf 3482023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449468967) (lf 6241755205) (lf 1117024664621465768)) (node (node (lf 117108257235091) (lf 15033171975) (lf 117108257235091) (lf 117108257235091)) (lf 1515577) (lf 990910679573217476) (lf 1153054011731804368)) (node (node (lf 6241361941) (lf 117659019165736) (lf 6241361941) (lf 6241361941)) (lf 9298010295745849426076) (lf 68725987057755) (lf 17249067249)) (node (node (lf 1368103) (lf 14630551642) (lf 1368103) (lf 1368103)) (lf 954873085387358340) (lf 9371954918370892693662) (lf 3473717))) (node (node (node (lf 918828892453732484) (lf 1089543) (lf 918828892453732484) (lf 918828892453732484)) (lf 132503030849709) (lf 16040730831) (lf 8389484645)) (node (node (lf 10268893331) (lf 10200743953) (lf 10268893331) (lf 10268893331)) (lf 12416622745) (lf 999917878962176150) (lf 141303956185305)) (node (node (lf 6375858207) (lf 128654940913716) (lf 6375858207) (lf 6375858207)) (lf 140200551866543) (lf 139103053766813) (lf 3219847)) (node (node (lf 8486285992611741450374) (lf 16107044964) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 127007486189767) (lf 141302345490641) (lf 3375433)))) (node (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (lf 8560118009301034107016) (lf 114912455614601) (lf 196819964190790)) (node (node (lf 1187977) (lf 15436128358) (lf 1187977) (lf 1187977)) (lf 1387141674337476644) (lf 132505178579145) (lf 132507192090831)) (node (node (lf 119307280507029) (lf 15435874321) (lf 119307280507029) (lf 119307280507029)) (lf 102816351084699) (lf 136904298930377) (lf 2072701)) (node (node (lf 8264866511433774596240) (lf 123158724870216) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1153025970829394080) (lf 69825498701911) (lf 3260687))) (node (node (node (lf 1122439) (lf 3408231) (lf 1122439) (lf 1122439)) (lf 499757) (lf 120410282221763) (lf 1071983720075411622)) (node (node (lf 14161240211) (lf 12080021511) (lf 14161240211) (lf 14161240211)) (lf 12819308723) (lf 14698569875) (lf 8855513644349823500462)) (node (node (lf 102814874558611) (lf 119856968712216) (lf 102814874558611) (lf 102814874558611)) (lf 103916399665325) (lf 121510733439131) (lf 140754603065534)) (node (node (lf 55528357437477) (lf 138552693194836) (lf 55528357437477) (lf 55528357437477)) (lf 46734412128323) (lf 140202833862815) (lf 3359011))) (node (node (node (lf 368669) (lf 3408249) (lf 368669) (lf 368669)) (lf 11745452199) (lf 13758980293) (lf 1925227)) (node (node (lf 117110136316053) (lf 15435874311) (lf 117110136316053) (lf 117110136316053)) (lf 66524279021593) (lf 990910679573102740) (lf 9445818464106941382832)) (node (node (lf 12684861595) (lf 126455112319016) (lf 12684861595) (lf 12684861595)) (lf 1564859) (lf 53332555767885) (lf 17249050873)) (node (node (lf 56628003266595) (lf 136354072559706) (lf 56628003266595) (lf 56628003266595)) (lf 56629748359235) (lf 53332689952801) (lf 3309885))) (node (node (node (lf 9961593105864873607174) (lf 10201636888) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879686313) (lf 14966972615) (lf 8389435469)) (node (node (lf 14429659287) (lf 12080021521) (lf 14429659287) (lf 14429659287)) (lf 136901614280857) (lf 123709622509781) (lf 140754200363224)) (node (node (lf 10671579287) (lf 139650057355316) (lf 10671579287) (lf 10671579287)) (lf 12819341489) (lf 139103322218701) (lf 3482023)) (node (node (lf 10920724715757726105608) (lf 128658296356966) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 127008023044291) (lf 123709622460577) (lf 3490121)))) (node (node (node (node (lf 73733) (lf 3375457) (lf 73733) (lf 73733)) (lf 129204227498147) (lf 128106595131529) (lf 128108608643271)) (node (node (lf 1204243) (lf 16107217008) (lf 1204243) (lf 1204243)) (lf 11363464596172608667668) (lf 8855378520966094717072) (lf 132507192058031)) (node (node (lf 119309428007061) (lf 16107044881) (lf 119309428007061) (lf 119309428007061)) (lf 846779546229620890) (lf 9150593986187843240136) (lf 17181941948)) (node (node (lf 15235063971) (lf 131954818023496) (lf 15235063971) (lf 15235063971)) (lf 13356277955) (lf 69825364451415) (lf 3277077))) (node (node (node (lf 1122313) (lf 3539303) (lf 1122313) (lf 1122313)) (lf 11879686309) (lf 129206509461699) (lf 136904835915977)) (node (node (lf 46730922074131) (lf 13422362631) (lf 46730922074131) (lf 46730922074131)) (lf 12819259543) (lf 186923151433796) (lf 1974385)) (node (node (lf 120409073901723) (lf 128653061865496) (lf 120409073901723) (lf 120409073901723)) (lf 139100906021021) (lf 120410684874907) (lf 141304359002361)) (node (node (lf 95119098552483) (lf 14362116182) (lf 95119098552483) (lf 95119098552483)) (lf 55531042086981) (lf 140202699612367) (lf 3424553))) (node (node (node (lf 1417361) (lf 3506553) (lf 1417361) (lf 1417361)) (lf 16040452263) (lf 14832738501) (lf 129207851638955)) (node (node (lf 7822230220957683957892) (lf 16107044871) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16711622837) (lf 188022797295638) (lf 1728691)) (node (node (lf 14832378013) (lf 138549740404776) (lf 14832378013) (lf 14832378013)) (lf 1564847) (lf 123709890978005) (lf 141303956250849)) (node (node (lf 127004935774371) (lf 126458870415456) (lf 127004935774371) (lf 127004935774371)) (lf 56630687883331) (lf 1585320401457348640) (lf 3547567))) (node (node (node (lf 1302663) (lf 12483338298) (lf 1302663) (lf 1302663)) (lf 8855234388183685070992) (lf 1712209) (lf 62129856929895)) (node (node (lf 7895918115861830975622) (lf 13422362641) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136901614182553) (lf 123709622509769) (lf 1153058409375531192)) (node (node (lf 14966579351) (lf 119859250413626) (lf 14966579351) (lf 14966579351)) (lf 17248542905) (lf 9298167940976811344076) (lf 3178761)) (node (node (lf 128104447402149) (lf 139653412798566) (lf 128104447402149) (lf 128104447402149)) (lf 8486466154191170060422) (lf 9445746397716005126304) (lf 3342673))))) (node (node (node (node (node (lf 1204357) (lf 3490133) (lf 1204357) (lf 1204357)) (node (lf 128104447402121) (lf 136355548954736) (lf 128104447402121) (lf 128104447402121)) (lf 1477224663142154308) (lf 15504007331)) (node (node (lf 1695919) (lf 14630469637) (lf 1695919) (lf 1695919)) (lf 1532083) (lf 114912858317001) (lf 69826572574767)) (node (node (lf 10330428900450345598996) (lf 14362484822) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 105016045559963) (lf 136903762043033) (lf 1024059)) (node (node (lf 10625473221738958618640) (lf 131953878499386) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12685025441) (lf 9298167940976408625308) (lf 3244301))) (node (node (node (lf 1220741) (lf 3514795) (lf 1220741) (lf 1220741)) (lf 129205167022243) (lf 8560262138234951729288) (lf 131407143526599)) (node (node (lf 10403094675) (lf 17046741118) (lf 10403094675) (lf 10403094675)) (lf 103915996881045) (lf 14698586323) (lf 131407411994799)) (node (node (lf 7969822190145161576584) (lf 16912621692) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 68723570860085) (lf 9150593986187708924056) (lf 2089087)) (node (node (lf 15235113123) (lf 119860995244116) (lf 15235113123) (lf 15235113123)) (lf 14161600707) (lf 123710025195727) (lf 3408153))) (node (node (node (lf 110512261243017) (lf 3285391) (lf 110512261243017) (lf 110512261243017)) (lf 3288719399) (lf 1679437) (lf 132506789159081)) (node (node (lf 46732801187861) (lf 14362402902) (lf 46732801187861) (lf 46732801187861)) (lf 101167016493206) (lf 121510599237781) (lf 132507192074417)) (node (node (lf 2214830101) (lf 102265856147496) (lf 2214830101) (lf 2214830101)) (lf 16980091037) (lf 999919527894007962) (lf 141304358969569)) (node (node (lf 810740302977712260) (lf 138552827412566) (lf 810740302977712260) (lf 810740302977712260)) (lf 117111747322053) (lf 8265145767599913156766) (lf 3211569))) (node (node (node (lf 1417373) (lf 3359103) (lf 1417373) (lf 1417373)) (lf 11216124826914795126800) (lf 14027448523) (lf 1071985919098699946)) (node (node (lf 10256524826167014998022) (lf 16912539772) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 16711622825) (lf 122610110881943) (lf 25233924152)) (node (node (lf 2214846487) (lf 119858847760436) (lf 2214846487) (lf 2214846487)) (lf 12819325103) (lf 139103053766869) (lf 3162371)) (node (node (lf 127005338427555) (lf 139653010145376) (lf 127005338427555) (lf 127005338427555)) (lf 118210990497987) (lf 141302345490653) (lf 3227975)))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 8560118009301034123428) (lf 139654620758136) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1477224663142137864) (lf 6778560549)) (node (node (lf 270353) (lf 819205) (lf 270353) (lf 270353)) (lf 12550824083) (lf 132505178595529) (lf 110621361578709332567638062)) (node (node (lf 88520954929301) (lf 15033573472) (lf 88520954929301) (lf 88520954929301)) (lf 105015911276715) (lf 136903762026697) (lf 876635)) (node (node (lf 123705863938201) (lf 116561655005256) (lf 123705863938201) (lf 123705863938201)) (lf 855787295642878112) (lf 69825498701915) (lf 3162383))) (node (node (node (lf 188423) (lf 3506533) (lf 188423) (lf 188423)) (lf 1417261) (lf 12175328513094859710530) (lf 1071984270166999206)) (node (node (lf 12013723795) (lf 10201653272) (lf 12013723795) (lf 12013723795)) (lf 828761849185206420) (lf 14430134467) (lf 140203773452463)) (node (node (lf 10404369013426501156891) (lf 98966247473176) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12685107373) (lf 122610379350219) (lf 141304358756543)) (node (node (lf 55528088969251) (lf 128657088397396) (lf 55528088969251) (lf 55528088969251)) (lf 8338874188302428700867) (lf 140202833862871) (lf 3162395))) (node (node (node (lf 237585) (lf 3506545) (lf 237585) (lf 237585)) (lf 11879702695) (lf 630853) (lf 1080992019110232232)) (node (node (lf 117108525670547) (lf 15033491552) (lf 117108525670547) (lf 117108525670547)) (lf 31339638497305) (lf 990910679573217428) (lf 1153054011731804336)) (node (node (lf 6241624093) (lf 119858042454056) (lf 6241624093) (lf 6241624093)) (lf 1564735) (lf 53332555816989) (lf 17249067233)) (node (node (lf 25841275035683) (lf 126458467762266) (lf 25841275035683) (lf 25841275035683)) (lf 954875284410613892) (lf 9371950412022486253726) (lf 3506485))) (node (node (node (lf 253969) (lf 1106053) (lf 253969) (lf 253969)) (lf 11879702697) (lf 13893198023) (lf 8389533797)) (node (node (lf 118207768879251) (lf 10201735192) (lf 118207768879251) (lf 118207768879251)) (lf 16711622837) (lf 972895731106496662) (lf 141303956185273)) (node (node (lf 10805829787) (lf 131953475846196) (lf 10805829787) (lf 10805829787)) (lf 140200551866527) (lf 123709890928845) (lf 3227907)) (node (node (lf 1384489) (lf 16643981412) (lf 1384489) (lf 1384489)) (lf 127008023060679) (lf 123710025113761) (lf 3408201)))) (node (node (node (node (lf 1597603) (lf 3391835) (lf 1597603) (lf 1597603)) (lf 102816082665643) (lf 128107668906183) (lf 196819964190758)) (node (node (lf 1319057) (lf 15704342533) (lf 1319057) (lf 1319057)) (lf 1387141674337476628) (lf 132506252353741) (lf 132507192090799)) (node (node (lf 119307817394327) (lf 15436226662) (lf 119307817394327) (lf 119307817394327)) (lf 855787295844221098) (lf 123709622395033) (lf 1024061)) (node (node (lf 1306066984232058915) (lf 13422592072) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 1153025970560958624) (lf 53332690001951) (lf 3522835))) (node (node (node (lf 1237127) (lf 3424615) (lf 1237127) (lf 1237127)) (lf 11879686315) (lf 129206375243971) (lf 136905372803303)) (node (node (lf 7748434236364146507923) (lf 12080701492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416606375) (lf 8043744303020015894674) (lf 9372026984762365821102)) (node (node (lf 120409073885339) (lf 123155503644696) (lf 120409073885339) (lf 120409073885339)) (lf 103916399665309) (lf 121510733373595) (lf 140754602934462)) (node (node (lf 55528894308389) (lf 139652204838996) (lf 55528894308389) (lf 55528894308389)) (lf 55531042021443) (lf 122610245099727) (lf 3195173))) (node (node (node (lf 630829) (lf 3424633) (lf 630829) (lf 630829)) (lf 12819226795) (lf 14832738507) (lf 131407411962059)) (node (node (lf 117110136348821) (lf 15436144742) (lf 117110136348821) (lf 117110136348821)) (lf 1515701) (lf 1761367) (lf 1153054011328954544)) (node (node (lf 14832345243) (lf 128654135607336) (lf 14832345243) (lf 14832345243)) (lf 12819325103) (lf 68725987057749) (lf 141304224686305)) (node (node (lf 10846892702916925472774) (lf 138553095848026) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 47834058006599) (lf 53332555735073) (lf 3211583))) (node (node (node (lf 1302673) (lf 11275378728) (lf 1302673) (lf 1302673)) (lf 132503030833321) (lf 16040714439) (lf 8389435437)) (node (node (lf 118208171532435) (lf 12080783412) (lf 118208171532435) (lf 118208171532435)) (lf 12416524441) (lf 119311441764553) (lf 140754200363192)) (node (node (lf 12819095707) (lf 109963645616186) (lf 12819095707) (lf 12819095707)) (lf 12819341473) (lf 139103322218653) (lf 3514795)) (node (node (lf 10920724719606218145800) (lf 131956831289446) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 127008023109831) (lf 9445746397716005191888) (lf 3539273)))) (node (node (node (node (lf 172037) (lf 3408225) (lf 172037) (lf 172037)) (lf 129205167038635) (lf 128107668971721) (lf 128108608643239)) (node (node (lf 1543675923) (lf 16644087928) (lf 1543675923) (lf 1543675923)) (lf 103915996995733) (lf 8855446076609906966672) (lf 140203907735759)) (node (node (lf 6789122479188201341064) (lf 16107315312) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855786745484361882) (lf 8265118743802991411352) (lf 140754468700348)) (node (node (lf 11476983971) (lf 136352864600136) (lf 11476983971) (lf 11476983971)) (lf 13624713411) (lf 52232909938719) (lf 3162391))) (node (node (node (lf 40134926082057) (lf 3178861) (lf 40134926082057) (lf 40134926082057)) (lf 12685025453) (lf 129207314800843) (lf 136904835915945)) (node (node (lf 46731190509587) (lf 13422878792) (lf 46731190509587) (lf 46731190509587)) (lf 12013854871) (lf 186923151433748) (lf 7584211025)) (node (node (lf 120409073868947) (lf 136349643374616) (lf 120409073868947) (lf 120409073868947)) (lf 12685058221) (lf 999920078253867210) (lf 141304359002353)) (node (node (lf 99517145063587) (lf 126458199326806) (lf 99517145063587) (lf 99517145063587)) (lf 97926090784102505085681668) (lf 140202699612319) (lf 3457321))) (node (node (node (lf 1679505) (lf 3539321) (lf 1679505) (lf 1679505)) (lf 16040583343) (lf 990906280989769924) (lf 130857656139978)) (node (node (lf 7822230220957885309060) (lf 16107233392) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1515689) (lf 188022327394326) (lf 15168323762)) (node (node (lf 12684861589) (lf 139649252048936) (lf 12684861589) (lf 12684861589)) (lf 1564831) (lf 123709890977997) (lf 17249018097)) (node (node (lf 11745435815) (lf 128657893703776) (lf 11745435815) (lf 11745435815)) (lf 56630687948871) (lf 1585320401457250336) (lf 3227973))) (node (node (node (lf 1433735) (lf 13422862408) (lf 1433735) (lf 1433735)) (lf 1482931) (lf 62128917192783) (lf 69826572574827)) (node (node (lf 1253401) (lf 13422960712) (lf 1253401) (lf 1253401)) (lf 1531963) (lf 136904298930391) (lf 1153058409375531192)) (node (node (lf 14966841503) (lf 123157785346106) (lf 14966841503) (lf 14966841503)) (lf 17248542897) (lf 8265136760400524181660) (lf 3211529)) (node (node (lf 101716705222823) (lf 131957099724906) (lf 101716705222823) (lf 101716705222823)) (lf 8486466157489704943750) (lf 9445746397715736690848) (lf 3375445))))) (node (node (node (node (node (lf 1335429) (lf 3539285) (lf 1335429) (lf 1335429)) (node (lf 128104984289445) (lf 138554572243056) (lf 128104984289445) (lf 128104984289445)) (lf 12101424440460528091144) (lf 15772442819)) (node (node (lf 927837191354318982) (lf 14630821978) (lf 927837191354318982) (lf 927837191354318982)) (lf 1466531) (lf 123709085573325) (lf 69826438324327)) (node (node (lf 10330428896601853558792) (lf 14630469649) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103916399648939) (lf 123709622493385) (lf 1040491)) (node (node (lf 10805829785) (lf 136351925076026) (lf 10805829785) (lf 10805829785)) (lf 17248526513) (lf 1826911) (lf 3260685))) (node (node (node (lf 1351813) (lf 3375461) (lf 1351813) (lf 1351813)) (lf 837765199746654370) (lf 8560262142083443769480) (lf 127008828350631)) (node (node (lf 12013707411) (lf 1187847) (lf 12013707411) (lf 12013707411)) (lf 6936804533563976614036) (lf 14295916739) (lf 140203773485263)) (node (node (lf 7969822190145161560200) (lf 17046683665) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 68723570810909) (lf 1794139) (lf 1720444884026638398)) (node (node (lf 8338730055520019054755) (lf 123159530176596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 15235342531) (lf 140202833862875) (lf 3424537))) (node (node (node (lf 6198790635083801870468) (lf 3441009) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449485359) (lf 5436448843) (lf 136904835670185)) (node (node (lf 83418980840616371454885892) (lf 14630469639) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 104465954029718) (lf 119311307415701) (lf 141303419314353)) (node (node (lf 6241394717) (lf 109962437656616) (lf 6241394717) (lf 6241394717)) (lf 139100905971885) (lf 1810525) (lf 17249067257)) (node (node (lf 810742502000967812) (lf 139652339056726) (lf 810742502000967812) (lf 810742502000967812)) (lf 7822338331541218279556) (lf 9371954918371161194654) (lf 3375413))) (node (node (node (lf 1679517) (lf 3383707) (lf 1679517) (lf 1679517)) (lf 97318524526761) (lf 14027448519) (lf 7584178277)) (node (node (lf 10256777031044682629126) (lf 17046683655) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 16711622809) (lf 122609976533143) (lf 25233924152)) (node (node (lf 6375612447) (lf 123157382692916) (lf 6375612447) (lf 6375612447)) (lf 12819325087) (lf 121510733455517) (lf 3187075)) (node (node (lf 15503515811) (lf 15435874404) (lf 15503515811) (lf 15503515811)) (lf 127007083520195) (lf 141302345490649) (lf 3260743)))) (node (node (node (node (lf 1597575) (lf 3473751) (lf 1597575) (lf 1597575)) (node (lf 8560118005452542083208) (lf 139654889193596) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 128106595147973) (lf 195719848296484)) (node (node (lf 401425) (lf 1089636) (lf 401425) (lf 401425)) (lf 1482805) (lf 132506252353743) (lf 132507192090855)) (node (node (lf 84122774184073) (lf 819217) (lf 84122774184073) (lf 84122774184073)) (lf 105015911276699) (lf 119311307448473) (lf 876603)) (node (node (lf 15100813469) (lf 117661166649416) (lf 15100813469) (lf 15100813469)) (lf 1153025970829459632) (lf 53332690034719) (lf 3211535))) (node (node (node (lf 319495) (lf 3539301) (lf 319495) (lf 319495)) (lf 401453) (lf 120410416455883) (lf 1044962122311188646)) (node (node (lf 14161207443) (lf 11274616839) (lf 14161207443) (lf 14161207443)) (lf 846776247694688404) (lf 14430134419) (lf 9372026984762366017742)) (node (node (lf 102815008792731) (lf 102264782405656) (lf 102815008792731) (lf 102815008792731)) (lf 12685107357) (lf 122610379350171) (lf 140203773386943)) (node (node (lf 55528894275619) (lf 131955623329876) (lf 55528894275619) (lf 55528894275619)) (lf 1613893) (lf 123710025162911) (lf 3244321))) (node (node (node (lf 368657) (lf 3252619) (lf 368657) (lf 368657)) (lf 12819243183) (lf 761933) (lf 1117020816129196200)) (node (node (lf 117110136283283) (lf 819207) (lf 117110136283283) (lf 117110136283283)) (lf 66524279119913) (lf 972894631594852500) (lf 1085498367650955440)) (node (node (lf 10805813403) (lf 123156577386536) (lf 10805813403) (lf 10805813403)) (lf 1432179320012783646) (lf 68725718605909) (lf 141304224751857)) (node (node (lf 56627600613411) (lf 128657491050586) (lf 56627600613411) (lf 56627600613411)) (lf 954875284611965060) (lf 1843297) (lf 3522869))) (node (node (node (lf 385041) (lf 1089553) (lf 385041) (lf 385041)) (lf 132503030849705) (lf 14966972619) (lf 7584129101)) (node (node (lf 10671562903) (lf 11274616849) (lf 10671562903) (lf 10671562903)) (lf 101716973658265) (lf 999917878962077846) (lf 141303956054201)) (node (node (lf 10805829783) (lf 136351522422836) (lf 10805829783) (lf 10805829783)) (lf 17114325167) (lf 139103322218709) (lf 3416479)) (node (node (lf 10920724719606218145828) (lf 16912449636) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 118211393151171) (lf 141302345474265) (lf 3424585)))) (node (node (node (node (lf 873787397950718084) (lf 3342685) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204361732267) (lf 128107132035269) (lf 196819494158374)) (node (node (lf 1450129) (lf 15704563818) (lf 1450129) (lf 1450129)) (lf 1387139475112755220) (lf 132506252353737) (lf 140203907735783)) (node (node (lf 119309428007063) (lf 15704342545) (lf 119309428007063) (lf 119309428007063)) (lf 855787295844221082) (lf 136904298930329) (lf 141304224522429)) (node (node (lf 11208532131) (lf 126457259802696) (lf 11208532131) (lf 11208532131)) (lf 1153024871049330848) (lf 69825498701903) (lf 3178773))) (node (node (node (lf 1368199) (lf 3457383) (lf 1368199) (lf 1368199)) (lf 11611234469) (lf 129207314784459) (lf 132506789404873)) (node (node (lf 1220629) (lf 12482723847) (lf 1220629) (lf 1220629)) (lf 12416606359) (lf 1744981) (lf 9372026984762097385646)) (node (node (lf 102815008776339) (lf 10201366552) (lf 102815008776339) (lf 102815008776339)) (lf 139100906021045) (lf 122610245066907) (lf 1153061708313116862)) (node (node (lf 55528894341157) (lf 119861129461846) (lf 55528894341157) (lf 55528894341157)) (lf 55530505183301) (lf 140202699612375) (lf 3162407))) (node (node (node (lf 9887797121271134814212) (lf 3449251) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040452267) (lf 14027432133) (lf 131407411962027)) (node (node (lf 6641530511650192507012) (lf 15704342535) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12416622761) (lf 52232641372183) (lf 1859795)) (node (node (lf 10805813397) (lf 131952670539816) (lf 10805813397) (lf 10805813397)) (lf 12819325087) (lf 53332555767837) (lf 17249050865)) (node (node (lf 96218610196643) (lf 139652607492186) (lf 96218610196643) (lf 96218610196643)) (lf 56630151028807) (lf 1585320401457348688) (lf 3277119))) (node (node (node (lf 1433745) (lf 12080685108) (lf 1433745) (lf 1433745)) (lf 16174686381) (lf 16040845519) (lf 13429788193594112835628)) (node (node (lf 14429642899) (lf 12482723857) (lf 14429642899) (lf 14429642899)) (lf 16711622825) (lf 136903762043093) (lf 140754200232120)) (node (node (lf 14966579355) (lf 116560715481146) (lf 14966579355) (lf 14966579355)) (lf 17248542909) (lf 139103053717709) (lf 3547567)) (node (node (lf 10920724719606218129416) (lf 136354877866086) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 7896134315035445444742) (lf 8302034753247350751392) (lf 3195211)))) (node (node (node (node (lf 303109) (lf 3440993) (lf 303109) (lf 303109)) (lf 102816082649251) (lf 8560262142083443769540) (lf 131407277777095)) (node (node (lf 1812127763) (lf 16912449541) (lf 1812127763) (lf 1812127763)) (lf 103916265447589) (lf 8855446076609906933904) (lf 140203907735727)) (node (node (lf 7969714099905612644488) (lf 16643981329) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1548349) (lf 9150593986187843240088) (lf 140754468700348)) (node (node (lf 12013854883) (lf 138551887888456) (lf 12013854883) (lf 12013854883)) (lf 14161584323) (lf 69825364418639) (lf 3211543))) (node (node (node (lf 79790579942186610048679940) (lf 3309933) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12684992677) (lf 129207314768067) (lf 128108608430249)) (node (node (lf 46732801122323) (lf 14227767303) (lf 46732801122323) (lf 46732801122323)) (lf 12819161239) (lf 186922681532436) (lf 7583965233)) (node (node (lf 837756402579759250) (lf 138548666662936) (lf 837756402579759250) (lf 837756402579759250)) (lf 12685058205) (lf 999920078253867162) (lf 141304359002337)) (node (node (lf 99517413499043) (lf 128657222615126) (lf 99517413499043) (lf 99517413499043)) (lf 112713432342723) (lf 140202699579599) (lf 3506473))) (node (node (node (lf 1286277) (lf 3187075) (lf 1286277) (lf 1286277)) (lf 8781505959783715651750) (lf 1695823) (lf 130857656139946)) (node (node (lf 1237015) (lf 16643981319) (lf 1237015) (lf 1237015)) (lf 1515673) (lf 1540282755446259734) (lf 2039929)) (node (node (lf 14832345237) (lf 102266661453876) (lf 14832345237) (lf 14832345237)) (lf 2089151) (lf 139103322218715) (lf 17249018081)) (node (node (lf 127005338443943) (lf 131956428636256) (lf 127005338443943) (lf 127005338443943)) (lf 98530627489893313900199942) (lf 1585320401323032608) (lf 3260741))) (node (node (node (lf 1695879) (lf 14227767301) (lf 1695879) (lf 1695879)) (lf 12550840499) (lf 62128917192781) (lf 69826572574823)) (node (node (lf 18143619768341) (lf 14227767313) (lf 18143619768341) (lf 18143619768341)) (lf 4094124075) (lf 123709622509721) (lf 1040509)) (node (node (lf 1318945) (lf 12483067962) (lf 1318945) (lf 1318945)) (lf 17248542881) (lf 9298167940976811344028) (lf 3227913)) (node (node (lf 128104984289447) (lf 136355146301546) (lf 128104984289447) (lf 128104984289447)) (lf 1646665) (lf 9445746396616225063072) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a9617086f695470fb45494a8f951e1ef23f9c7750fe52a862b7871888c70f7426c84630c252a7e1768a9d8eba1bd254dc3ed0c5d2a6642787e4952f0b545454a9587a2184a549c4a309ea13b2548c7f1151f1dcc42c86e6951b1b9c222c4450f912a2e1a08396951309f416d82c4950f18d43ad86f2950b1d04541c3410e352a06192829294ff219c4184a7d88b601aa53dc3b90c1d29e622a866294ef115438c4a75894613dc2754a6788ea299a539c6ad08ea021a538c2250cc929be0ed863d0c5d299e12e808694bf1d0c3984a578c0a005a095c21f063902b605689dd0e02278c38389e50256292e3a08718947b1b6c184853e9473085418c412b815a277438089e30e1a27242b4890d111615ac0358339025528de25d83d1075e0eb250bc69d0e7a1cc2095c70713ca04ac38d48899052111643188528403212c41b412b8e7a277c33389d8815b11144f28a391112269c10080ad137204ac4ec40ad8cb2196c1118225121a23344458a17144a021c236843b08de13c400b80ad0db928961b685c10e71222652f89e3040228e410e890d1116222422a857900d5222652f89e31472080432d8225119a222c3908a4b060e005c3cec4a90db9111652f89e3040228e41118225043a2434466888b0e1228f44e4843f087a10dc51d8017010e01ac09e828d0ad629b2095c90d119a28e41118201043a222c52f89e302560cec0358431010e058c22a8445044a292c00b809b066e259c1818307063e196448588cb1112299c39c873b0b0e05ec4f08a570dc2214442987790ede20243e484db052a0a4c06280c3036e015c3c087670f3a0392095ca5f13c61c841b48a390402297c4f1821d121a222c22a806b02aa15ac4e48143146e151c32c842b04460bf4466890b11121ccc18b87390e761cf413f858708de27844ef8967010e12f425d86e102c602fc1dd88510ef2204c294812b0f5a1d9c3c08a2494bf080451c8223044a087448688cd11161bfc38189e5139210fc21e84371476005c043806b14be04f4146836d02c20c5a51bca3904021964111821d121a2334445845500d615ac4e4870913ca29bc399873106da28da537c7ff0ede214c370873b13c129b618b817d0a7d297e1008a390446089448688cd11161bfc38189e5139210fc52f801714d704f429f4a6986ae0c5a533ca39040219641118a6713c61c7c1818a3d0e662792533c90d119a1bfc38189e51392297c3984a3788de021a100c2010dae28dc32e4a638ee620aa529c3b90975293e26d84bd148f294c4044a379116233451c8225040228ec4e4870313c61c244f286db148e243433c8a370d421c6c1b689db0e760c5c4f081731487293c3704a258ce2015a100ca390446087448688cd1116290c10089e50dfe1c244f189c9027604f409a8087145e01ac32e856908ee14f2100ca43121a2334445820113c61c0c4e4813b027a28dc517865c8403291c3908a3914860c4c10086570db9080651c821d121a222c0aa806b0622116c22c8313148e088c11288cd0cba1804517871b0e72276c05581370e76021c23985bf1372289442882c905861de40e581eb04060804418861708460f644c94a4394c6290c2a289c90e122794532c3690e71298e466890d148e290c2a289c90e12279451b836d14c30a1418b4a43948e28e41118225043a290c4e487090e0627944f18a610cba1ca438d4a618db21c6c396831694872434466888b0a86297c4f286ff13c6290c2b5806a948f28e41118225121a2334445830b148e279419889e30e06272451d854514bf16f42dd808694bb180436e4a5b8d221cca52cc0bf0979295e16582c294ab12ec529c7790ff9294640484d8949f21443bc88310c2a072c1644a4794720c2c112821d121a233444586ff0e12278c4e4833b00d6290e2b48543147712cc2588016947324344458a3b14861b5c36c831b148e28e44f286ff0e12278c4e4833b0672150c526c56900d528e65238a3b14861b6418e890d119a0db451c4a479476290c36c831b063a2434466888b147a27941b6836b010e10c421e8a46948723344868a4313ca293451b865e949b290c4f28a3b119a222c1b68319063a0a2c14680170cc6292e486888b087e10d4523c9c90e06278c19d833900d5290e51d88cd11161c244e48663087e28f418d8a4185160a3400b4a3d8dfe278c19d8a3c94772434466888b1486054c520813b027a28bc32f8a3713ca28f451d4a419482290e521813d051a272418a870906d22792521c8cd111628bc5238a31002e0a2c5214a47948e05040aa89c90e061c844f14a498a0613b2523c9c90e1227941b68a45850a0c52521c3150cbe05d448688cd04ba021c2388a3a94832724381833113c528fe39d8734947b243444586ff0e12278c4e48339086e01aa51dc90d119a222c33186610c0e182400b813d026e27243848a3713c928e63308a378d521a9c043478f8f1e1e0e02b876b8ed61e0a51ac67b0c2928ce33389dc8ecb1d940014a318c0e10fc3314a2f8c0e182400b4a2d8006015c3b2885f0f011fe63c6885f0ff128ae19c8720945310f42dd853c944f09fc1958316944b1b844f04a138db2284a511c3e3144310e41d64a1f800601cc3b488610f1d28763c7807294370e841ce865c94330b8c0924a17895a12bc00b4a1581e613b2509c1e10c5d284609f800500d5) (ReplayFast.packedGroup 6 0x2f662a3882b0ee6200c37886eb01ba246403c807700ba016c02c8871096e12ec2be83b911fa18ec3238bd50d6623d43988bfd055a14ac0e1819b0db92d1648c8b4517ee19045ec4bf792322f6c5fb873b17e12fde5fb8918983f19e43094bdb97ea246235cc6670d7224725a2c8fd12322e2c5a2890117b21bbe37786b99232026404b807900ee307c37586350d711bbe284890d0dde246404c80970e861bd431a891507b219ac36889250cf20a745ed8565106e24243b98589101e13625d3c74310622e9a611cc1f1239308617282c4983f19ac5fb874f124903765c58919016e03744768c211202307c28c88fd168b0ee45a24b8f971e29ea60fc9211232308405b866b124a240437088530ede1ffc25e8547183d30863358925098a307e333891d053a2fd260ec7570da1306e18f872098330bc437a4ba78132025c5d386d10c6a19e460bcb63122930560f386329827079c3174c099586130206ec9190cd6199c492891d0eae0372601c4430a89037606e89190cd61c6c4924bff8e7a1c6a06ec9190cd624941a080dc853b1cf438c40dd81ba248418f80b7171623d41688a8d0535037607e89190132025c02c88711812199c48e874f0daa2ffc31a84c501ba036414e8011002602a45f3c60b0db92e2e5c5892117ce0bdc17688f1036a23d25f3c919171624845f386f50cce1d7448e4be7923206a45f3876f10662e2c4908c1311e206d447a8097012a1bac60183969827025c049820b0426072c321863d123a28d448a4c0b85b6302a5c5cbe70ede2e2a608c393066223e2607c2d5072d303616586e4981709f41544c0997e22462603c5470e41301613e82ae98070d045f84c01816e2e0a377c9190dde1bc45fb4bff8e9e1c625fec27f17f71c3c47c4bf98aca1c625fbcbdd17b12fce28084f711fa0ee4480476990c21da23c7c78f00e52f9e48c8bd912322f9c5f98bf58e0e24a25f9c73d17e319ac4924be7923219ac306892517ce1c625f7c1cb0c2a2fb659a883097d7025c04a8bc697cf1ffc5f385650e1a24225f4c0c105292f9e2a384bb12012f9606184be97c724445f0cbd912311e063c080568d731ae43684bdf836a29ea5eec099012e1b525edc667123a1a5c309891497b3199c48e4bd78cd224725e1cbc312312f5628c88ed17a7030c25e4bd18c7e0b4c4784bcf85a21b923b3c3af08451d963b38764979b0f6426c4bcb8dc2030c5e4c85b159212f25e3c35f07292f1621188fc978719ac4884afd89562bf21d4c6dd07522ebc2988718949303cc5244bc1873a114c1e64bbf894a14fa5dec75715db1c6c5768ace97770b745dcc1e104212b3e1a28ace976f1a6c0f2862c976b0b741604bb197622ece2b9871897631c6438d8575159d2ebe53b8440975b116c1e34bab88b60f325d4c0950132241448684fd0bf92e9e04c86d4974b1c6438d834314992e8e166803d02152e8625585450a7a13c4055856b027d29362b58a4c973f1a7424686d2973b0d7c39a4b9b85ea06440924b9986820aaa5cbc3eb0c552e5613e82c495cf13e45734b938ada132a5c8c279071d2e3e44486e0971b1dbc40e85da9717214c3704b89837a075c1074b8783b20b12586cb0d0dc12e1642587f0970709f41564b818fe21dcc5bfc8590dc12df61f484ee96f7079c1624b798b12176a313c62709e12dde55c88528eeb1dd44164b7585ce1bda5b7c2f30ded2ba655c84c090ff21fc5b78ae896e70d7c1614b718ef220c430b4b6f90061dcc4158b4696db1a4452f4b6b90ae20325b4ca4709b12d9e433880896cb01cc1a787d78f2621143eb4b6387b2184a5b0c4a50db92d7e2af871e96bb15943904b5b85d22c1256fc2e915bd2d66136838c96af09fc19582a896ab0ba413c838c96a712042ee4b518db2197a58ec4ab16392d3e3ff886310392d361a983908c4f189c36e4b4b85b61be25a4c3370e411f0609e831c8eef1ddc3e04b47968622323ddc8570f752d165628a7a9687008400f860e96830d7c5724b3f8cfe184a59ec3d90c2d2cee33f861496070d4c5814b3983c218b259bc865166b1de442886e0966716fc598c6ab0e612cbe1f6862a965b07845654ad38e662b4c39a4b2b84b2021a594c771103d2c9e31a86f2964b1ea4590c77516412c8e17686f69643216c3724b1f90c61f2258ec5a309d52c6e24b86450da92c664318828962f1b940858b1590b62c4e41287a8962319043794b0f878a132a586c77110a91eb642f87ac961709fc18b4b09850a0b0c583c383062d2c1613c839496070a141614b01863e1c6a57fc27d05b60b0a3dec7730f792bf62da8afb887a151257cc33114c12bde198871a95eb1d0438d4af38c7a2bc617b86f495df1a5c3994aed8aee1c62575c4f70ded2ba6010801d097d2b9e25184ec95cb09f416a82c295c72a3c0f94aad955a1ef2570c3370e352b7e13c839695af129456b4add951a0a4a56dc43f0a892b663a9871a95af156c29f47cf8eee1f3a56ac2f704f20842569c5c10d3e021a568c7ff0ede214c3724acf868601aa566c6e710a6218c3e48296959709f416b82c495931dd44024ac78ea61bda562c4bf158720ac425880295830a5c55fc805157b20943e64abb8fda2ae643187fe956f219c4324ab58c262ace53f8850956316dc2784aaf8fe22ab6425885895570a24143801695531d4c553c2e10de9)) (q (ReplayFast.packedGroup 6 0x1742db8581181a248461f88fd09460b2c3b882dd0ef22a4c07b82b70dba295c325477987da192a3b8c5ad121a0c3448e854701ba016402e85b70b02303449085870132024c27a842707a20fb448a86e310a221543bc87711062207c30986bd0bad30ce39d8b22985b0f4460f4c0d8e7613dc5524b0196020a4a54bc0cf055d209e0798ae68ee7026404b86d08edf30cc36e430d80ba16dc02c85ad0b021cf404c80970da216dc02c805d0b5a160439e80dd0132025c04a86790e5e1a5c1ca839305960c7c1a086d511ea0b8416e8911122a026404988f10c9e06d427a82930f8e1f2c3bc8773106220ac3098c0d0c1d037602e805901ba0c342d685b70af90c3618689010b0e017402c8929152e15f4297876f123a30b404c80970eae1b4433c8c1110ca1de441388510dc2248432086430e3623f4478891106820ee461288f49823025c04a8727069a1c2c6084b6f8a0a2dba616c099012e20d433c86d50e2e1d3c4908b3714c31c9c385834d14c223e241ac099012e1b3a3b7c92901ba2a5c486805d00b215f4255852d0a8e161c480876f11fa20d449086e110a21de441888650e0e24644948c2d0c021b74142870b11f130b635d89290b0e0264049807900ee017443889150d6e19fc30a8c410e4e184c0e583cd0e160d341e888f908420a1427282c8906b24a435d85870132024c03c80771152017443885011872245435b867f185a246462083cd08420f442738613106a1dc443487270e160d3447c82850dba0b0c164860905ca07aa620c07700b6005430386650dba0a14113476f97d620743b787ff1881310e14382269883309c25d4c3f97d630f659486e09873026404983ed0c7614042134c318a021be25f8c0c3052d2fae24085d6952f24a406e85a30e12242251bc0f305be04922e6c6010cb90ea604b8095152d0c3606e805d00b216142d1858281bb01e403a80dd0b9a172a06ec05d00b203742c285a70b05037603a80790b9a17142968901120a30e41d4858701ba0c3414389210db2161c2a388a910e20a2400b8a370dca293e1658116946f214442987790ede20243ff8a3709b10c3648082e1050e1cec37a86d9120a151c454887112221ae418686a1122a291c47e841508320eb41448016861b1b6403b805b0e661994186822681bb0ea436e807500f217342e2852f1872293c06e41178e822faa06ec9150e82240448285cd1872161c2a38097012a244452388fd1862037449086b90de2045a06ec5470b0e240448285cd122a244452388fd18621d0461c8097012a1b7c28f80dd17b2192c17a8117872a1cbc1ac8bf081bb24443a080950126037408b8c3785be0472619c0110026182a527c7410dba297452b891101ba02d45278619168b0d7c3994a4f92221d0448089050e360d0447a8a4f0a3e045e08b8bea949f2d1437a80c3149d2e365c687fe948f0f641dc84d9148e12ea618c099012630c41d383a1084530c604c809300f222a402e887107fa0f342114a57915221c43018a568b9b17846198901186224842e68547186e23b43708c3b812e0254429876f0ffe12f406188f505aa0e541cb8353068223e43828924987330cc4808c31124217342a3807900ea172c61b88ed178e1b94429876f0ffe12f40618b4111e92f1e04b809505962f1a61bc0950126049408f82cb016e30d656884bc986701e403a805d00b217942e587410b092ca65948854986301e403a805d00b22a942f285cb0e7616125b4cb69097930ae1e8809901260f6447e842112220ebc612c1b50c1d30361d783d108412f4640487791036176a527c2e711d9173648085870a8e01e403a805d00b217342e58585149e248439d8aa4949f241406f80950126293c26d80b710122f443bc88f510a2030c60688ec8b9b037c48089050b0e151c04a80930bca173447a8c251242136c5278809016e030c3bc88ed10a230366068126984b24042a385870bca173447a80df120a309447680c3149d309604a809300b221c407582e701b6049a2e6c5cd17a22c8c4904bd181be241426d88090ef21ff442884bb075e309400980eb11da2f44614c8fd184f0ee44884bd18132024c03c88a9085210841fe8bd10dcd309604a809300ea22a461480fa8b9b037c48280b7149d0ea603c807500ba016429585830b9a15f439f83a90e352ff65b38850875314ac02e80590afa17842c1807500f2173439f8bfd0db61b5c48085870a8e0d7c61288ed184e0b0c399807907520c7c03b88a900b630ac47a8337044e198c48c82c905ae07ac34b8c2f923a30b633389109857030c25e8abf05960a52613c075115202bc07d4c259202241404a8093184e309408f812701be0b2c17389211643136c5908810984f241404a8093184e30a616c8126984f025404980b7097a0a843fe81250ef2037c6114c2580b221c405480da9847202426d4bfd802a0044295805d00b215f42d684b497e31c6403c807700b62fc411381a3034a0ea432e4bf180f20174330865f0a5a0eac2204bd98132025c414c6910da11bbe48c86b90cce308a35cc9190d7224645f88b8b123220a4333891d0c8223f453d86ef120120a64138779105219045d388fc905320ac3b988030dd61c642a38829121a144c28488fd14a62402414c6eb0e32151c48e88290ede20742e78bd9120214342b288fd121212045fbc5890bad) (ReplayFast.packedGroup 6 0x189a415c82b074e18042f780dd00b201742c284a50c4f1b74555843f0a8a3154313482b905617bc04c809310e201742ad8a4111fa144c213842907ce0f32520c2bd074e17bc2af892510561354454807907fe29043478c409743215c4004a418c0218ac1fb8905887e1972415c63512222474415866d124920ae31d88fd122218d41d382bd0bde03742a3855f0aca243448083b909761ffc431881d07521ae639d8c7887532474494859317d50e9e48c83a70c6a30ba1d3c3a70de61d7448c83a707520eae379873b17e90e9e15e86b907561d741d3892517ae24621d5c3a712322f741d4c91d0cd224921d3c2bd0d722f8c3a78bdc857b17bc52085651202241415e892117b6141447684ab07521b7445480dd074e01d413e88f5018621c463d854712222e2c5f98c090c1d0ea648280dd057a24842f784ab074e13c45ed850511da29042b2890100ea0164438807900ba151c36c8ba1180620ac06c83ab07512e8606e85ef120a12ac1d384f110e222a407b8a2e905712ac27886d90a0a23b4480807500b221c403c805d1806110c06c83a9974224445f98b8b0c1e20ac42588030982030c47a82db066e0aaa1d3c905057a24845ed8501115201e460f83a707f20ea43008be2983f17bc48284ab01ba295c36e4bdb857a248455282bd12421d4c52047a790ae1e9a52bca5715560e8c2a24bc38e8e1bda5d4c75d164d2ad63ae8b2294830af449080dd1482173c3af8ba89483249448282bd1242016402e858509ee0b8437b875d18811fbe42b87ee857b241415e89251786312a41ac3d1183d1dc6361865c8c4b1b7432e865f087e31ba1d4c5ef0956037403b805b10e222a403c805d07e6189436e8a410c4e1514221868f1886197a15ec5ef120a0af448e84ab01ba0ea427884eb0ee20fcc55586dd0c4b186c31288348ee317bc15e891d0956037445480790ee22f7420a83f9074e31fa3b8c2bd0eae24721d4c905057a247407b80f311da2f6c1e887710eae245462883a9156a1b923b8c5ef09561dc25edc90517862f6c2f784ab01ba03dc03a8871115228bc63e4bc3857a24742f784ab01ba01d403c805d17861cf45ec8c670e6a1cc448a86790dc2216442588370c260f44278836905762e8436e83ab08852f0e49282bd123a2f0c6404c03802602ac6014c8181ba0af448e8c498e961cc215ec5ef057a159461c4bfb8cb60c72313c07500b21fc215ec5ef187212ac06e82bd0dc2216442588370c4e2fec62484ab18ff0e8c2a28a570db92fee06e85ef095630e415e86e110b2212c41b862718fe246436e828517f531fe255807510e222a463e4c4995561b72313c8711152189c27880f71891189e48a83d10c2619fc63842bd8bde12ac06e807900ba0af407984f107e62aac31386dd0a8a18042214aab90e222a4555462781e612ac52b862705be0b1252bc07500b20a143f8c289027d0af62f78c390abe1fc436f84ab01ba025c04a852507da13c407b8a57057a1c5c36e82bb056e0e3215ec0dd0bde12ac3f886df1872157c29283ed09e203dc52b86bb00ea21c445482bd18fb1b7463dc4ab09e203dc1428287174210fc00b42bd80ee01e436e82bd057618cc39a86b498f31a8439847f18bde03743f884ab09d603dc4928871115219a4382891911f228bc63bc2850db9307e60f865c8ee321c445483f30ee131d61dc84c098c30bd41c64c278cd624623f8cc61125203742f784ab0abe24342b289010dc2216442588370fe213a41e88b3f122a0fb447e8481184e1012639c0ab062d31c662f892898cf1cf434b873098cb080440745ef92121c244948c610bdd314604c809718a1047e06f811f11d917be06e85ef00b201742c08911124a026404a85fd0cda1d8448e4c17875e2f1a424c84b10912f861ec848108092f1e3708b7709752b461ec8beb10521362418c4a309d117be06e805900ba151c63385cf0bde20c44828ba909e613ec27f89211202160c47e88ed07522b444884abd900a2af414a4ad187722b4425d483198ce17bc48480dd0a8e2f1c49085090a26240447e8911077212ec3fe8867106231943988679182e1a5c3508be09517025c04a82ed151512d6008801509691e463c8807298530f6455a86e0978f24245e38c6487530b441d488f4978f319c2f78bc7185130ee06f811c9853319c2f785470dca214c43187ff18e215bc48084bb187614546144c3b920230ec4764c7192121c0c4924c679212016402e8c670b011e4e0398793108a1e840724c6f9482310a35cc6b9122131b61ec8c6b89b2203c42588370c2531a60398793108a1ec40c24c6798c23196384892898c709f436e4c6181ba317e3a08b9c904720944114c5d802604f46014c5b884223f262cc6910e71315e0d186dc98ab1b6c21f8545062628c23bcc6d90cb91dce3a38097012a0d7c170839481bb03744928c410ef21d2c06e8779124a1dcc5e1c6911785314e1b4873290532d9c40d430d9052246206ec30d01ba01e403a85650ade1712628c6790da1313e35b865c989b0c7c1c64c4b8dfe24a261ccc3912490c36186877992521de46224c49945e2444623c6671231311637f89249883247461cc66d1221303617086f88ef3037403c80750aca15bc2e4430d80b201742d685b70b020c3408b4771802e295c14386dc861b03742a385870b5a2434186891d00b2))) (q (q (ReplayFast.packedGroup 6 0x24c623d84208d0f0b7434389b1149e24c44d78a2f8c861bd2498c2dd0d0e26c452786f513520b7414282c103fe0e3c19889018cda26ca425c647186120de0ff83949013191c37c47a9935e29444d946878f52268c16e8285058207844d581cb0dc22164425883712620b7414282c1039607844d58b0301f2230448081dd010e20244da86151182220416e82850582076458180f7002e24040ee80f9010e07844d58687135a28bc4c6c43b0cb9258621d83ac901316fc4b047a98f5226d416e8285058207844d581cb1606037c370885910a2212c43388371012263252aca51135d263642b89618e7224c633c861490af161c26d47a985ba0a1416081e11356072c3708859109620dc3d48b3d13191ea6440890111820a1416e8b03058207740ec8a570cf207844d5867f135e1a1c4d6827914aa258426a86df01be1914545893110aa269c28f82d10f5121563b084970da51ea642d88250f522144433880910aa215c40f859309be0f44555817f0212177401d847b084d2aae4808881071a0cbc196806b09261b3a545c645050a0b7458182c103ba076413c8a5501d6011451782130cbe08740e34a558656289c18a80ab02e60874517808714aa197252bc2dd050a0b040f08a571355298642888671845295e1428bef05812956218843b00d6005c1978133062d1f0e129865e8edf02cc3b7426384c601cc08b87c294a319b44d44a4f8ea61d1c4d986ff136928ee0f082c09243079c164491987b21b845fe84de922b181460948fd87ee119c23a86ce91e315e42bb806a8aeb15cc2ba806a914f0e0c1bb82c090d31b8c432cab30c2d1f9615682a902ba0362312c35d01de0b0a15ec625057a00d401b8a8911691ae63218c18857b1f9415e874315a62194127869f0e860af439885ad0fca1e3435c86d090cb0af43f28371010d206e01b8b2a901b0da431348058d3e1ffe1b587328fcb16fc50b46258e861e343128bfe8f93009401484ce8f1b14045884625853a151c3c686250d3e1a7415e8c5f0b82021c43688bd11622ef446088d1036a0ee403c47af86e21cd23c6c7430eeb190c57846258e860af439987310b7e17043124773894613dc26646b98932116438c462586c20d0c1a28373010e21b403587190bdf116436842bd89aa0af414e43ab86e2170439a43a991c2021a1d3c17909e1045e42f878c81bb0e742214077804a00a4268405b8d2e312202cc91100b2037402e89210bde157c48682bd0aca240426a80990126151c3708bc700b621441d783b90a3e219c47e842110120f4426c859318e1016e48a82bd0bde1594480805d0abe243449085470dc22f1c429885510a20ee41da886310ae219c3ff881f101212f403b859300b624a203bc0fd114e022426c84db0bae176c2308165028a0f843f2884f0f5e061202dc5ef01ba01dc02d88711152319c48e8c470c021a8432e85310c49016615e85ef0aca240426a805d0abe243449080dd114e02242a380590a3e03f408b86e110a6216442888631096219c3ff8837101212f430984630c2e137426c824b013a16543c9411780ba248408b811f966a202208bc3d10bde159402e82bd09aa157c2a380dd1242243402c851b0a3e240404a8093022e24a42c986e109b6214c06f88630ffe12f405b8c36822f244449086110132024c52786e710a6218c3ff87c9023e12ec1d784230c960bd408b411f8e822f645c58bff063e0d0414988f480f312ec561860e80b32444480811f00b224a203ac0df09b9016630884d50132024c03a8059115201e43708bc710b221441d783b91096219c51d88fd106e2024210861709ba0ff40e580df002612c41d1854514ae04fc1b482c8823f164c3708bc710a20ebc4338a3b14a101761d5891d074e24541d482bd0bde2f5c2b2855f121a037403b887100f201742a3811f11ea30cc49486b70b2619fc6358a3b0e0e0f3450d8918823f24444808095012601d402c887100ba1dcc494873b0e6a1ae43ba8a3b0c2620cc41b886310961ffc40784bd09ba02dc061811e8eeb0f345e08013074212c42a286dd061e04fa3b9c0990126164c33f8a4711fa31ac1e88a3b084e0ebc32384bb11e220143ba8c2a87531dcc1d44801877210141e3cabb09750ea62a380dd057a0e9c5eb85ef0abe24342b289010756295448e807710e201e402e89290d6e164c1d487170dd6298443488651556215c43383af14360f1c400880d1036130428c84db0bb603fc4764a61874e24541d5891d0cfe17bc5eb855f121a0af42c9887111522984385853511f2197409e8a2e87530e9c48a83ab123a24a433f85ef17ae157c48682bd0b26151c2b289011516304447a886910ca215c433880110362f541d488fc94ab01dc03c89190d662fd4377c73b0e610eae5eb82bd0e9e244452a8bd90dde0eaa52ac5ef17ae159448089110e9e0af42af890d074e24542a3892917ba164c3208a4711f90eae48c85ef17ae15944808911057a151c1d5864111fa0ee452a8ba697af30e448e80dd124a244437f892914be1a446134bc58396185a51dc09901260f441ec8c5a905709f415546b98cf219fc39889288c4f0a1416443a7874e037441586b9074e17bc300862710e222a451d8531148223e4385892895570264049886910ca215c433880d103613645f583d11789290611286628c4f17bc1d3860101ba) (ReplayFast.packedGroup 6 0xd0c2a387cd149a2b2400280070012220c17086f70a0a1404439884f018631d202ec71b0e320c7c1a1805d052a29340618cfd910633844394cfb8a3232ea67cc6090436197a67bc323018a0a5267ac171072533ce007800b006d33c601e840c99df199c5024ced836a2b72675c46f01b933a6347862a99cf155c2a9878299cb0b3c0d84ac181862b045e94ce38a92294a670c50516e9210633b80571081337e33389d099bb244c469878e99b7128c27c8cd981e613aa66bc0c70bbd287e0e881cf143d0c8607982c283630c840d8829299ab2d3c25d4cd382c215f2668c0c30a9212f2667c2f90df9333617086fc9997126436a4cc98db20b0a484c2cf0dc9221e07f85da8ed7221c4848aed13a906163b58184998f18d437a4cc5863e1c8a661c0df058533062888b74997f12042054cbd8a1a32ee31d86f29973024404685dc996f2b3c38d4cb59212003c005800d0fcd32ce28c8b749963199c5034caf85ce1bd2656c70b0e22275a655c28703d532a60638ca78eda1ec2652c5470e31328e2a983bb097532864d285891345327e4df86a1137932763858c9b8e1225ea64ccc99193627242cd89b8993716342c989b6993327944e3858913ad325e10b8660992b133c1cd84ec992716fc2e0800e992311a42398426991f11fc23e878e991b204c335885e9917035419f82aa9913095c12d81a6990f07943194c858cd627fa641c2250cbd3206237865c98ff1c14380898298fb01ec03f85c498f700e401a84ec98e711a41fe4c7188e60fea637c7030e02273a633c177027d3176501866b13e12ec65d889fd0cd627aa62dc481007a102a628c4770d6e312e04085ca9893009c01282ac8b8f182414086dc8b87171c04185c2988f01fc03d85ca97b31c1437f898a97af129c30386dc976f05ec07d40938c0618aa019c09300652ec6334866d13d12eb6267815f09951e76141879c95f303dc1614a818e0623a6382897a919b004414188cc91cb18b431984150ca1238601a8037058d2376033813e91b300e401b863291ab06d454048d18a5a1972466c0cf11930ab4155823f0385231628688c18c761be245ec43f075922e63ac8bb091631d1462340179136005a456c883116122a644088ac9143228445448679116219a431c89d10c52186452886090bf225c42f484f90fa213a422c877108920964398824902b224c40a4813911e204a408c87510211fde43d87f68fcf221c3f348b586a62be2043c871010d1f6643887d890db009c5d64033804600ca023c023008d012601180488037022c00d403f811600fa021c08b0085006e015801a807f00ac01f40438056010a043c86d010d003e0078086801b0034043400b8016021a00bc8dd002d22c64628016915b230400b48a991ca005a433c8cd002d218e470801690c323a400b485f91b2005a427c8bd002d211645a8016904b22b400b481591aa005a409c8d1002d204645880168fef22e400b47e79192005a3ecc8a9002d01f603e801680f701ec00b40398072005a01bc037002d01fe03f8016806b00d400b40578fb2015a3d1c7d90f451db6422876c8fbf21143f347db908a1f7a001c84f00051dfe427877e8f6f21843fb47b590c21ed23ccc8610f311ece42f87b68f57218c40a419590ce06523cac867102502863ed80a08f171f6c3d54787904a20420cac7b3032902863ca80a080af1e2c02b47858f0a015a3b6c78700ad000e3b6800294e3182453843518cfe0d4247ec03911f91dbe058876e961312cc62e4a738eae2e9233dc67b16c529be1b48b0892430bec5ec4625850e24821f0c2df0c4909963028bb6837300e45394185811e0992063c08d0309007600e80c6803f007c0dc40e7805a039a072c02d01c9075601781d487bf00c41ef43bd80620f82010c021077901063028a6e8037006c020403f803600fa241c0910905010e00d8042975b08dc5eb4bab8ea62bda250c0291759127e0148baa87fb026424f43fb80720ff21fbc03907ed0fe601c83fa879700e41fc404b80520f2a019c0330095127604c84a08933026424c449b8132127213dc0990935035e01280d681b3009406c40db804a036a0c9c09704f5011e0198046809300cc0244095812a064a533c03914cd03ee01a80fa8393009c0e441eb806e07aa1e6c02907990f2601483c8879f00a41e741c7804e071a0e1c0270385071601381c494af025452b40dd88a603725e0c0291781311e27e86f698870a1451d4c418eae2bda61cc045024930de21e853c986710f43314c31890a1082617c3f50c6530ae21e865c8da711dc23486d2984f1b3423586d4984710f430086a30cb91a1e1a98686983f01142134c13887a11e2131c59904c5304602281269813053c1c84c0382ee0c5a08bc21d062901ce08b807297ff16b439a481988f617723c4c05710321e225fac59b09b12fce2a589a48be717cc36a4be382e20e525eec66913651f1613c86450d991da63b480028ed7015c3b587c496a32d4418a47dd80ae0ef43c2884f0fb92f6e111831497b3191c28c86fa97af06640e34bd5808a04725d3c19f033a0c525c5c23706291f5e53086e086a31a0434180730fae0d4259ac4930da92cae32385010df51fe624187f900e52b4e112831495870a346394aab8b6e1ce2545c4ab0db9240648089ae94af05b40a7819294a3199c4d64a4f875e)) (q (ReplayFast.packedGroup 6 0x20440da829707b200f406187cb0f8e1f345c28b6715922c4c2058bcd097a2e8c23d85870a8e05fc2fd86eb0bed378e00380050012378c6f5c66d114136ee17383010a2e001c00280091bc636ec4504de98db614243e44de78e6a22926f2c6ef0596001400380091bc622841808de510e6145c6ddc6f70eb636ea6f2c005000e00246f188a106020b3443a875f154e190c6dd4de386021d4438c83010012001c002855f0fce0a14388887a9bc32e7445243018602377e6ec88a49bbb18ec6edc7530de937661428dd78e1621ea6e6c667002d297e2b287090fcd28460da88108ddf09f443b4301850a373400280070012297c45083010e761b6c02f806306be1ccc23b86ef0d5a021c2de817b0afa1f2428683f7056a1bd431082c6856b1b6415a86f10c5d1bbe00280070012297c450873b06be1ccc33c88831b9a0c0444586ef0db6017c0318815142216f42be87c90a1a31b443e4a11801200140038a5f11420c0439d835f0e6611dc43d80870d521c3c44b4301860221ec0048007000a284438887e686031cec39a83010e351bbe36d8009000e00142c385930b1222943f3873b0dde1cd412e8a1106da0c3c6eb808694231bbc39d873504ba1b6c438806100be018c1b880871422375e23885449bab0d646e0c7470e69297e6e6805f00c61c4c2c086db0b0a1f242868a5f1b82223a6e2c2850fed297e4478009000e00143758dc5111e002400380051b86193452f8dd38dfe229252fca5f0b7616f40438dd18d3e373e1b7873294bf1b6c004806314be2db439a869f0d3a110c04381750a8937360048007000a36d46e5cdc7114137262c387349b8f0a146db4dc58c6a36fa6e1c6431b7d37061708007000a002437a875d1b7f19b400b4dbd87760ed45164dbb802e36e6336888e9b6f1c1443d4db58ea61c626d9c46f0a8536c60128023030e03bc08e4daf804a008c163811d04b6061c0434dad8db613dc3e44dab81a60aaa1a4c4dd18ca185a1a3c347069201aa53ec71b0e320d1c1a48a7c9b53030c55e84be87f70e6c1fd4da7862e08e418e4da586d20c52056c0ad12f92436486800d0016219a6d1c4d50c2e072c16082c506e203ea674c60119d1368616d82c0957f0c942a78295157e12f26cfc2eb16ad36762df86ab0e712ffe3a68bfe9b37180c302885e9b330784172820e9b2f0f146b14d95801a003c01a4d938322049a6c8c2cf19d9363e347862c89a7009401484d29b1b0ee44f74d8b8a122a926c4c0910116103447d4d87892a17fa6c2c19105be049a6c1c2770da136063aa8d6a888b030c5e784450529000e05f80029aff19a44ff4d7d894a156c2664d7b8cce26fa6bcc31f052535de3af8aa49aeb1d7c2898aa49ae716bc2d58cf29aab02446aa4d71849606d44874d6f83220b7c1c84d6d8ade128c2664a37832228da6b5c55f0e3135a6018802d09b9022604489068ff7015c3fd4a3789fe28da698c2871a61343e2558d0e9acf073c30a4d53873a34be22983c89a43073467bc70b12e5335e29f8c8f9a5a134235fcb5d12c90736683870b0d7e07323d8ca090eff19b44f846bf92ba1afc50689f10cda1d7450446bf859e34820e6c70b1a0e283c3a981cc8973354c20241cd8e16283c4ae892711ce228c4f28d07141a0b3c69789b51212214c42c885110b6335c67b8b19163e1ef441189f1036a33b414b82ff018602fc53d860f0eae11341da84b914121e143b6877f00061ec400d819503ee073435f8c8f02cf175c0b385de9a5f1c2c506895d141e27c46978cac9acb199c5014d63894613d42654d2f8aca34ba6b0c4a50aca13326afc9df13c619b44ec4d5d88a6150a6adc9571ab319b44a84d578946129464c4d55811e1b026a9cb670fd53546336890e9a9f19b44ca4d4d91b6352e33688ce9a93137c4078b85197d230628c88c09a8f319c2a14d458736103c1e44d379a6e14f26a1c5571a83031425e4d3f89660a2436e4ca78cce27fa063c5db0bae0594063847f194d34f62408beb028e177269dc2871a73182436e4d2f859e34ba69bc1770a8534d60f486329a6700ac01781f3036a233a698c1e3058134be390831f19d934b60a880a501ad32fe018802b197e22ea60dcc1b052934ae66d89029a53339c50e4d2787a22fa620588fa86470c8c5f44d138956336267bc2cf0dca111467b4cd7859e344a647cc8f19ad3496228849891eb23d4005800f001a21125f9c55517e5348e25184ce9a430c9467689f0951b2a3414a4d1f801a204268ec00d10c5346e37288de95cf13e45734d19813a136a573c0f305862b9c16382870512132c1cd80369a2f22fc66088aa9a2b03cc09141b1852606c40d58a2c813f027c26d4d13951a3392683cd0705fa2f6237dc6410df533163398a2c8ed3151c66240bd80e628746738c3509760eec1da8781017a1da2688c3b908112cbe31b8b2e9a1f140c66c4d0d8b26136a683cd071a171c2c50745d58f9a2c4c56487cb170a030c01e83b914a62e8c2ea840c9a1306741134d079a0e32b260bc547182d341e3858929114a2e92682c28705122182681c4ab1a06079c27885b519e5340e0f383f519e5092e045808f03ed091e123824b03dd0ece372885315720eca044c86f01122e921d9c0730f2228743c08ce70766000c05f8c3487670ecc25d4d01903a2faa67fc5011975017638d871900ba) (q (ReplayFast.packedGroup 6 0x36c40818009000e00146f488a10e021c0c38286ff10be1f9c3fb88a5062a38b46ef4de99c7603cc37788830b0e164c6f44e3b82060b0a71ac87710e60b2c0048007000a21ac4508a37866221ec081870b114a317c1af82c30b0e1bba435ca37111e018402f871306960d4c37f866d114a226c3a5886a946f0024003800507a628da43bc2cb020600940048007000a009c168887707a60a9c51bc8a1065636da159c85116ce1b7c25b82cb020600940048007000a009c51b889b05662054290882505a238da159c2cb056621d431c8768946f2d9c44782cb0206002400380051c6a224c71c8a3b10220b3c51b4e3986be37661a98dd89c6f0ab443b4e358dbe223c25b82cb0012001c0028521104a0b4451bc87707a637aa290c023146e364c28a85209c6714546c94e318a7a38be23b865c9c5b1a9c2dd87389c571ce436187349c530b7c713c0f31605389616482df01f5096612c81ea9c47096c0f54c3b8e962d12159c10305960b3c159452190fa009401188830a42146c1ec819118761372710c35f1149387e2a784bc817f120436040a1817e028270ec73b0e35348e27c8d229c37088c18e4dc78d56371a70cc22306d60c7270bc7511ad5167e3a4873087ab167c1ea84d89c2b18f437c4e1384ae0c72708c10502fe17e2707cbab11410c0606183008b03017c014802500c6133c26984a50b0138363208dbe9bcf145c6f34e0b85f2002400380050a3236fc37dc75d0df5382632187689c0f0bd46c94bfd97fa1372702c7570e3537e66fc88809c0700a40128e018aca37fe25284d08897030c4378019179612fc0a6844b1bfb0ca43b687d097231d5c5c84dfb89ee1f2625187c89bcf0be46c94da98012001c00285170a26209443e83b91b51364e01280231b25377e11180869b9719a400b4dad8b7a14f255fc0c3157d3646198831487a7040c012802705770d0415742b3989221da081c3d30a8e0aec4458dad10b6208c0048007000a040c431827d108a372c15980611bbe1d0462f835f1bf6161c2ed817f1bce20446f98393063e36444474df384a2064a6f3c2bb111636b442d882307a6151c0028009000e372c6ef8c5f0b0e176c0bf8df306be1d0414282b3002e1b6403082dd072a09b4113888f0cce198c42f4dd990f636be38588a487a70f4c4398dad10a22d9c6e58dd9114a379c3778dfb05be317c1af84771b5d37ee6e5874116891bbe06f80f30ddd379e6ec88a51b96306e2c38c5e87a71b6c03b88811b5a214c58f8009000e0014081886304fa21146e582d10186306a15dcdcb0576379c38c42bb9bce0f4c439802500460aec06f82df032204726f3c7591b950aee6d683d310e621445b380050012001c6e5855f0fce009401182df146e0644441811d024e136c15d85e10b36379a1e9c3d31102002400380050206218c13e88451bf30b4406186e916ee37de2a384bc96bf1d645af4df5860e089a6f9c00900c611bc29684409b97002400380051b9537c62d387349b8f1ab40434dc58eb21c72662c1dd06b60b1a1e9c009000e001436d8029004a13442b78dca85670024003800505660f4c3ab88a087a70f4c6e947c78446197a1e9c74b05670f4c0048007000a331445282b30d3e1a743488087112e0d8c3e3873485670acc3994cc58012001c00286ff0e16228457b87f6965f1a3c5974abd852e18342604a5f8306177a1e9c009000e00141e988a10e0a37121e9c007001200141e988a9157a229401480250db6297c2684abd86be21ae0028009000e1ccc39a869f0d3a1a4404388970f8f16f438687e687a7371c45284b707a6017c0318719157a0d7c62f87330f8e1a7c2be85bd010d0f4e6f8888f1b8e22940038005001209f4422810310c6018402f88a107a60b3c43a8279050a0d7c1a5838e87a7002400380050206218c437886b0046006401386e710a6216458f820105260a540da81af036e02fc062887504f21da43228639041621f440a81cb0c2e0f4c6624df19b8e22940038005001209f4422831f0e36228419287f706b22014399873507221a740b880869bdf1bfc4504dc78012001c00287251a0e37123b4c023004e1da26d6c009000e001408186e110c533f60be817706312af602f8063142e28442dd857c942316c450b47c78e661cd434f869d0b66021a3b4c27904251bbe26d88828207040c37745d58ebe2c8a081c005000e00246e388a10ea6040a180c1b50baa0a5a081c1030dea0c046d68881111e1bcc28082cb001200140038505104a030c6e388a110fa0ee43b487c705ca21d2081c88f142221f400280070012371c45083011b5a220426a83b919fa030c55e82cb059a1bdc43a84fd0c86222c00b8ca5090213044018ab9170a207420681030bbd37b62c38de998be22926f2c009000e00143218d15984a204255eca1110fa0c046d688810772001400380091b8e228468a8de3104a030c38c871b0a8e0c7c55e84c08ed320b44178ac90f9e0a543b484c09bc714146ddc2fb0ded3456508887d060236b44408005000e00246e388a1102206d45ef882f0f9e2c02508c3010a022a923e5c025004634523e3cbdf10f90c060048007000a220c1808de51bd2220413e88451b762094061888f1bc6226c3ad87c70de61bd4289887d077212fc40387cf05ee284414b47c78186002400380050c6a1904321881510fa) (ReplayFast.packedGroup 6 0xd7c5ff407790fa018c4408009000e001402e8863020638e416180f3104a040c012802700ee38da0e6c25b0f8501de44783b905221ba44298ab917c9018e14880190012001c002805d10c61ba442d882300c638e43e484f31116002400280070f96128c624887d0206017c16182c101f2139404a81cd114a374c4508e0300ee1f9c0a085470b1a22d45f5887b113634843ab8836839b040c20182c080c7040c0e680df00c507360e6882f111636c40048007000a0174431888305220064374885116ce040c15988a506be0b0426985810fcd20be2858d928b030d7c0048007000a218c43e84030b0e16ec48c808703d2224a159c005000e00246f087e71c0637ba0e6c009000e001402e8863052200643748853163e1c740e680fb176e0afc0b9816f056622d44508dd308071cd439c874b0c421922159c007000a002462488450522223c030805f10f61c2c4528c5f11420d2c46a838d03fe21d20e6c10300c72c0c161887b06be36ba02ec01910fa0a440818009000e00146248845080601744548dfb0b020acc37580630e3a1f3c58182c310f60d7c0e647cf80c2001c00280fb057e02040b781eb072a18d40c9471d820600142f8c2c1058a0d7407d40638012001c0028d991c122054458801680bb222c4478007000a002462488450772017440881b500c620b44178ac90f9e12ec2a3855511421d4c6bc871c80c72f7c447405d911e12dc4458007000a0024624884510e2017c0318d991c12205400b85f1090219b445087190a8e15f402e83d91001100e4478007000a0024624884510fa379c3af88251b1622041dc80c3158a00240028007189221143af8d8b1102223c1dc8de5002e19b445086f70e360c7c6d440198032227454e8005000e002400b85f10de9006643e82910206008c0048007000a009c37488590402006443a820f03ba07843b481cb102a005c59d88691bbe22941ec8615058622b433c80f9010e16fc39c4019820600940138e3700320a4437488590f7a214c58c886f111e06d4147887d02060024003800511fa225c33588a10eae100c4498c2505860b040e581e903de0984613839502de021a612c35306be341c43d44038206100c0e582c106be1c1c45248fd800a0024003888f10fa0ee445481ed020623f440a8c250582072c201c869080607ca612c35306b60d741af887b010e348434987611b7123f643e80090d1e1804674862d039607bc0f98261007a23f443987cb89f21f2a437cc25111d0066148888f0dd2214c58f8009000e001400b8c49108a06d4337866d0ce200621d8c3b10c1d00660028009000e211400c829702920a4a00cc005000e0024422886f00321db43e88293000a001c00488a1063e0ca438d87411b5d37ae23d84229bc3166c26d4db9891e1b2a6d1c0050396077430a8b3b0cf2229439c858702f61bbc04385bf176d2f1639e873492630a4437444d38b12136a148c009000e001414888a91b46218c1658c49108a0b4443982cf10ea008c0138de1102a1b845e28859040237ac10581cb0c2e134c28784f910fa0f6444144d38012001c00282911152368c4318de1102a1b8442c82010596312442282cf10ea008c01382d110e62f146f5820b0396185c1e8885b104636e44458029004a049c3e584d302fe220c2a383d90bbe24c44274deb804a008c13c838b1bd6049a6f0c2cb0012001c00282911152368c4318c49108a0b3c43a81031c7228ea5e2c009000e001414888a91b46218c1658c49108a0b4443982cf10ea008c01386e110b2216c10088231bc2143c27c8deb10fa220c13c83d9178a082a6f0c0050012001c14888a91b46218c1658c49108a0b3c43a82d110e636e444580250046049c3e584d302fe220c2a385db0b0e164c6f04deb8c22008c013850f09f221f4324888307b237265e2820e9b73142c7034da3859600240038005189221142c08825059a21d46cc8e09102a005c2f88d8b116337ec4418581000e0014004810311160acc286887d07b236e44508e030fce162463584d90cfe203c45282011b4517c64478009000e00143a98dea85670acc5524581804a008c6608511024e134c2f882b38ea61602148c2cb020600240038005056622746248845052220cc45888a51b92209416688751b32382440a80171676072c160870b06a61fda6e4c8b1114a0a4440582b3113a3724705c3531bad372616581030586037c07988831a1a379c44548b18522202c16582b3113a040c1af87470586037c45880f31b92220a458c2cb02060d7c16082c30e8e001c00280091892211402f8825059a21d471081ff072a05bc07d88b101290a46003800500120b2c159889d1892211470588a51c462094166829110e9388e165810306be0b043a38db105221ccc6e3c0071b8e388a148c74705222bc271ac477010d383e2aa84ba9c17001c002800905960acc44e8c49108a38d440882cd10e61c2c3fb8e0f1bce222c55c888f1c161554529887c9c6b0acc44e82cb111e00240038005052238d400b866d1bb6228271ac2cb0ed138861658de98e8e1bd26e4cdc909b531260818c489bbf008c013820f039600240038005002e2cec7104291911e0024002800715722c6416581030c8e21f41dc8a7b1892211414884be9b33008c01388778c7a3662159c6e10566222c43b887310a22d9c1658e351c72))))) (q (q (q (ReplayFast.packedGroup 6 0x35ce00980d69adf1d4c5524d6d85b20aa2697c27d1b4134560cb81c29a0f0a145454d03842608440cb81c699e70e8c1e54ced8d6e197a65dc127024a028c06d4cab858632ac1634cb7833a0c7263ec4b10db931ee16e8a3a94d712cc5354c7581b20aba626c43f0a7931260da88f4988f0ab405187e4830306042ed4c258396229a5ffc3410e410a5618f829484070b2410182c291131b84444860e977b016452540978dfe025c494491d827a0c6a04bc66d123a1d2c04b4b7796ee1b82193c32715b92e9636c82dd05851fee0658522890705143fd8482861b0e841e64099827a150a04bc099012e19ac1864b9587420f221eacb6707a92d7e06984cc9603109c1fd842895db0d4c5768151144d2bb616a82aa866f0cdc13f831495cf286c6974acf858a09641614acd80260362562c333066a01aa53ec36b0d521ce252dc4a314b529ce25985b9027214fa52dc4f70995053e0a78140949b1c642ba8a3786721c6a516c4970a0e17d250fc74112631ab46e748fd8e8e2bca2ffc4970ec217fa478c4a51b662efa057c0af176d23b6476800d001e002c412447f88fe154c37745f18db617c2250c4190941238615680a90fc923661cc84d8800b001453e4347800a0d1a45cc0051ae522c60028d94914b0014576489d800a2b9a44dc00519e5225e0028d0280fb001403e4893800a311a03dc00500f500d60028034911f0014470407f800a01fa01bc005006d222e0028c7a8073001401c4883800a2362440c00511e115d600285748fcb00143f2487d800a2ef243dc005174921d60028ace90e70014539486b800a2932035c00500d521a60b0815506311f6600286db006a00e4434801710d6151c2b788670fb2218c370885b104621cc45684f11526161c5f5884e90e70014435856f0aca135463e828518be1fdc38588608fb321ac3ec8577000a1d4c65b486b8e3221ac390487188a61102437c2391be921ae002837707062382434c0050fb22ef241bc153027d20be0af857d099213142104819846e089a3f3c005006e00d416a8b948f9f0b541c747cb82ae0e4a0adc15b01291f261a08e048ed31804319471d800a22e2377c5930bad06b60d68247143e28740f7822f0f05091e0e882470c2906b60d981ad1459160616e8353188506be0d782968a430d7c225c2dd058d100e320802687a7144c65d429196ee12fa030c0c300c107fe32186fc839b1d7c6c541038c021a943e340c18d421cca043c73d0e6501de0b980fa80c706d4566406187722b145ef40278a261bca011c3d90033162426c4009879613c2003c81908410016447801905220024003800505c20b5416f82dd10c6211441288110dc206d44298ab9163e008c01388a480bf03e4164402386be223c0048007000a008c450866d0cd6226c42f805d8e96296a011c7410045009e1488009000e001437f870b0e122b7445087e70466112c0134025864e030414d4023911e06d458040198206008c01288a506be0b0c160801900ba1ccc39a817b1b8d01764478009000e00143a58dbe80330094452801900ba2274323874715e101760048005000e040c01288a506be28ec40a801900ba005c16082c312622164428820116ce368a02ec6450ed100a60e681ea804b1bfc011c009000e00144508029114a375c0048007000a00946ed8863052200a445286e510a22d9c031885b162621641008853020601841a98b03116a0cc418a82c102e6094c0e5802314ae0e441c687570326005c0f08b3b1029009601488a5000e00140048019004a227432387530dee140428c870b0e3a1fdc3e78b02804b00a4452801905221ba44288b6700c60094445805d1c16017c04a802900120014003882507a6211408182c3058203ec043887b00ee22a427a87c8810f040c0308331062a0e441c682530eae07fc0c940779a4211140ff8c4c80bb00a4452810306ba0b0c06f80f900b900a6081835f18be01dc0bd82c2804b1d6414886e910a22d9c031885b1626214c4478007000a00241e988450206008c1ae818905820e441ca831f03fe33b44084023800a2ae400c802309f603ec5818dd680471d640048005000e20941e9884500320a440818025004600a416180df01f635b444080c31bee3842014c759000e001400483d3108a0d6c043848b0bea15bc6fc40239c16040c0148023000a0b0c16080fb09ce16ac21080870bda0a9e126839480c700646d880771c66018a03bc10306be317c3a082c10e66096c71a40639116040c4528dd90586037c079805d9a1a220a013ce0311510066148888f004a008c0048007000a21f402e88630dd2214c4288ab916ce018c44083b900ee220c25d80191116146c153855510e6228409180df0dde34346f6401980c622040048007000a0174431829100321ba403b888310a22d9c0128023004e14840c88893023a037c37785870806228462f88a51bc21f9c51b8b5e8807001c002800910fa218c62484031b6e0d4c6218d6f0ec21942201c713111e0a4437488530772001c0028009108a2c64030805f06960d4c6218d14804f018c440888f10fa0ee40048007000a017443182910dd2214c55c84bf020600940138825018638da153c88f07720a443748853157200240038005054e22841e98be510890a9e55c888f020600940048007000a009c2aa886b18ea0a9c06188448567) (ReplayFast.packedGroup 6 0x3c5c5014f1981ee12bc2784f178cce27c278ac35d103609f416a835b1c920b12789c6a50d463922788c6990d363922787c66912a93c3633589e69e1709f416b8a3a9b97372c42f4f0987e60fd400580389e0f079c302800d0d5630ba782c00f001600344564f039d66379430d86d709e13c0634f869d11613bfe33689f89dfb1a9c39c4efb84fa0b5c7214ef98c0a180c01a4ef78fca036458ac06503851ba63748b15020d3bd6169803d15c5119e23383f69de7142c74f84cc9de31aac3568e489ddf00cc0924eed992612b42784193849a064a775c6610cba06941134ee985be2c0a5fecbfd0dc13b9e40287330d3a3922772c1e105893b8e3638240867f0cfc19e806a9dc3152461a4edd9dba14fa76fc4a5177e3b7629e8135086e01aa3c6c75d0f193b6e27b8830822f0ce408b4ed98c8e143417286f89daf1c3c386897a8be317c40ec803699ab15241dc8cd517ed3b561b78e789da71d4c4524ed1938a19b44dd4ecf84420032766c8810e41258e251896312f2129438889b69d971d044524ec98e420ddc38c4ec78d5a1cca4b1c4a312c626ea762c36500193b0e197832d00d5381e3908c9f86760ce40354963894612944db89630e12271a5d7c66d1389258e2518e07138a258c39e829d0e360ce444049638946381c4e28ec312c6216410084a9094e22b425286db0dae270433389bf0cbe290433c86a90d4e327c5d7800d0c2a1cac0e5831d02e60b22703cec30946381c36b866b0cbe26fa761c4a30952129c4568225137e129438689b69d7f19ac4df47558eaa01624b1c6e50596128c25484a7115a1b6c75f8963059e252c0ec8ec09d7f0b2c25184a9094e22b436d8ebf1d830d4c1604ebf8596065c5ab4ebd84320c5275dc527150129364f0854913a5016602c8a4c800b0164002434780b20d1a45cc059117122c602c88b0914b0164452489780b2225a006c0590019002e02c800a801f01640074c9380b2324a440c059110115d602c857490fb016443e487b80b221ea38ec0590e3921d602c887490e70164439486b80b221aa0dcc0590371011e02c8046809301640244a6780b2299a035c05900d53ae63a08af68f0b0a4c14b860f029211343c24eb7836e08cc1494eb58c6e1a641f586309d67016444d800b001e003401c86309d6301642b3856300d53abe36d84a709520ab40de80349d5b08fc0e34eab85c60c8268ec059001e34721d4c0590b7616f41d44ea98e6638241644ac580b22b12753c0590c76108c20f8519008d347e02c800f1a3d388e02c82c50c5e388c3164ea588e23a8e2558545124a14f4750c1551c9d300e0be8c029d3f01642b6857100d53a762b185429d373a5c25984b11d33228437f88609d2f3a54507870313ad3a5637f870913a93a4e50386ff14113a464e9870914193a3e331865d04ae089a746c059001a002c00787f69d13197474486608f331e643cf4e8b82f62bfa744c60904aa089a743c0590e161bfc1a98c9d10f62622742c0590ea621ea741c8390f0e164c5e641ff85ee1d740ff4e8188da0e8c2204e7f802a10ec1144a9b8c7e2a6a73ec0f7059139ee00980fa9cf31ab439c4e4f82e6393a73bc21d0cbd39d612786ce9c1719147054e739cda25b2738c1910bf939be34e87309cdb199c4b54e6b86c60d8447a4e6984ee0e5a733c0f500f539960bc80b49a4b0bec608446588ca34922f6c5ed0da12ed60ee8bb49cc7076c1074e6183d218b272fc66d12e1397617082c09cb711542214e5992fe06d44a24e578a8a14f40aa813e9cab01942c24e53930a3946336897e9c9f02ac09f4e4d80b21cd471187309c9719b44b64e4980b2002c4584bf397e6269c2a789c89c8f1194228849a9c8b2f042a2853d02aa116c2c24e4383ba0b02720c31d033a07aa71fc2550cbd38f60bd8e089c6f0dbc71b4e3b8b7e38e635387309c6f1aa439944b987b20ee424084b9179938d602c800d001e002c4504e33884a109c22b83cc9c4705e45334e21836a2b02708c0450425382e02282109c13096c44dc0591135381e335866d137e1a444e04cb1996227ba701c0590b82324c006800b15f300dc01a82c886030b34180444585a21112358c28915f11abe02c815100d515fe35780850d6115ee2bd80670afd031e65c80c698d302346344c95894e325266ec89119b92276251889c9bf711dc6404c878c0a321a520c609148137e63508768998b0b746624da5850a3692684c2531a1133ce2368cf290df068c4374819833220626cdc6011b3537d64f9866913e937b602c800d0016003c40a4de78cda255a658ccb114012e5e5cb8de480ef02ac03b4cef99de27fa6f2c0590016003c00688829bc305ec164481b80b2206a44dc00d1135377e5078d0d1389201e3c588069bb30cc438f4dd78aaa2b02488c27d05aa0d7c160405980b224426e9c2db0555371e14586dc9b6f128c36e4db3957212ea05cc0b9052d36c61428369058136be13e80f305b20b126d4c01101ad34a63418d28988f09f43f28c4700222b3a6d1c0d305de0ab26ccc2e90551365617d86f89b271d1c6604d8b87461de25dec19903852a5654a84209563143c266492589562ac204bc1d90581016602c8097124924a60088d8a80b301645de89289b17065c3f24c4586be2ed247cc3310e41016638588f9188a0cc402c4d79889a37f202cc0590e41)) (q (ReplayFast.packedGroup 6 0x14f281fc00b08de026281ec28518f902662598098952f0cfc1418a96a0771ad46f250399f7a0b542298b831f92150281bc987206b1c2c50650339a162622818c6691409372e6e588a0a05b34844c54ffd9ffa40b47ac83050e420da47cc502f81ba0e7403f502d9d9231fa72cce5912bd40ae16a88c8a0531d7455250278b6a003c005888aa04b0b9437b502387360fda810c0ab01f5407e12786d11961402620b845709313ff67fe88f9201140762a1813d2037222c4495019896640567b588a0a013351c80a90091f31405e0058f329b9b3734409500d991a2282804cbc11f9e403480450159ffa2f046a38ff90a8604f4187807d07421b727fecd4706b631fc7fe8ffea02709f45cc50119a42403e4c1897f0cce26127fecbc11f9e403446e8ffd0a8140362dd853d201712c4259807ea013003c803c00b200b323471a50038cd6204a46ec00f001623741e64837906e1c827ffcfff0e16400638389829fff262c3878a029ffb1cb438c4fc9814a3f2263fcc7f1ff726243878a009aff35fc5054ff9896212cc03e4ff793da19b45024fe9882e115c1e74f93881e0e6c0254d479fd23e4c6a38fef1d893fd60df82409fe71904368845707913fa67c98d471fde3fa40064ff189c60fda7f7c17d02ea2efa7f6c18f00d53fae28485ca9fd33fa43048e3e9fd302046a384a5002a00447ac813f1f92019c7e183c89fcf087c0d34fd186d60db40064d479a8e3e4c5e08fd102fa3b127f2c6d70e420c142a14fe3940a329c4f64fd18a8204ec7624f9d9f3a27d27cccf9b1f31351e00a80111fa21b5c1e68bc100ce351c29e4fdf97b21c2c4c44fd3930e25dc222892e9c7f097471f4fd19f263f4420b8015079a2f047e780670022003409f825d0a8219747e9854309563f7c2e54fe18f62283a7efcfdb1fbb1d6438c4fdb97b23e627ecca0f1faf19b45044fd58ec21b427e9c011027e1504006824f04ba1cb4368871919613f4600a804a9f9f05f40ba85409f8b0dc41b7800c9f270d4c7c98fc50832020c252801111e23f242664fcd8cd6260a7e3cfc71f9734847294fc982a204fa7e3cd2113113f1604183531f26005400883c900ce04fc4784b3d938e27ec59e89a09f871064266429185221b827e0c4ab09d13efe43a87209f7b0cfc7ddc2d505513e4e1a98083002a00441e68bc10096019c0348419027e3e4c320854108ee3a24552875319613e0e7c189a89f270d4c0418bc1002200541e68067027e3ef403483af1f7615042d284771d123b247c94fbd8b7615027ddc3cd00d2019c5e083af1eee15042a185a508ee1b5c7b488731f2e3eb27dcc60f0cd63ede4b58fb5836a25527cbc6ff1f2d0de61bd83790da13ece1758daa9f6327fc4f6866b14153ebe3a485f49f5b283450789b51f2227927d5cc5d141d3dde2dd869d1eed3ea6506888913e13e9e0da888897630aa415782d901b119ee5d8899f0cf6281a7d2ca0f138a164c4f14f859f0a26ea7d1c9db0b2626f27d0ca091382164c4ef467b941e271450089e313f23a0c33d4f9f93ea0f644cd4f9d8cce27ca7cdc6ff18b935fe6bf8a049f273e4c7ccca0f1f2f1c1c5004f939f2635fc370885315721bfc7cac9e51c1e26d27c9c9af140a277c7c8c555178d3e3e4e1859313c13e3613982409f17181436e4f8991f232c27c3c1d9034d3e162c989d89f0715544ec4f8185520abc17780d89eff28cc4ec4f7d935226b433389ae9af726ec6bd89c09ef70c143904f79948232c27bbc53d094a0f340258457081e11e2658cbb119613dd64f68f73940a3dc63368a0a9edf0cec0354f6d8cd238d27b5cdbf10253da60358f67886e19727b2c17902e60c727b1c06700d20d2a738c7611ce13d567aa8614989b12c46264f1d801a3c726c3c7611b0d3d861368f5f86b60e527aec2790c7208427adc86b068615ac2af88b506a604ec1c7839305be02527acc4a511e203742a14a8d89a202dc5464451877e108c22883ac9cc706f47314f578436198a7aacab30dcd3cfe35087389e1307041584f078efa00fa3cac79510a13bc60a28c689cfb034c6914e039782108a649c289050e1f62314c177050a0c7460182390451017e31485c10b7e324c396872900be380c36c8de480bf17042df8e7d03d2017c36c82871e6a18ca02fc1e90592017c2738c869cfb0a2400581e91cf9324e31485bf0b82324c07b828900160dbc7544c93968a18a42e086ad0d2e1a846498f071e6518a63148ef1173918a60088f190c520dbc1b88f088c533c6414487390c5239f2778cf3f0e7239e477886251e6a13c477686db006e0b2279fc36f06e21cac7838f091eaa01fc3018f3f057e18ca7aac8b11e053d4e143807a9ea303cc7a7c2df058d021e34f80869e9b07741644f4b86de0dc40074bad899e2eb406b4f4983ba0b1a7a3c63f07ce284a7a2cd7b13753d0e33489709e8309b41054f3f801e0fbc7764f3d86e23cee07782c69e7319a44e24ed19da2270279bc9cb19bf337c4e74f3587e600e2778c0f91de13cce4098dcd10bd017e02f82c91cfa3bc477c8f2b0069017e1b8805e9e3f3c6c78f4f319c1218ba797c9f11e5b19b45074f2b87e618ca794c2dd1dc93c9e1a983169e4b21d43914f2381ee3be2790ce2318f53c5e78b8a088bc3178438c4f1f82fa11dc12e8f1d8016003c4304f1b88ee05f412e800c9e2f) (q (ReplayFast.packedGroup 6 0x428e3048ecf0cbd42861e68bc100ce01a429e85430cba198463380ab0c12089c276808504e23f542e54f578c123d5a84fc13102724276848806aa13705cc09c82c9033a01ea84cc4ed0dba03dc3048034a12f14f48428542a12b354c32790938d1e1732357c53f20921abc052909199f201ea847c22b211b1a4461d508b97822374330854304a6393c1645089938a27e45e6899e815f1b6c16482c105b202ba843c2c3058200d40f18e489ac33d646b0908582ee3f22841c76f18cd42061ed84d88c3b1b7430e82c8a0ff1a6c1388fd49163002c458889b059108ae1158ffea0fb106420b85f4a0f714f43638bc0a0f325fc72c860e963b13cc58e50779aa60f2422d853c8457093c11584a51c56127c14e906f0d3e1d2c3995075836a25c2839c565093d41c613886d0a0df16ec2de8f4aa0a3002c09f4dad8b4e1d242fa8c498ab6127a363c53d2092020c06e422b849e08ac71585bd0b761b1c6d68645075e414404383a9001a226c0058d1f1c92204c164888904fa3122363c60b034a00340d0869f0e661b1c12f50518dba4144143828900fa01ec8024f8393da26a47c18bc69b5b093c1158d530792012c033845b1d3a36b4829422b8c6e1a5c6a983c900961ccc39c806700d23a7436385bd0b7604fc3f88011001608ac12f861d0db9418e2528edb20c613b20e2c27f038941b632083c89efb15946584cef9efa411c5e38ceea0d70dac2dd800ea0d30874331503d874240f2833c479001d419632283c8a0c716d4724424f86a6093a830c8131112218a0e2c28b0389304e2dd86a71825417e2db8fc09a8f09fc6a3505d8622151282cc1791c9128de51b886aa0af14b432e84770d6d128626184a0a09f151c6aecae71ab9410e38289869fcb0aa4158828301b13f3e36e85c7050601ea7e5c56100d53f165e389b29f7b0b5c5c14d5da06e34845e3897695cf09f47de4a97834e01f2397c9770e1626d21bcc74110f50ae616c8b82849f2b9c6ae824f02fa14b482182b9143611dc00742b99aba2b9c127852d208605f41bc8eb10ed21594264855b0a5e14ac827845b075e0f2420d84170e5e3f142e5889308ee414433080b5103208d415c82bf152e082c7e34fc58aca05f42dd90568e5f05f43b486410c8a1cbc2e59051205630ce690897f130e3964444472f8e5a1cbc6c1437988b6127c1868dfb001d093e6ae8ae708b635141d78fcf0832106c20b8fe5094a156c2b384c90aca3ac41e08fc506f2093a415ce531311093e415824f0c8e18ec619825d209a1da421e905105c209642a28e4f058930ce609835b1c6a3c547e5424f8ec6093c33c825d0ed240540058c23087a192c2a2827305ba393c0918a57072e08fc10581cb18663ea63708f749867216410086151fbe27ea3b4c21b001a1824619424f982633e482c881b049e38fc821807d0ed21b6429a864b016a0ae410581a91fbe3ea21bcceb10ab6129432283790d2a1a4c1ae8e8d001a348482ac27d205520ae69d905486f3304c67c905506b6360c1bc8e8d06ee20ac690505582f205d403d828901693f165738d5d1f9e3f941e0841708b6351482a8fc4a0b7003482b4fc59d6215941b8836f20b21a9c7e29056a0b3304c67c90579c6a002c7b5505595ce35747e7841708b61a4450d83cd1d621d2c6c14fcf88b63f3c1e7504f9aba2b9c22d8d45209e05f429685b52086003c72483cd15260f22827cae708b6351482784191f81413e255845b079e130c2744f1f867e0aaa6aecd5d1e3e2b9c2b28fda9f9f12946a98fcf0791407e0f086329e3f2b9c6ae85650ab63c7c2dd90090b761cbc396817d203e3d2e71a8c8d801e00340058c8c9e3f35742528ae71e96004c1ce8f1e9e9735742528ae71d62159422d83c9082e0d848278f4aa0a71dbc09f5051850e0a2403f504f99621d2c34e8d829e973d2c06e800b1e3d3d2e041817501ba15126aecae71782127c00984b11aba3d2c2a2504b8ea633827a5cfff0b763d2a823c9a9178e27b2822c82d14c62b2442c86e1097626c27f2cbc11fc93ff63208cb09fdf26cc5e38a0a9fcb127c2588fcf80263c7e2a28d5d82aa05d409f4d47958a0aba573cae71f9e12946a3872106720cec1828d5d00d5351e7f28fcf1fde2b9c823904f207e3ff46a38f1f07823a6278fcfef1aa6412c23b90451e3d413e1b28ae6a08f3f3c7f78ae71ffa351c6268a6b177e0c143908fe510c201f403f90458dfe38d27f2c36915cd3f3e5738ffd1a8e2f047e78099208a411c825872f1e3e11dc0078def1fca198c1818720a09b190431d86b6a097197433086d70622150a823c25d143601f2822c53d0a821b5c18886629d9312ac8134c37896630dc0054e0d82ea01ec259853e95cf3b241ad8d471ffa411c7f784a520923834009800b11e211dc7e48fc315cd38366a38ffd208e3fbc70684a5208a0f045ec88a0a08b354c2a1813f00ce01945ca8e8e9c1b0d6c6a38ffd208e3fbc2528a291c6a351c7fe90471fde0d6c2528a29001e002c40983af20921cbc39685a720122b9c20c83c5099a41147068862a08b003c00588890cda005c3228811036a23d406a8d8300d52b9e573904507914126252853d0a7e354c7e48fc2a08f2f047e7904311ba402c29e8dfb08ee0c34822c0691d1123765e088dd001e150c1e686d700d23a3a821c25d192e3a22820ca6b205e) (ReplayFast.packedGroup 6 0x1b74266861921b14146057873b17f2127c38c4f63849e02bc7b1905108322f0e1708bc2a1b7195436e5051894a354c1e4907700ce116c74e85bd0b76425c6339051099a1dbc35490d98dd61cca5c1c27d05b62e0c36e819b11913d8e12780af1be20f34025806700d2106432086470e8e2c8c39a87331ec616f46f9838f07260be404a50d7836a01e2861d0c313554356503855513bd430e86189f8a1a71b6c2a18d370fe137c63a28df0a1a30b741c750cf93f2271450389e317c2267a866c4ab0b4614f2649cc930db9432e13e8321188d43262d285f482230b0408882c8a18f28044ee8e0f1359431644d8e49058d42ee23983caa14b1c2c4c2509d815600d284dc98912fa15544bb508b82f6422a7c7cf8f1419422e0b985409c6310f47184269842e09a41204ecf9d9e2a5a717c43d1c5d41ee4be859312f1366613e8d98952f197c7048a970d6d414e70482c6a04314fc2a185bb01b93f7611786c0826304c40354fd385ba223a604c15318113e4668e800d121a38d47c888a89af71b6c6448ff88f9705743e54a4b81860a423ceccb91215056e1c7839305ea295a057c0af20e61e7436b86db094a12cc38c8721178235ec03d815b0cc60674453441b9fa6257a0a5c29102962f1a0adc0af20e61e7425984a51fd22f041e68067009610646bd902100f6106c255815b1fba1c64390834107060e2406d81270be2292a7eec08101062f0412785bd0a821ce40b986250d6535ee3ce84a5079a01a40338bc109661b5c05790731af6197433190bb1d1d35ee05790730e321d64057879d094a41cc25983cd00ce012c20c87190e4212ac0ad8d7b06820e0c1c48a4b01b630442f84d7b815e1e742528bc120e612cc1e68067027e15042c387191f2612ac36d86d702b6093c2dd872915463f8c32586e110a22d9c6bd84db01be080a551cde5190e220a3cec0af20e61e740418d3701ba237621b8fbe8f3b02bc38e879d015e41cc0ad824f1546192420c840f11ba0f147df4c33814600d246ed073079a2f04033853d0a861fc409f90b3002216ec46e86a921152a8e3ce80af20e6056c1278c23213a429432890490832103c5518c330b951e7605790731fba02bc839907b02b61e7432484191ac20f345e0806720a6150a847ca5113511e76057907302b6093c3ce87210d8e3d640a984190fe231ec328479d8f3a02bc839815b009618fc525c721068240423cec0af20e6292a057c15b049e423c3ce86d7094a12cc24f83cd00963fa45e0806700d2106432e8663217e3a3c0ce90bb015e40862d49020815f020c36d80af0d6e16f484d50c38aaa276a860c2e9055902be25586db0d4218fc7e380af2137426c2a050bb827e3b3c23b85408f3b056c3ce90bb216142fe32e82570cc542f63858f1ca17731242d390770a7a14fc20c8417178217dc0b690488f3b056c3ce90b0a167127c1e68bc100ce01a42a18d371c9e319c00884ed18a2172c50cc661010a089a3cec15b211e1e748528649049e106450c840f082e304c82f90b30b7a42ec758852d192e42b471a4c978d52325a85dc15b211e1e7485286490832103c20b8c1320be28642de824f21660f1426690bb00d6093c82d86a904ce085c0ee825ea177033485cd0a7216f1aa485ad0a300f942ce2de849f079a2f0403385430fe222c250cc15b143242c685690329f7b07047de50af8376069a357c53d087a133482486af2153020435b4a1982b6423c3ce90a50c92391420b840f049e28642b390a8a15b42b43828e50a15b1c144c250a998261ce435490a90c1219542a29051215704e403d50a98e721aa460986dd21523d4e1448f52a1533924704844aa14f38d47b5c00d1ed52866847853f0a7a1e74852815b0c92106472283c50836133482486af0caa05cc0b68fcf143234b2852c63f1846180484e8d53079241dc32e8e9d00ce1a940bb90508f3b423c0ad824f0ca2192c207909d0f3a30ce8528f3e8f3b192c3008fc718661e7480a50a58c02308c06085bd0e5237e432f82531bc92a8e3008c2309d22a8c2dc8e491e26197c31982171a1142763008c23093e0f345e080690cc634dc7678e8ea11f056c65850218a8217dc0b6813e916322c40ee82c105920b8c810507d8d5a077c319502b8e721f3c29e4ff583820aa27f6c5a3106130ce1408f8a8d8f1b1c7ac908509991f3e23880dc845708e4157415b90e608ac12783af02b61b5c36d84a50966127c1e6804b178201a4322865d0cc61dc474786910d8a1a4c0cc8ecf0f9e16a483e47cf98660b541ca81870fc9056e115824f075e423c7f6845b093e13247588c4920ca09dc619833f02b63fd436187ce9feb30cc67c807b050640aa0adc45b067e127c758827720ca3124115824f1fea1b0c1c9838f05d6056a7fac45b093e3ac42648cf91fea197c36c902a9feb08dc5734feda11e08ac1d78fed1a6e10dc5e08d5320ca106484e86c50cb242946198ff5099942960c485fe9feb0354067833f00d63fd403d509d84563fb469b8d53083210dc8328bc1211e0ebc84f8bbf099a16a461980d5019e42727f6c22b049e3fb4832864500ce01a422990770a86319c0558011174a3a3a7f6d08f04563fb434a86931fbe3c72850c2cb058d3fb61159095082e103c20c908f21420f1482484cd212e10f4851888b0b961d842ff8d831fd9222e27680a31115)))) (q (q (ReplayFast.packedGroup 6 0x2044327840f083222c420b812b015e093c390805d1b42114c29c8bc1062e0c64266828d043a222c449806b031e17fa54bcb510a72076c7188307063a0874111806b02ba3a6454b903e860f0a34183807d19d9368604c8e9896a3150c5a4c30b0cc5076e14581da952f05ec05a4a7d8b7a0a3409e8e19207d22c620b8811025602bc1278a6b0a7a14fc76e8d1508a610f409d821d1162419453e83150516368253ec21d027629ac51e823f14fa2a5c304901494fb04ec53e905a9163105c057812b1dba0874408824f0c960cb418a8b51038a1b141204417882e23e405744179f32370c09580af049e408409d88b1082e19146a98f77001a1a7c10f81d704de097a20bc8b11022193c20b8b49053a41bc7acc69f0e9641c25a4c12b049e40aa458c0af0256408409d8dc305162044127864b0c921064207905f169216ec4584b4985162d246e64dc3825602bc8208ceb0132217c6e180af0256410467580991eb201f414e906e9eb3410467580991e65373629e853f08a604d40354dc38e0e21826dac035006e42826d6c13b0639351e31b86392129345609580af14563b725c5c28d0db92b265359014902304ac40880af0c0231da408c12b015e2b2431b8d53033618e404c8b8b1021323623984770c652e2e3028dc69693086418a833919612b267c480ae958b18146cf81e5001920b614584c6825702bc12786db094a12cc5e0882d025602bc5d584a502563ff4025482d94822be2095c0af11f204aa357c1fb04bd04ae2528bc1015e093c357812b105a290474d482d815e1abc25283cd00d2066c0258645039210645e08fe9075e2b144168f69169120b67c18f9116aa3ee44168ac90cd6431a5aad07512b52d2636d86d70ec243247f34ac5894a012c32284b310230ebc378c863108a204c7d38810825712940258419079a01a40338fe909661b6c36b83af1b5a38ac6338d150a6e04ac83746af8de212947c98bc11fd212cc36b80af0d5e175465846af894a2f0425986d71962290485f8c130d5d1bc605788f9094a012c31b8bc109663de405744c780fa01fc03d903a854343544d7429f80d60cb475e41db844a0c720cdc0af049e09fc14f819b08b613247588ac51716351a0cdc29f094a02bc13f8b4903b60a8420c84c70de2354c1e482ad0dba0264034819b0386204c6e188a085430a7c25284cd019e02bc0ed8b4904fe093c1508d5320ee2d542da8f5896ab076c057829f169212945af824f099a0a846a980cf0ede2bfa150c0cf01aa0a82585cdcd1b350a8613f83c50c823eba0edc0af16920a7c252827f075e076c20c84c71aa602641508a5d201a129413f8f8a8c3b09fc1958fb2854309fc32782a1035206f483042a1a182193a0edc0af16920a7c252824f099a035406781db0c3a354c69b8b0b0c72425463b860500fa0a82585c29f094a133406a824f015e2d240ed80cf0c3a3c2c328461d84fe0f14562806b062a2c2c10c821d042a04ec150c8a100fe32320edc0af053e12941278b4916be133406a80cf03b60a842298e9d14ae0f14327905106562d52150c27f158a01ac18a8219043a40320edc29f094a13340678b5f015e2d2413f824f0542076c31b8d53219a1dbc30e41db849e02bc14f8b490542129426680cf1b6a354c32890771a6e169c2d28e9904fe18140de81db1b3d36d625284cd019e035413f83c5158a01ac18a821d04323cca150c4a5099a033c5af90831b6a354c327804920ee34dc2d282a100fa0b5c86242a184fe06f4006821f03ae09bc18a82a1041536d625284cd2106035413f8417078a36d4562806b062a08747cc5083819e0354828c27f0c920f147d7cac500d60c5410c9014853f127c14f411b855e046c1544c758aaa26b214fc0af0096093c5e08faf0c8a02641e6806900ce0a7c63a4fe7801a367c644824d0da13e467c1860f111241144d88a0b0aaa27827c1cf8313dd345603e807f00f63e4214fc27f038634540cc8315053e0b027d7c0af17822d2404c8f799ef240527b4c13b0b5215027accaff05b6422c8434d9f9fce003263ac27f0656367c63a4db58b4e3eba633c6911ed131464298ab90cd2431a2eaca4100fe037632e90bf0d6d02be05780dd20e636d206ecf63015e17547ac80dd0c6a18f47e3863b1aa60f24033845b21a618f42529039098e1bc47c588c88edf422c07d40dd9eb202bc2ea84a51ec60374320906d1aa6019c034845b207213dc29e85431a6e319c2e580110ede021434990509897021462540dd9eb202bc2ea8f6301ba354c1e4806700d2116c252903909ee286629e85431a6e314463385cb002228643b75051844e198281cc4a5212e133206ecf591ec602bc3238fc70baa0f14057864705da0cfc46680dd09923ac415881bf20291abe03d905a81bb175420c84a5099a03742ea83c50832129426680d500d6033c2078f591ec61abc81c85c7111540e64498c5119f13d6605781cd0ba9368603e905a8bab3d8c057804b0c82191c2ea8fc7015e012c20c8d768bab02bc025863b0c8e190420c83cd00ce3e4c5e0849f1ec6093c2ea8da10dae14f42a190b32105368603482ed17822bfc13e8da12116345481c90cb18a2197465845d5815e012c20c85d481bb129484b8f5901ba020c7e44c4fa17e38c46274f63815e093c8288f630c76354c1e4804b00ce116c25290d3212e) (ReplayFast.packedGroup 6 0x75c85743078aca3ac41838ac58db218246d3813d20290c1e834821d0a6a10f45a88da7060e0c62531c21520cd1bc601c803509dd066e2a28b511b4e0a34817415b80ba15942ad8eb1094a0014127819b073a0e841e085450c9e3e6413b8a310ee208e40ad419b80ba3ac422d824f075e02bc0cd90651d860a1418b8315027a086437848939d62198c29a8c668a5709dc7618240894318ec1e7440f8c820f3a15bc2390cc50016250805d0a5e14b4295845b049e0adc00285a30b6e16d42dc889314c6106420786470c7613b41868e4901ba2b14545827d20212b166588a3910d5298e449805d08b60f3a449c0050b6e168c02e852f0a56093c2618eb111260f040578da716a20a3480d489380ba15942508005056e14b422d8d45172a224c562430b9d860c62002c2b70942017422d8547075e0c2c625886b0aca1cec002871b067208e47b18a31079e191c631908f0976200c53190790e1e35744f44c6392ae26bc4f590d712d9312e18585bd0b760adc02e852d08b6312c18683cd1126003a625c2b70616017475885bd0b76093c297852d18963d8c0078c971961312e6d386d9189341a4658430b856e128402e852f0a56116c1278c4910d6157c2b2830b18960e841e786470c76415c6338c63202135767db807898930adc250805d08b631246258d5d061a0f3c31d90571961357615b8cb118920174758830b09420e841278a311c5e08e411a85cb02e23252676cbaf138132561c986ed07190c2e02e852f049e0c2a624c2b700ba14b462483a1148a224e85f8cb0861702bc5a88da7051a224a15bc4a100ba14ac22d824f0c8241b45ca83cf098613241858ced192a1b7415b875d0ded0c2e3a1830a99db0174250845b0c820f3c2b28b950a5633b467acc771fb533b602e84a108b619041e7855b1d622e54836852d049e286c5188e2f0ee21b1411c8cf50b952b4e12b82530c65128602e8ced09422b4c2a383af19dd314613e8a8a94730ce451c44a190e6128253ec27d1761128656984a119611abe6bf8fc50d5e314437044a19aba2b4c2508f990b7616f48048a7c9abb2b4c2d38f9899db2b4c02e856519da31fa68ac27d1f6533b6127805d0a5e3ac4633c2851b4d2b4e25083a1002a0174296845b075e28c471790bf148a003c2de8ad318ce3a3c40c80650472161463a80dd079e18fc22d8547075e357263ac7710e35319e2de8547043a21ac7d686ff1fdd2b4e250805d0a5a0e8485f8e2f001e16f40b88a451462093c7588565047208d45698af98ec60e4a569c4a100ba14b41d090bf1c5e003c5188eb1046a08e40b8824f0ee20e4a250c05d049e02bc569907308b60f3429784a10a563ac42ad8b511b4e0a3457c4b518516086418e4af980fa41bc80d4ad380ba093c05782850a5e0c7410e8eb1093d1dbe173876e958b16e427b9062948b16942d4800e906f31d44ee430b8b7616f4399869f001d017602e839d096214f402e839d0962004c1858a450a8634dc41b4a9783522b9a522c05d07420e740958cb1148a169c2dd900900ba12c41ce8d3714fb3d640074a4580ba0c2c1ce83a102563f6a408d07d0ca11bae3758ee28ee721445b390888dd7071418a46af935e0a845e34417842a1abc120430ba07a0172184c46908ee1b42095c4b11a6e38c406bd0bf001d017602e812b015e0c2c20b80d70a7a3734229833920da32c206bc4170616017409580af049e33ac04c85430612035c38c873b0dd61bb43a886dd0ee6406a06bc0af02560c2c6758d3700ba204406b85bb001a32c4458c7431009035e1858cb10616093c057819b0256017420b881119d6150c18481351a6e0264320804b0eba035c23b8ff3070231dc3b9c1a10581035e3ae8cc101ae13343b98fea902333ac04c900c882f0c2c02e812b015e093c3908417208237341458ebc8c17400c4504417882e182c67580991b95105e20b860b85160c540d28c76882f18d43058c768617017409580af049e20441858a6b0a7a14fc76e8d15147a04ec11f841721b61ce220bc45320da10f405784170c122b14767441788a641b480a430b9022017409580af049e319c185833b06721c64035873b0dd61d44229901c8617093c0578c670616204453e824f015e319c6d0824f015e319c02e812b08de2fec6a9863b060e1b72185c81100ba04ac05786411aa6012c2a1830b0cc21b0c5fc8416902304ac057824f0e42204476e821d14892046408824f015e222c4588da08627198c18986dc916314e457c4811849e02bc4458721082f017405786411aa60264450807f00fa00d401b812b1a6e41b40348067049e2b4a02ec417102204ac057824f1162319c02e8ced152e2fec04c85431a6e01f403f830b0cc21adc394871920b52a5e5a88453193e319c54b8a7d94fa4052676c05d049e02bc20b88b118ce33b45fd87211b43026480a4ced9022017412780af082e22c4633812b1c6233b404c80dd0cba1ca4391901499db105c02e824f015e22c463385390e422be618b828d2029017602e824f015e105c4588c6702562be2633ca410a72076a57ccc670db22fec04c8af897f71b6429c8bfa98cf2d442298b510a720a1418e821d065e01aa02ec417025602bc127888b00ba4194033806908a6026469b8721006e00d403e88a100fe2b4e56986d905912b4e63386ff1e39222e1458ad280bb)) (q (ReplayFast.packedGroup 6 0x1dec30781f703de0ed400d81cb0f0a06b44b880bb04fa0b5425e82c50ba2037c08241cf8c0e22f205ec8590402360c67a885316322d0c55c85930b2e166405e81cf0f2117d6370864f092e2a2c2c38e5502b617d42ae86ff1d331d8419f818f0d8a1a4c34a8e350312303a6c1c1d10d16185254bc9b30776113c7f74a23952e092a0c7c4970ec2360c035818f144539be19f827d06a62bb418a8d67843a01aa2aec4370aba11722fac859040233d44298b1916861ef458f86530d762ef437f897113662d541678003048e183c33c8689089a17d43c285a1138933d6018802f0c2d2ef647982cf1ae12a2e2c38e550c9e04b46c08f8509562ef44bf8d2104fa2a2c2e38607102603dc67a8f18977b20fc10e8339146224744098a998c120a2c44583130a420c6c0ba800c907f21ac76e47ad886e1172096c6ff13dd02863d68765025a02820e7ca99039d093e2528507049d20f611b8bbc817b166405e41cf8002073c1ef86168cef0b3c33b883f0f12031414b4003836a0b3c37188531632183c1da885904022c7c6b38eb700051e161678073107a3adc33b40038f0a000c14b4e5590e63e62516c55b145917d63b0849709f6168c6c1840f0be937d627a8fc09b9b13cc2654dc39bea27e26e0c76105aa1254364848f067e3c541c74da19e2a0b0a6aec0cf1bfd351e07580349a3b13c467ac41509d5323e64a8eb1191d2f6e25280d517b524b616782d3125933be1428f26992b3ac45df4c758b7639ba633c99f07b22712244c4890da128de51b871898c70d9c762491d851a2472625c2850635312621f83ad0cba11d406e4bdb9d62134257cc3e507592bd62588a638a7e14f409a843300d528fe09e8a6b1b4e0c5c2a28eb1081e058422a85849447103c3e34893944601fa3e3c5fb083a17e2375c00b1a391b0e25884b300f519ee33c867a8d5f1b6c18e467b90b2080437f8c628a431a543e344a19c7e2f6a207c55d1f950f3667984f08013003c7248008862710f4349865c861b0d4c7a7424f8ab6132a0d5c4cb09a2034c291419b9b4e3ac20cac1ab039e0652057c439001d01760348e54800b056c057863b00ba116c2508567094a354c002854503360f24009813f02da1594758824f061a28c411c823519290c3631a8cb08337056c057805d08b61284252863b172a354c00285450aca18d418940af82b6001402e8547049e0ebc0cd8f3f1c5602bc2b28cee815f093c0ad800503363cfc39c87cf0c421aac39a8e2b1cf201742a3830d015e12c4007854502e60f341e085210ca10f361d7874d0d5d0c36133849f094a151409d8f4a84cf12c4007813b0a89066e0ad805d0336159422d83cf0c7e18dc2af8267015e21ac2a383af19de28c411b904e84cf01740cd856510d6056c22d8547075e2f0418683cf20d2099a0cdc15b000a017422d8547049e066c057801309620e742a28155027e01ac0b68fdb1462351c11c8235079a156c57c43cd875e3fbc33d866d208d099e31b8cee83370174002824f079a1294758840f0a6a369c0cd86d904cd103e1e684a502b6001402e8eb10a8a04f42078c49074218043028f32881f0f34252815b00ba116c31b8b9518ed0f3602e845b02b600145e0830d079e0f3431b84b118cd099e10e889282b700141278c4b04ce28fc6258267000a056c02e845b079e0f342588647081e2f042a2855f0ad6004c186824f0d86393c09f808301ba2bfc80846c382b6017422d83cd09620c3463b426782b6017422d83cd000a312c4358547049e0ebc1338e2b19de28c411c8af484cf056c5e0805d08b60f342588005189615142b58013061a151c1d78267027e020c36180dd19dd1b0e0ad8bc100ba116c1e68c4b04ce21ac1868fff146208e463a426782b62f0402e845b079a12c40028c4b0a8a21ac7f4830d1a8a093c19c906902761b0c325857f08f2003c13384168d87056c5e0805d08b60f3425880051896151409d886b06720f3c7f48d45049e191438d86c314c61baa625ccf502b6017422d83cf1896191c1e684b1002a004c20c8fe9178200141278e450a8a1584727813f010205b40f585fd0dda0b1a67ac15b00ba116c625840f079a12c41868bc1000a319e7228561189201aa625c15b00ba116c1e684b100260f3c20c8fe91782001472285450ac2319c625813f02da1d342fe4c6780ba116c0ad83cd0962001472285611782151400983cf08323fa41868c4b027e020c0b685fd18ce1dc406e4c678ec232c2625c05d08b6056c1e684b1000a39142b0806b17820c348348cb100ba116c0ad830d17820f3425880051c8a15840359069079e151c12783af0c8a3b0c13b8761071e0b547f790451f72411a562c2dd0729286e36d85331b4d19ee5028bc7135d0c1e3a68b9c82b70014127815b1b820c1a189c31319610c1e0ad800500ba116c6a28edb0ab6286c2b28567094a0c1c0578013073a0e841e08545027e020c06e867a860f017450d8565049e32c47588307043a28c250dc15b00ba116c3208b950aca129467a815b0c82354c25280050a8a017422d8b9520da3ac41278a1b146242fc34986c50472003c0b68c9482b701742b2845b049e056c32483c1015e32c42b28eb1158a312a631c9c5133e2d8c4fc4c4b9d62087483485350615056e127815b000a38aa0adc05d0aca093c0ad8649078202bc1838cb096a3) (q (ReplayFast.packedGroup 6 0x1b040358261166d13ee27d8fc08a573bfc4fa424f82b6093a290c9f5068f3bfc4f3415782ae056415541bb838206f42078a631591000e43981bb0006283c1a386450a42056c5ec8a0d13e227ec50789a113ca1b844298ab90a5626d442c82010b0e14dc4e38b3d1232072c06f82dd06a60b1a29bca0f141a1b8442c82010b6a16e478e835518ba359c34a85f50bda2182295c55514a514861a38003037619144d089fb0b46271c50685870dc221445b38bcc868f000c5078bd90c9e0ffc001895d141e06ec2c389f113f6283445189270a42279429584b70a6e25cc7d581b5059e0d1c37186730cea3b0c429885910a2001458c820116ce183c6b38715138e236419387dc8e2b16d42dc8df48a6f27c44fd827f0656300c3708e5510b208040ad8d5d1ac6172c237847718ba359c53888608a5706ec00189f113f628344da855502b619ac501852b12e60b3c38a452b8dc22164100827f0656300c2958537027a20d45de88608a570cac67745218006193c50781bb0b4a16a424b8f1d04e2366462e41bb90e6000c50781bb17b107162878b5e8377000c50781bb18ba29ac54c8c4d1d8619ec43041bb8006283c64189b51d62158c62e832d043a148448e852b1bfa21840dd81c50635320e2a380031c0e25cc50789f1141a1b8438a8853059e2ae44ae864514a6268238ac9f1141a1b84429897319062684322895d036a1c5456e4e5593f63ac437088590402056c3358a031ace08746fe831a9c0f000c50789f10cd6280c195835319de222c09e852110c137f629a813d1eae218254cca6b189a21841128a989beb2ef478e8861044624726f7c28b0635373612a83169b331a547ea4d838a7e41dc6968dfe9b030d0c391490d801e2432574cbcf01862ba44294b3785d20704105400390e6000a539c0970d623f4a45ec98f0b26264a3b9c091011a177a001c0031f3115761a6844a8007000c45e4097850e025a001c0031fbd052e06f81cb0895000e59b814b0aba000c32286ff13f21b8442c885104022d9c0ad8d6721121dcc2fa88a103b604ec5de47738ee61bfc2ae86e110a22d9c0018645029627e40ad88590402359c844885b10460d3439386791b0217b44508a6b14e60d5481f4d8193c6151c75885d704ea087467c847b11421b441bb891c9acf129441a477382961574001864502b6359c37f87730dc1359e2ad84a51b99347e048808b12060f642054d0f998a409a227cec30365052e45e86530006191435d86ff113e248c4f7899f13660ee45c786e10462214c55c8a530296113c4204c83877236ca2aec55d1179218e10e891d0482218a2aec55d1f31312e25284ca986b07046cc4c0580fe110a5dec6090626003434a90a28abb15747ef48358c0e10fc41a83ac95171c144be42418376086c120403f807e10322aec55d025919ee21b8a408abb000c2ae8587089a08745de8587089a08742908def065a24722aec0030c8a161c2ae867b1516312c76e4a8b8b0e148454582250446312c61a8585086e3012625c4ab0dfe3e9261ac15f026a151421e8def147f0a3451f8e6500152a2e2c385211516161421b8a410cc61b5c602c545027a37ba545c13502c2312a290c607087e0c4c29082668cf7017413a8c4d043a01a4545455d800a161c00186450aba103c76e86d709561b8474d82250cf6197a2aec55d043a09d45188a8a977b18240dd828b1f0d2a2e7618a8b0d0d2be636b853120d12a2e120891d035206ec5c7884e8abb12542ae4a2390d609dc7ad400390e6000c45ec6ff14151e4609d8da719291e1630389048cef417433045f5895604f41468a3f15fa0c742dc8223001517b63048c828b2f290444584371d850a4e1468a3e845f1a241ee861280070a4c3278e5500060d1c2cb85651b02006c703822e8b2f0a4c096444d9d623b7a224c607087e2be2149c00310fa0a4a06aceb1094a2f6c06a8fc285273954001864f068e3f7c38586ff113e248c4ad8e6f12e22d5416786e310a62c6458f860f1d6e0a5c149844d029237f20e1cec306a6070a1a3c43709260f142b1845c83870a140d940bd8b0e37d47d24003800621cc05e400390e6000a0c7c6e110b6208c42c820110a62ae42a38bc70bae11240e1818e845f34844bf41ef8016347a0e1c68908c2184a0c7c54710d612f42ed85d7045a120a02ac1b3022e3dba00dc3470e41000e09680530036000c02a8c3d0f3901560c780031caa193c7ef86ff015a1b844298ab902b6328c02a82cb059e25c47378353065601a444581c316ad01564298b1f0ca61aec02a832b1cde01a421b849308ba29042a381c3186a02dc6024055913e25c45aa8eb70ced000e72a864f092e015400182cf03de1bfc24b80551d3225c2001ce550c9e125c02a800303df16a42d28fdf0dfe38d43b08ec30d2a09c41aa85ed072506b637f892280071b8c42c87bd1caa193c0d68003031f1bfc4d940038dc621641008cf510a62c645a1849700aa1bfc74c818f12e219e400141b3862e0c5409a8d66835b125c02a8a231779006e439801a815b1c2c056401b803602f637f89f880ab00142ae401b8036014e37f895a80371b842fa8a8b0b0e3954327801b05a61bfc7d28d0f127d006e42c82011b0633d44298b191686216c58987bd163e2ae432983ff0d761bfc49189b313c6165c2cc80bd00e6014c02a81b3045e) (ReplayFast.packedGroup 6 0x12ec25e83b5016e03140c689c708c6098c65187830f0216540b38765143a074e0e9861484c7031c26d41678d061af40b38a1c831b12ac224826310c1051610e845f1462218205ed0971bfd001e003818f0006192c021800713da02f43708853157206340a284108ab31c2c4bf4145926e25a42a3856517a626a205ec0030c961924021800713d627b405e89d9028a104638588f912fd051617a804501fa22342a385650ad221ac4d48875045a09cc12086e1000a214c428885b15722d9c4118145137612ac2818449102603b42ac8124817b02f40c7c70713d102f63ac855f000a02f479240078006001c502818f194d075e25285651bfe23e40ddcfbf086e425a0c7c007008606ec00380050006010c32581d7031d098e255828901ee347429780b481bb1c74021400780860374131800301ba001c0a580430c96151c2b2855d214a165c2088a508abb39cc34383bb08232f2c333893a81bb001402180030c92157420885a300ce01a421b80bd0f5a121406e86d711f228622d1c0430aba3efa208c55d000a010c0018649095611247df84370f5a313c208841d0db242622aec0070296010c001864b0a8e15942b4886b0dc2214c55c88750b461574385895f17a624ba2aec21d146215722d0ce47093611ac32e45978e16257a2aec27304821a1c22f882517962112295c95f05a224ba22fc21d1239001e0018007140a329c00380030c96010c002870b130e23e40ebc33110d609cc57c88630c0e31220ddc8f9031f1c2c4c340078006192c3248043031e3e7429589db13ea03f4003841d0832140c37089bd10a6214442d8ab916ce208c0eb87ad1f7d001e29589db05ea01140dd8fa3137a1b84428885b16ce208c0ad84db01be136409283d102fe001a0ebc8910a8e159443589ab045a05120ddc4ab05ea0114002844903761c841988875068a10dc2a190971c9e048a0ddc2f50ad221ac43a8273048220540768123024a02940c38afd198a37b20c7c1d7031e19fc001864b0c92010c29581bb0dc221644288201156e2d9c59d81cb0cce27744df85931a1a1c9c06f855c837714ac0228503146606ec131c72106623ffa0ddc67f03da151c2b4886b045a1b8442c885b109208044118d5519ea2cec0dd847b09361b042eb845f048a098a0ebc18f0006192c32480430a5601140a581d7083a143c20c85030b2e21d42b487ac8b2f1b84428885904022cec0e5885316322d0c42d882316ce1c8417a80fd0a8e21ac11682730482082c4368a310b42165c2d1c6870e1625da2cbcab9028a165a2d0c8ad123a1c2c4bc41458b26343425e85db028a031a2cbc867123a1c2c4be41d78006192c32480430a56075c198887506860d142b48437000a1174208848501ba1b5c50c85431c9e13b20ebc1d7031e000c3258649008614ac17a8045029615a443582730dc221641008b3b0376072c723849b041611ac43686608ab3344c0c38d0e8a6f04f403f418f8006192c32480430296063c1ddc70713f9063e17a818f066221d42b48437000a117420e848501ba1b5c38c9097071230420c7c52b031e0eec28186e11f42270442c87d70e16080406f89850c2a0c360e5830c8777063c29582f5008a0014390856910d609cc37088590402185430981cb07a2082c210886d1c8e126c2358660831f14ac4ef889912360ffc1dd850f0a0626bc7d0818f0e410eee34586890cf214ac4ef82f5008a1c8446d891b07fe151c2b2886b135e33e4370800510a6214442d8ab916ce208c1dd80df1a1a2704255844901da005a1ddc123024a02dc0bf84c10bb6177c1dd85990ff114ae17a80450abe1d640c8851517361f1c2d285a91ec23922293c667130513ee28784ca849f129455841d78e42010a0ddc67f02b62a520d3c4710d6d06361a0818c8297010c001814b0c95063639082e906821594435856b03823f920a5c3410e4215a4435814383822b9a096c51505de03440c68c10817b12443d6404380063f84096804300063dd432580bd1d261b843368851156e216410089f91f4a271433f8b3b14c204160a18726817b000c02187631eea1924325814b0dc2041474980bd095621644288201156e1c1c33689f9127e25c4500867f16760b440ad872703963f7c224834d0bea2284304888b044a0a2c18f81a703522b7205eceff0cda24fc4b882d1179e214c42c8b1f04022cfc1e880bd1202030c148860d17e1052e001864b0c923a4c281866d1a2603cc2da85b9198a38d2082c1051dfe0ba4370885904022cec0e5827d1d0e0b02082c6ff140d010e09680030a56000c7ba86490c961bfc02186e1140e19fc42c885104022adc5b3815b16761c9c7cb8fdf069a041467684db02870d340a54105895611242fa85972029010e0018649049e000c7ba80430dc102860eb8f408087000c48086ff140e19fc49188e3113e3dd432483ff0c9607b4293885310b2216c42e8ab9163e21241008b1302b62cfc59d83d1037625c427d8ced152e168426b83db028624fc06182d117a6041408381af028e010c38580a10ef5050e2e782f5032214540228127024a108405b80a301b611ec25e81431fba015c40b855889f7161c27d41bb83960f442c38a070cfe0ba427d8537037612c425985f08a6f145429b41bb84fa3f7c19581bb06a60a4c5768bb08a6f0ba40c88045024e1084068847b0922)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c1450583792069309e65186710f06339c6a046c7894a1b1a177cefb05dd2a863a88aa092030044480482d851a20b2599c565184d2bb62dc8ec88c5305f43144335866a2bb251fc6a10c02030459987310b8228fa68ec6a10e8a1cc430085b10e6605f451fce3f1bc91b1e36384ca8be71d842f94649827a28fa177c2ef0c9124061448900905b1b644164c279ac2309a689c00f20b5343e7248f028c530204314477b86ba1dea449d00b112533ce0be8e0c999f0a2c6cf4bf78a922fda65dc5b71d45225e0f48896883b1aa420e468b8b661a2a653c4f31fd932160be906a982b181460a4c8385ba3d8262ec4a51d392bb613e8aec98971d5c6c045978e96165a613c5651895300636b8d7a97b70b548094bbf88e63fc25dec0851cfd21c63928fde829f05b40a74765873a21c20e9c7830f0228740e987648d070bd470843b38f020ecc3b285952101074e34181d294c73a145314bb187a237aa5c1c6d5184e12621e6c7310e6a31d434f83cc96eb14646924b6d8a2e2d7e17d86fc966f42fc40c866295f31d7c0134ac98ebe2a9a54ec75f0a2e333a14cc60d053117ce13c82110426065c75685f3072d298e43d8a62879b12ac280800902ea05e41e6854495330bb417b8fc694c740cc5318a978dfe1ec254acbd92065298e170815b15390546052815101b1294622c86d494672e14206480187b21204400490181ee2b3a0adc15b1d0a2402516c9bf1a1a277250cc52712fd27a642386c09203240443d815a9203211485848d5940e19fc50748cd810642a2456c4a50ab614242654899986623223f6c3b9134112e64f189c5140e248c471889f133e0ee41ec84810972433c40085910b2a1fb43f58b1914fe29ec5b182311a51117e005845e90f71d1c5ce486d83523002433c66b13f921160ad8c7f16da21145ec8a0e90c7145c5ba485d832e00da41ac4ab106a13aa422c15b18fe2db47ef484385da171c13e8b830dba2b3c3038c32906f12942ad8509000a132a41ac4e919e62052412c9f31e1a27e240bca170dd5205629e8ea10a8914c643585311ead204e62690ab0a7d056e001837902b627b40218f728a730d8429c47f98aca10420adc15b06f2000a3f0c36f0e711f760418013087204fc2a247c788ea11c41d6807e8e57020c04086b28d171d343d7468988ea3a920adc0430006056c34487310d16157639a825d0ab91b163538c2a8d13000c021815b0e6a1cc412e86890d171a9c6584649a18a03bc13e820282b7010c65880430c92192c001868b0cf21aa439586e110b2080436289f91c6a1854309815b03960f44062877a8e2b0ba40de82b08d171924001868b0e291eb61748f1e8d17010c32480030d161ce23bdc2dd1ea60b0238ac7390d930d842ae46c5808642b235ec27307191ade21b909e8d1b4124208468b86c21a261b18687801e002c7b5464980861924658464f93662f4c4b8464980061a9c2fac35f0e7117c639e8bf88b2f1a7c1b087368a730dc4375432786da01ec149c4b305250c9622a8544848f23d41928e8c83af2efc6ff81751f910376146819a8087010c00180dd03ae38ac04383a883af010c00180dd0e7a015a06ec04313da000c505874b03ae037412383a883af1d2c02b40dd8e6e1a44642405786e20dbc63a86ea8087037402189e910e60c9a021c0030e96075c439800300861d2c0c680dd00ae120c2dd85bd0cd6091c71a44838e962e7202bc6e110b6208c4288b6710b208044298ab90e961aec4f98917112a26b44df8a0113ba157c8638673097a0ee42318675173a161c2ed84830bad010e001874b17f2010c02b83278e0227ba0a5c6e110b208040a542478d3e30ea0a5cb6301ab19e461d40578006015c021874b17f219ac5ce85bb0b7a165a02bc0dd00061d2c5fc8c7e8087000c3a584a5031a03744f989bf0086169c2ad8a2d0a7a26646a986e110b208045b1867902961cdc1ac841080870374001874b17f228040c689bf13d212dc35d87250dc2214c0ad85f10c9e0ffc2fa835900ae0cac30e8a2714ae0e4c36286c904ee1cdc02180d50a72117202bc9f30dc2214c58c89550cea21445b3885904021ef444a891712d63ee416781b5064e091c339878300ae210c3f080210732118c34686128beb255458f874b17f228044f489830bea25ac5ce8b4105aa30ec2de88cd1e0117d616788d48be3000c3a58bf901ba06344df86e110b208044f9864513322d8c33c8c5318fd168e4898d1f11f5117e006800f102506362db818d08bd165e4028e34833714bc0cd455f906e28020c6c4ab031a347463a8e2b0d3e416222fc4ab0b6e063463a8e2b0d3e117c004455d86e238d222fc5b702f205d42a28d1d0799112617a8394883b17b403e4411894a14fc7e484d087130da462c41d78b4e2e72095c607087e04aa0e7c06517b5035606a806a831b16dc398414b86c616f439b40dda11a000a062c4b1039d010e1ac87370a5e289a003c0ed0069000e00380031e2e010c00281d7000e052c4b989f1141a26d4370885315722c7c062894101860b440c640c5829603740038a0d0086000c324864b10f6031417a8045000a3efc39080670f5a0e2420e8cba831b0a5c30684be818b28244fd856910d621d41168273048227944da86e110a62ae44b9854714b203f442d882310a22d9c42c8201000a27c447388a3124e) (ReplayFast.packedGroup 6 0x131c53186b50a7214ec7394a638c662a8c0ce8dac863315a464f886b043a0c623e0c7c100ed1d7e36e853d0a7e1d7c4164a3d944a1b6c02a84370e422d242a04a258dba28f439047c185ca310a3bac6050c062c2a3afc3a302761d563178e090c551abe238846d0c5517ce31684750c5d0496092886a831b0fdc01b862e80ef063403b85a714c60da46f842a78eb6190c5b64077831a01dc126c4fd1aed01de0c68d7500ed05461938cb0824b286c63b40db851a1f0203bc18d0dbe04940c682a70eb601dc13f832b05da0aac1a9832b144e0e440c8815080ef0d4c153818d0eaa01dc042808101b60b841268b03052603ea03bc2a7031a1d6c2f9828505c2218c58182c100ee39022f9c75b0c8617cc5b680488bd31d6c3ba45d5881e2bd229cc21f0d5e14fa10fca6b043e085457a807c854f063436f85d5024b049453185a50b520a9c29c895e8bab06342ea85a50b5209363af8d7706a60b842f483951c0e09348624999881e3b72454d069081d17560c6832719620a140c6832716be266436b84b3115239bc21e85d4915312cc80a86d71152076a4ccc28516be2bb480a813d0526151421e8e6e915314ec2ea4677879a04ec14981db00f50f36040808318f90c9e3a88a36831b266425581ef0b6e298c0c6850120be13ac1f48e4d0e761d0c19388a91c9106364cc81ef0b6e19dc3a1818d079a1bca486c3590e6919de4cc81ef0b6e298c6ca8677133207bc2db8a631b2a0c9c2558009115310746584327810628941b683270e5519de33b8cb0912b09c436644799a9e266a0f7c4791ffe266423c8a630b7216d474281ef0f1a2a6444a41ef9d0a266423c8a630b7216d425582e1112a1d742bf8ce1108607bc138835b152d07be427890d115207bc47688f50602117a44acd1306b61ac469890150c0e31223c7c89511ae245c3c7488d911a233c487878e945f00e401a84f08dab10fc85f457f85ee1d7451744e58106020409d807b04ce08a422a830a88f30d4c23c8bab050a0b844cc83211c0e1ac42558c77034233b40f58b5f049a094c18e8a57072a1d74658447993320b8458180f906a61ac470384ab09ca390c04b889b1fa610e41f785450a7a04d4742858508b2116c23c80c50afe1d7413c86430da938ae07982e71c560c82743c26f1b9b07741084d399b9a0c6a576c28b1a7113961728e4315da0b9472184e49cb7030c085449b884e109422b849a90130b944044c218a8a396c29f44e58b6a16e4272889b184139fe29e84790ad212721d0c425074238ca576c5b50b7200345764e43850a0d947214e738e42117464f4e6f86ca0d9c6894b8781e62e1a250c23f0941395628087ca9c57206c1624ced806a00dc1624319863241a254bc395071e05660ac80949333266454b8873138a26ec7158ebe952f26644dd8e8519d9266654b875d0dbe0c4c72a8a9710e638ac4cc88249b3f1d746cf49998dbe0c4c142835305c20b0c06f8e0703962a5c7158999152e39ae3ae8aa6933319041a483d913321c1c4d04e2b952e1b7c189828506a6113c33d82e10586381c3ae8775154e2a945af81eb0c8201f4075851c952f2a5c710ce85196131964ae8e2112812a5e36f8313152e1d1c33b841d1c552a5e7428a971abe1b7c18989f9140e283c1a982e11606381c06f81cb1bbe319459d4e65887a402c2a14e559af631d4715cdfd1019385e06480e901693126258843f189e312485f90571c89218604c8860863314d418c4e11a01631da406c89b1c922032706cda70451381e14282c098b70f6462d4dfd8b7a0db439a4df5896631da6f5c1830bb5366655c8c2698430a146104d958e7628da6b3c031005a00bc1a44d639c6a34961b68326883b1074146813d1c310c9e09d81db010216f463e832699ef14643238d9498fb10fc133441d8d52088c20e8607087e199233bc5bb1c5a10f43538a71201619da5f1c74f146d2d7e3038c7c854f0bb43af8d7704fa3c5416085e9054e431229cca630b4e33da189c313206e0c4c4f6805706f23dca02bc74b00ae31d41d485391acd015e3a580570e690c4e5af8be31d0a0c4c4158e851a4a342a189c75d1a4a3a145318d630b961dd41898c7e9ac7358c531431390861b5c1894d6382fa3a2a692ca630b7616f43a382ed06be34bc69290c497c7257c67b8a6312be2f8c4b685bb0b7a1d1c73588f50e661aa44b58e851e852f8e6b18d210c862f8a6b1c5bb0b7a35ec47a4d29851203ea692c25b0e652d7e0928d24953b0b8c7a447cb85ee191c37e46c98c862d7a092cd290d92169c092898b1d0a21c2092c6c91c2e0492093c7510e31049669486c90b4e342a06dc75f153a064417c85170df6190c0198127024a03ac72480db04e20d6c3e545f385ee17cc0ff4be38eba0bdc13c86d30b9605f45f146c99a52358c3648e8510551b263648e851a171c1468546c98b7a16ec6b186c9130a3a343a383610e661aa474289830cd22622364c5bd0b763a143a387051c6a1b2439986a918fd358e4398d6313122f642dd85bd1af63a3237dc2f90a321bea6b1c28f1b32358a6cfc641154d358e3ae8d629b3316ec2de8d819af60b841af90c49af70d846bd48a98016003c4544d7b8e86359e34f8732909f002c007800d109d22a600688a895e3191c5784d638eea34826b0c7051415307e28a8497183d34a65318d25930e)) (q (ReplayFast.packedGroup 6 0x1b0e19b8a6506d20a1435587911019066e0c68523175906360c38c60822302c425285bb0b7a169c0c686970d863acc396819b1bfe132c291828503d204420cdceb10ac609ac24c86ce831b063465887411bb106361ac85bb0b7a079475885630a5e066c18586d9051a0854332818c8f5f1994803475f902a110c61080671c9d14ce2dd85bd0a651bce2b18b95000a1d52376c69719611b0e3ff8eb28d6b0a1c7c543259cae02bc1928c0487f70fec24d46af894a323a332c5bb0b7a003a29bc4a50b761a9c21e8c2b0a8a181c29b4649800a1be2305c5bb0b7a344a2f9cbf91ed914e628687ca887312948108dfe81631d1c05885bb173902c621c80b10db214e43a3800b06c21ccc7048e5c887314e43a384a50c1616ec6ea873108e2395a058c7470a7202c42f98e37001a16ec71c40b1894a1d1c29c84390dba02c432485f397f217cc65846499c6e002c2dd8afa887314e4252860b0b7601fc21c8dd51cad182e6c985390e8e21ec1af82e10b6e1ccc5db90528be714e43a38c751b0117561af82e1195516a63a38aa68a731d1c2de87ae8a670fdc3aa451383c20b9479044e38d5e0e8c3aa445f9dee23221fec6a50cc905562a2853d02aa1f72193c04b064e16f46ea4327809601dc19386350e8622c463a86971d650fc600a800d07ee1ab464342f385e623020f2c605051600347e886ad03c9024e356807d07ce024a19bc36b1cf10c3e35583f10c55012e03b8775009507260f48630809701dc02586011c41012e0258077061e18d43ae81c90b5216e463b86db164e1bd460182f907023b0c59a851c839301dc18786350eba012c18287550392172c2718ccc83930c143af800d03910c3e0258327027605f418781db0d8631da193c077061e3a140818c231a250c3e5d58cb0860b11cc23b862a84cb383418e41c98b52291400586b482a3094c12b862c809701dc025815103920c9c30086050c061b5c13282190c15072603b81510c020c120a8c04b00ee07240a882658c6a1d6c34c8db882a301dc02581c902a21a8c61541c9809601dc0e486350eb60c3c19b801504ca003409d8c2109561bcc28983f712290cde03b81c90c6a1bb463b430f8eb618d43478ce91cee26642ea84ab0de6144c1fb41c983920c160a8804a839301dc02581c9064e318c33b85388393012c19381c9096240620e4c07700960c9c0e483050206002a182c21f0d4a344a10fc905110507261e68b8b00f5012e03b81c917c6012c36b86050c0220b409e8a6b0432151402e8085085e087a10cc13d061e29aa025c077039218d410c804b03ce17ca10cc077039218d4376804b0d321abc315854507e214da025c1c9009601dc31a8367066d072603b81c9010a086436b86030c0a180403f813d14d6151422a8bab00ba087e2c2822902c2247210cc1c9043e086403b8cb1087a1a8c53842198096087c03b828b0dba07241928219060a14cc390421984321502192c47108da305210cc28b0ad221ac64f82190635087e70881c980ee072436b860108be087c09e830f864a2c220e4c04b18c6012c03b835706aa0cdc81d830f07fa12c425984ab00f607221fec0770c760c3c0258649027604f41888a3107f9192603b863b061e012c2a2853f08aa10fc2c28e3f02be192403d83fd945e0ff2376c4b109661ad219bc7551036299c316430f80ee0cdc025807718c637d41878c770db612c401a8037146e1bb4162430f8d6a12c436e830f0a8a31541d187c080971f1c025482d8c061814305c60b1b351f1e03b87758c6a39aa3afc2710d361b3235ac037007218ba263c3f11441117e3ba8076879f1d4c57941c9896201dc7fc80391106117c82683fc824b1d4c6ec404b80ee012c25581c9079e0a4c72281250d6a308c26346b580ee012c25583cf0526049472281c90d6a131e6e3805d098e3cd41d684550b0a21a456982288d6b0a4c25586770206127e007800d145d0f3e03b804b039212ac2b48c9f093e0fd427484f10a022b0c09283ce893f15a42558d070c022c2409241c9895629ac63b81258c061814517404b80ee072402586d90c06181403f813d052629ac6d3886a80970724042808300ee012c31d83eb172e11ac35a812505261d7c00a8041093e3a9a3afd00b1c8a224a092c1250d6b072403b80850106012c31d8b970d460fac5358a250ebd012e0e480770096308c65883cf80ee308c04280830ad221ac1e78a1b0dba0a2c146882d0f8e0fc40578e7e80970724512804b00ee072435a8cb0944b021404184b1015e14f2025c1c900962894233846d1ce528960e48a6b00ee1ad43afc82d0ebe01fa3b7c9b5134225cc4ae894100c227c23afc1e7182a189416084710edd1ad653586a3189a17b403f41c980ee0724149877503920a4c03b875f144a18ec53187c107ce20b426386dd03ca14cc70986b494c70a4c33b8103001e003401c845e944b0724658829300ee19dc081800f07f91f06317862b04b61ad23afc1c919620a4c03b8677189a0ff431d845f007214e62f686a50019117e7988aa287fb0fdc55186a5214d0ce66df845e839301dc0e483378c02087c2b48b090ee9087e03b8a6b0ee9072609287c100ee29ac51e83fd0c761d7c36d84b1098e079435a821f18020c5419c83370391079631681e5033a36b475943fd80ee28f453583fd144a1b6c25883f70096) (ReplayFast.packedGroup 6 0x28144f6816d002e02c400489f713da02fc041899d140a27842408101015e1294626832320ee270c0d583d912de06cc33c8b630cda20cc41c8a0b163e1fcc7008721080a02dc18f8298836702bc0808c4d094a10ba0b6c5651ee102fe058800913da28141f88101015e0a747b84009820202bc00480bf0d22167a05fc4a5015e00242ad8101189a2b5c05f813900f6171c0808009094a02bc2ad8a290a7a10dc13d8ad7017e05b42fb850b189a360a05fc101001212942ad80bf066602ba05fc009015e156c2528a29083a1a1c05f415599f21294042843d02aa01fc3308779019e20641154009815e002434881010e720dc4004827f001206cc00b80b1008602bc0808691066e158c24c874b0d950cde2528333989a41dc208432582ea1ce213fc74b18e906ce0578101071102fe08080af089a10740cd83371ac5002619280bf036609fc19980af0202005c2528835001238ec5148afd1c5a159c26287f106ee0dec155427f817e06cc19283f904fe1a1c199c101015e12942fa827d1a762f5c7e7807b0caa04e42a2427f816202bc08080bf002e09fc4fc86e110b210cc33c85f484ff12942b28c4d20ee06aa0d9c0bf064a02bc080844d066601a413f81b306da20340cdc6a7087a29c429b40bf864a04040578017094a0fc41fe819b106a13e420b86790d4e002429086e110a6216458f8849040242b405f4323989a14fc1e5817312490a7e2528cd6817f058c4b8889f1246238c4f1899f140e262449f82d1064627bc039c4811fba02fc7aa866f0c2609143c083d700e5066e1f883fd082e19e414f86e110b210cc0cd86e110b20804382843888872d8c4dc44398cf22d8c4bc44338402267c5b189c4885f14f435b853e87f304040578017094a28a421e81550ac60fe424e8c12882f04042fa43fd820202bc2528565053a34ec40943f1864a0404057844d066e0d641968677111614dc40643479a4a203219bc56514550c9608080af061f1aa43f0429d894a15943fc8c4d20ed075e02181d6820302c408080af075210744c38ecb1ac10406057908d0201066e3828974820316dc14f86e110a22d9c2de85bb0b0e04044278bcd1e09040612185b70b4e0a7c0cd8587020211e42c385b70b4e0a7c057829d0336090c08087050dc221445b38bcd12f10406370885b104621641008b8511c6278c4cf89c5140e2d8c1ec89191a7a1204340840b0bba05940808c68853f005c4fa819b068d0a762de85bb0297107440640af82960c1c05785630aca0a7400b814b02b63ac414f8cb084eb09d40e08212853f1d2c13b8b82853b02c400b814b015e3ac42b18f7d06b2010c3a582770e6e1a74665421582762032057c0af0296120a057c4a5029614f418780170296129429e853f053a066c05784110e560852057c35914d604d409d80af1b960a2c006842f053d0c3e3e785f4853b052c0cd85971961052e0e485f101623ec40e480170162010c2db85bd0b76075c6f68f050296213a0ebc69f0e962252088caaf0819005e00b81110b6e0952088c01703921a5c5558371002e16dc14e81c90d2e2aac0eb8563022212941928d0f09320c3c73a43258b6e02141fa8f1906490c3e2b1830f0c06186c2218cba861f2aac40d85670b6e129431983f318421fc46db41d783920a7400b8697155616dc252853d1aa6075a14ec0170b6e1b0a088c5b7094a2c7456b8ca7015605cc1fa83f3037200e43af8fd11555005e00b811104a909ae1b8881a84ab1a8479f860118563b5410fc3631bc9044600b86a10c0216ec06e821f04aa044429942558d42180412a843f07ee099e3e18df884ab18041fe877104aa030210fc5bb0b7a0fc400b86010d420374058826707ee004c10f426790221d5200bc01700b6072210ac1d70e71079639f8bf8839332c40cdc74117f104463018e60802f005c2f885bb0b7a0fc43d780998e9624c200bcf7d022216ec2de83f10132180c0e485bd0b763acc00580170336217a0e4c5bb0132180c1fb81110d5a072204cc1110b7a16ec04c84a50a661d54271839b212e380465841119efa16ec2de83f1022207920cdc5bb0b7a1ca42f941118b7616f41f885a7013202c40888603000a1b1c03e87fb1bfd044665886ad01322ccc69a84a5177e0e6c1d190971c01026604c86010d42107406e8c2b1e7e0db46f240dd8b7616f46f240998d86026408884a50b7616f41f8819b1d6215942968215200e0dac06e807c842b1a5c3018c850cca0854135825f000a188c1d6419b8b7a16ec1f88111053a066c803874b1009066e252860318ed044604c80050132044419b84a50336156c56b853d14d604ec05782671961066e04c80b10ca2066c7be8111066e0264252853f14d604ec1338a650d560fc4802426784ce1b7430c8f7b0e71099e14587d88337044419b80b1094a004c00a8603098e099c007843306da04ec1328c9504fe3b0c139819a8223026400285bd0b760fc408881e58cca405a088c0b10b7a16ec1f885a7094a0dac08881e500fa04f421c87fb0995079605885a7094a0dac08880990ca21ab4639860320fa0e8c2a1813508ba3b0c136841700d5044675885630a5e08541854099894a044404c833720ee354c1878266813304442dd85bd19d6079481187550c061bcc04c807d1d661ca438c906e82230444361472d84ea1b3a187c603061d))) (q (q (ReplayFast.packedGroup 6 0x7240e58c4482731a7465840a780aa12ac0638099014e04e41bc8d2502da03e449283d106e22aac3488679039d05b604c80c7036204e602a8099018e12ac05381390e6a2aac0b6874b0d6505b602f8054827312ac0bc817502722492053c00b093d017602a8099018e12ac10c816d15560024053813b184214fc00a805d09c905b61b68fd1001e28ba053ce490372249202ac1ab00aa029c1898c230356015404c80a70626031c0d840a780aa06ac05880a71c5a05b436b86c482db10f4353800914520174744415b85be03bc0c3812119562f5428d40a7816201540d58009018e02640d8835f18b21ce433c85210f52056c41587050dc221641008e3513de029c25c861507a2072c0ca877b1ea60f840b641b19e7e1a84300821e832b313460b80c481b706c437583cd06da036c0ca40558356031c04c805503af0da47168677101901560d580c7013201520d8c6a70361036e09d81db03ae01ec32b80da80ab0da41428e2d022e0154406886b086e04ec2a041d7863228f20d8c43d14e2402c41f821d0cc106ae0d5837900ae35fa0d5c37918fe06ac04c8b9d0e960d7c39c872b06f20a4c0d881cb0cf207263708859040218546e141b1850a0d7c7128db083570de402dc09900b632c20cfcdfd102d04061ee8100832b0db439c414b806200b426e88c28203164426c40ff806200b407acbfd1185031e04c859701320de41878cb08163026462f409b9c8e380a04cc5bd0b7602641bc8e35101a1c1474640998162026400480770c021aa42dd85b703d234d4316863b0daa0fda04cc0b10d5216dc1bc8c3b1da202c4080841d0b6e026418982430b0e052c04d86e10aaa214c428885b15722d9c4118705097a136426d8d690f3a176c4c08d1907ba059407f87928137161c05880090b6e0de404c841d062604040a586a91876090c503892313f2227c47189890dc2214c428885b15722c7c5b3882309b2136c1e883dd07b6037c07a8b41198a026c4b8895b1a860b3c67280c70aa606c41d982ff0329031e44f864f018d052e1bc841d1516278a080c00906f226cc52a80b101321aa4080409981620de420e821501320de42db8ed102961b8204dc6e110a22d9c04d8d1900fa0a441d780c482db147c0238e32829702c44288b670c021aa42c384d907a2099a058c009016201dc3a38930816316dc0b6814b062602c40eb8d7e829705b40eb85b7029626fc4e083791e71052e0b681d702da00241b082430b0e067c1bc814b13fa1c04503414b8296235c4ee89f30abe1b84429885110b62ae45b38823097a136c26c85db01fe0f740b28ef082971b8442c885104022d9c26d814b0cd23fea0a5c0df0cd2052c4fc40b18e820d8419880b10e3d067e00489ad135e0de45ee416d943e0264658415588261b3a0a5ca350396189a058c86b0a5e28e2004c0b1211a002209fc48d0d9502c60588483001104e613d8544826308a46d240438c6e010a058c5bd0b7600242f88f4b00121a7c058809902031d2c13880430d9903d61b781e3050e0b22049c8f31ae223ba004c0930b4e002456b850701ea02946be40f58392024c2d381e5094a156c5148c4d0356344c03d84a51a760722049c1c90012129404983c5027e040412a814b0506033c13f816d02b6091c0aa8083027204c429f8e17016a130c07a83fb033e011a0aac00b186e1a9c0aa8eb0848f0724080830e8357020485b4101827e16ec2de829d0022033c080800a827f091c0a581c9094a04fc0d585f4827f091c09f416d883a05b212ac2550391091e0e485bb029616f4005841d01260ebc0588ecb1eea20ac14480dd048e1c144f742479112091c5aa81b51c95091e6f3895a833739444c4414b83920a7412384a50336052a123c00901260f040e484a5048e0a7a098c13119290a7e765800901260f0485c81c8853b0724049800907823b2c2de85bb216e182a0cfc0cf1f79029e30989f88127067c0e48093094a029c09f81ab8d4e002c09c85450caa34fa0cfc0930be905b60cd8d250015029e05384a50392024c0b6814b0162095409f8565033e06ac33c81cf07a20314123cd3b00f5073e0e786e1042b410c50541cf90b2080430985208357029c2b28093027e05b425281c90296067c75887852121067e0068e35001e0ce20b6c1c90126029c09f856503360d1a0a5c083087a395a09fc30f0391029e04981c9094a28a4626853f014e073c6ae813f042a10442e3807a827f020420e813e814f024c0d5800881273b2c049852d1d62072464b860a8127052c76585b7039200242528093014e07140e78d5d1bfe425c21f84371c8e02fc03585bd0b76072400480b1002e416c03e82170c120a045a840dd83ba3112053c14b1d9616f42dd800901621294265850f014e0ea471a88f511da091c0b640a783921aa42db8093029612946ff9097017e391c21f80090996143c05885bd0b76005c85a80a701460dbc7a640938392180435080dd029607243508601001202c425284cb1bfe297484b80a7087e01f4049819f11c9052e2de85bb0296072214cc283055509fe2b2801a84f711b41d18c2084571cac19241b385ea30e20d5c4a509f60a7a0b6c2d1151904061b78efb20a902fe1d18c70812718fc0ef80930c0a18b2057c3e70759005e325804708450026058800900ae02c4004801703ca3dd200bc0b10012) (ReplayFast.packedGroup 6 0x1b84429821f1572075c65040a185ea011413c84931c16108c1df8036807300d417a804502462e6c07481b3016e034c064817f030e050c0e781e30142091c01c8255018e00240f78003033d095601c81e3006a06cc0c3804505ea048c069863f03be003c71940c7818e067e58084250936115c13a806a818f191432380c6807300d40d9804505ea048c06481e3030e02840cf8038848f13bc1f286f083c7073c01a8b7d04d6050c02282f5006a048c06480d3016e03a45cd8247001207bc001825504f609cc035848503c610a213dc26b006a01145cd82f50246034c00481ef0006032407482110d06065c01b81c120160f8c1d0845100d509ae07480450c7e0fac213848500d6099e0e082730d05091e4048143006a06cc0bf804505ea048c06480d3016e2e6c12380c704ab0bd40228279091a08443418427032e0f8c01b42478c8a031e0638d5f04861b844298851043e2ae45b381d71346269426b8018848726c44e989c3149a075c2c48b8c839f050c01a804505ea048c06980b7039e324423984690c8a191c0f18420843f214c42d8ab91046075c2ed8bf3136508664ea82159396081e33689d0839f011417a80350366061c0508b9b0356067c0e740a1837a028400641cf808a0bd401a8123019200dc6d741ab8b8a00242e54143808a0bd401a81230192034c07481b90fce06cc0c3814307c6067e662800e8287011417a80350246032406980e903721f9c1a0819f028601aa0cfc3bf084203b622c8720806b03cc01a40e985ea03440c58c10806b067c3238645006a0bd402280ef01d609f410a8219016e034408681cf01d203b40d581e3875e1ea41488f7481db122c2488e4906b603b20d5c04505ea00d40cf80eb04fa085410c80d1021a073c323864501be10841e881aa839f0d040dc8a7d18660704103806b071a0efc78a83e3186103a610c810d01a202dc13e821501d603a40cf86470006191401a80df05ea01140f181cf06be11ec04b8fd305de03b41df83e30841086613e821501d2067c32380030c8a00d406f82f5008a30445ed817f0322031a10ac03505ea034c75784cf0f5a116c0e240c79abe031c4d189b1134a056e08f84d2818f357c06389d3138629342c48bd109a5031e370885116ce031c0ad8baf0dc2216c411885116ce214c55c8bfd09a60f444ea8bf31c1e293c2ef41e39eea3b4464c87d68007002400141cf9abe073c370885310a22ae45b381d71346134c4d241d783ae12f20e7c9b113a6270c269882917ed06e60de828106823e020cfc0ef006a0bd402281cf0372078c72483e301d6067a0f1c2f5008a08520e7c03505ea011406480d1021a078c61981cf084a0f8c724821584da37320f1c015033d073e61983bf067e01ac13981ce81d300d417a80450c7e077c0748e4907d606e421380d308d60e8459c40e98c7e0bd40228e63006a03a40bc818700f630441f380d1084e109422b80ed867e1af4035403585ea011428c85150a0600d431f8e63042a020c10c834106560cfc0f180ec842b011417a80350c7e077c0898e4907d6085419f821f056207e431786d90f59087e31f8bba842b00d431f804503c608520efc1df04da0842076c0df01d201ec77c83e708a2108c258849301d9086608980350c7e0bd40228e63022a0ac40e48e4901d205e403d8ef9071a0f9c0fc862e842b0fac0f2c4850845078e01a863f05ea011473183bf1a8d056e4e889df09a62702063c9cb13b2134c4dd4035806a0bd428c85150226143c2818115008a078c10a874103ca0ac4004835f071a081c13680c717e63fdc10c815b1c91086637087a91962214c77e8ab908d211cc3b384ba818f282c4d989c513c6275437085490b12031a10ac35f072107963a58ade83c700d400482f5022a140c28a851901be0d0419581e301da09e43a58b9f1c1609ac5ad41e380121914076cfa910a22d9c85689c513c6134c4ea403581be146428a81130a0600d45ed81e2806b045417a804504f2191434181cf067e06f428181130a2a146406f80eb006a07941df80ed03c507960898bda81db0114322849301da108a0f1ced11abe3dd4370885116ce136c6ef8d0d0efe3e820ebcbf30a9227520e7c211057e0e320e4c085010209b4108881b071906e617a80451822109c212818b08ae06c619f8f0900d503b617a8045036203b41f483e501e200d45c48e4883630bd402281b1042209f41f080eb03ba39241f1819e83630f4406f81b907162dd40d841b981be30640d8c27d04f20bd45cc81ab9eea2ff4768419f806a06560de81d9041d05d63518cb082db03a4087c18717a9036e51d81e11c4502e616880b8818f214c428885b15722d9c41184bb0032175c1d78bb081630bb464540a786822b6204cc6d9203d01762b2856f12f616344be405b821e13ba02bc9b50fda27c2004c0090b4e0c1a00bc1870891002600b8099001201dc02b80c7184606c202bc0170162002402d807680ab18f460c4017802e02c45059043002e031c04c8a6500aa282c0eb89ff00ae1a7481840578132031c00b805503ae015c02e405581b601547f1405d81322994063805d0d65015639e819e802f005c04c8055014e1a241af8aaa802f002405880a700aa12ac063809903ae0da45328d9d0d3a11c423a846b0a7a151449284e9026a03cc2c2852508b6299433c8285002e)) (q (ReplayFast.packedGroup 6 0x18e413c82dd006e0d740e480491d5a063200ec1090216027400e41af8d261a54005414d979e214c58f80c30ce20a4406182d1035e183405c829b029a36f21fbc65f08e2198a1f8c6a3185d0f8e25784ad00f50f7616e8b0287af0d9470d43cd85f22b1a1d9c54913ad0ea63a98af0874f284c77243a18cda272a10fc21f13950e2e2e0800a87130c9c5d5857a819b033403d4385899613341e28d2d1d860c5a1bccc4d14d601ea1bac66d1f3e185a1b8c0eb0585055e0ab809486df12c456d4361844a37ba1a3c36306c2002a19ccf130cba040c218800a860b0c143aa43378db62382199c6a30d4a002a192c3570015083679a8633041a206a174c4b3096201ea106c17d074d072631c8279041901f678a8f0a80f701ec03e407f85d2322c19f81c880fb01fc03e800a8647015c7ca431985f2141437e43138c6a32ba187c69b0d32002a17fc75910ea0e42177c6011b1d0afe69b8e3103550ade16c8320838b3ac40e240bd9d6202f2150c2f516090a7e1b8800a853b0bb45634297852e1c9a14cc75315c10a5e384867f13a1012e2b2804a8467324424d41498a922fac5a78a52801f1d1c71b8e3b07560952006cadd11120a5c0a482331af1002e007800b001a0a6414e87f685330a6485e429d9c92226c1a986268533003c006800b001232d4388880d0fed0a4e13c864510a909fe13c8761163509ee1af82c684eb190c56a426b8c6a33a2133c50d021d0956724800f001a226c00582e116060b1c3fb835f2179091e1ec8e83167d077e4da8555141d015602a81df0e1227c20efc54916de091c1dc81df0976250455c858d1a01091e67f87091341077e2a483b9090212ec4018ab9170a207467881df12b9090e31e827d165a3c8c289421f8cda27520b0c1610c0e116c1ce82b700d50846095886083f700244e8908d139d07e64838009124d07be2848d7c83cb18d454f40a39192028c22f41e39396275433589ce82bf36344cf40d981b2057c39141df8b1a2faa0e7c985167e26020dcc753037107267fa806a837313dc81241b18946133c5d680a3002629d485d84ec83170314616878482eb1c74796416d8ea2218a0a1c02313ad04660f08a9a821f1d7458841058a9a37aa076cbf313aa278c2a489b280b31d4402c40e98c7a1bd2063c703140d02863848a08813721b425f403982f606aa01bc211041e09cc0e3403585ea011401a818b006e18fc0ef8e6301d201ac01c82791eba1a0c04d889b030e047406480a107ce217204dc4930d321b3a01cc0390a1e031c0748035006e011417a863f03be14540768283019205b40058bd507d6026c0828211021e0cac68481190cc232c208cc045006e18fc17a81df01da03240b6800b018e05d2087c2f501da032414c4105870a0aaa076c0c7006e0bd4022863f1cc603b41f3901481db031c0c580e900d600dc17a80450c7e398c0ef8035202a073c08780390232062c074806b008a00dc31f850f0a2a026c06382f503be146430181cf0c5e03b415281f9071a0e5c1b1876281db031c074803705ea011431f8e6316ae3a3c65840c7831603a4035803705ea011431f8e6303be031c07680c90fce0f9c1df842281d300dc31f8266806f062c01c850f006a00dc1a080e9083210540828c3500d504161a082f5020a2e6438a82830fce046c22a8720820b03241a0810482371b6436d83ac820b29f40fd8aca81d300dc1a0818b0072143c01a82f5008a03a4139826d00d603b406481b90fce073c13e811b03f20d7416340ed868200d417a804517322f5438a8283030e073c3f340e9806e2f6c0c58683038201ac17a8045042200dc1a080390192046442e81c90286073a063c34101d900de17a80c7016e00dc1418105055500de01a82f5018e02dc5ea817f0072143c28c85030a2a00dc32280031abe3dd4370885b104603a44d989c513aa15245bc40e997e6176c5a08c98806f00d417a80c7016e2f540c3818b0362011407481bd006e084413c826d039e228403f8686839f0efc0f1800e806f00d417a80c7016e2f540c3818b0362011401b83bf039e206c0f1c3e303c9073e01a8ae4820b031c05b803505ea2f541ba8ae481d300d417a8bd505620e1434140c7806a011417a80c702fe047406480390a1e1464281851501d20f440e781e30f523dd46af86e10a42214c42c88511572080455b8b67097a0a842aa85d1141e23546ef81051675078e0c582f504f2191470580a10d06005442e41cf806a2d02074c0c7007200d45a085030a1e145428c82f5039e072c07482791c1503a63d48f751da2357c370885310a22ae45b384bd0ba21362063c0390a06143c28a8519006a0bd407483d1018e09e470581cb1682073e0e789c303ae26f20e7c1cf1362282c4f08f8f0aaa2da20e7c1cf1356075e43286e0839f1b8442988591572080425e86172185031e06380090f523dd47688d5f0dc2214c4288ab916ce12f426c85551f49050e0fc819e81d300e40e781190192062c281850f0a2a146401a82f5008a03a40a182110d06065c5a082a501421d8c60741cf806a0bd45ea8ae504fa0dd4155418b806a0bd4068818b17a9067e1ae818c828703a41308279018e00243d48f751abe1b84290885310b20a4455c8849075e12f421182a10aaa11ec46a86c081d3191400180c681430bd40228275014201aa063cd5f0486) (q (ReplayFast.packedGroup 6 0x129c12140cf850e050203dc0cf00f504ce099807a826f04dc03d40f781ee01ea065c0cb00f50326064807a827b04f403d40b3816601ea054c0a900f5090e254807a814b029403d4141851201ea009c01302810046008814081f7004407d40418486010417d44158e9a0fe671b83f886c727544f18589138909563a38e370e621cd4353836304a9104e3a287350e661aa410741df83be2792208cd3f1a7601ea202c1db1e3629c20c6c28b03190ff636c82c503422b3a068c0d117b50f360698bda8767037c3eb40c79336031c50289f50b9e1354370885116ce008c4e880091f422f32063c3b313ea031c4cd83fd135e01dc4e883cd0a0a145c4e089df0a92162452389ea879b0f3450387031d2600244e843fd8a220b9c6c98ac71d250be606982b8853f41a475840c7818e27440048a090e160a7c74940c78a320be456380c687670ecc74983b314122eac85243b38e8e0ecc50382f9143e376c1af87330c421aac79e90c487671d1c4f5835f0182219a106c2e701e6083436d8b7b07c50836173850519b228541fa83b302fa083436c8e2a87671ac41d9420d8a0a28541fa8cd902fa38ac5338287051208321d9cf3509ce1892050c0a113a1071e0e3806917050bee31e82e510961ad40248877177208ec0e3412583c218c2025c2fb00123e647ff804b02490e064b5870712e50bee1848bab069503a617d80e886eb0db4005434b98de09c61388a0081570a141b4890d0e6611dc39586b31d52095c6d2831d067602ac0a0404185ee010215ec6851fb90a7e5d5898480830f8c02084e11c2905262c6814884e31c344ea425b8d4e1aa4005423d876626d208ac601018231e40be8dfb035503663a788a51756036414f89a50e2225da06cc74f0e361c6406c857310e9036611e86410e9e045467082bd0c8612dc1708635120203643b7829f1756327208ac29f096e0d2c3a78aa5047a190428e825b04e204541ba874f05c20fec14f8bab072221d453b8eeb061109c612d82e1096e0a7c11e86350c861d3c38c828306ea1164655827118390dd625b829f0e9e1c6c38c828306e617ba12dc74f154a08f432084b70a3a0a7c31a82e10c862eac12d80ef0d260c2212dc25d04b60fec08a82c681df002c077835d19550af611e86350c861d3c15e8d7b10f630ec07585d50d3a00e21b8c17b1dcd0d2e03480650afa312a06ccbdb04fa03643f2429f847a18d43a78bf900ed021e50880871ba20a7a05ac0b500f5021e043820f17890ce6632897286133b5c4c18711139d08f63a787190e3621d43a786f50702294211ac74718a5056e14f8734829f09f46d780f307c2225a075cdd107f1014e029894d01d61c444a240eb81d6253c1a982cb12860b4449582850642252c029894d1dd2037c0ad405381d6250c168892b059600246908945050a0d4c1b880eb001234844a28353029e014c11a823c80a703ac004895d1a422514198805285ff1b3c1c386ca829f03ac0048d21128a053c18482ff12b50c263ab8a22829f03ac4a182d112560b2c184814f001234844a282851ab6256c19888b5027a08f408b886b046908f6004895d0e0e255211ac88b025636d20aec6e116522d4a0a7c30912ae253c4a6814f01e60c843588f511dd21b6c143888f128a348402f8cab04b61f8439985870e82256c2a58c3f128e0f94524414f92ae053c14289451a4205746ac895a82bb0c243a08c5f0e6611dc0d581870479053e4a7894d12960c240ae881f0e06256c11a8d21128a0cc40a742358e82317c1f0819384de1cca0a7c94d0b12255c45a819302fe053c2ed8b53016602942a38549128e2ac44a4415d96d6330c26940eb92860b2c168815d0eb2256c3b089570e9a25743858945061224ac142819103260cb4761832f07c23ba416080eb046a0504787840f050a0b040e5832112960ce424385a50dc217dc1bc88590a2a079c100895306ea254219cc28516be421a11ac31d033a094c0f582650c020ce20c9c285071a064c11a831483270a140c982c082bb24ac0c8815d061208f61ca8391061208f46f9819306961ccc4ae434b86121c2c703894486130d7c1a9895d0e1625120aec92b03220fec0ae834b0a163a7c13b839506ba002c24783090bf90d2e495819102ba0d2c4ad83fd00d201942c1800905fd0ff61a5895b081e1c0c4a6434b87fa15d217fc6ff12b905760c883fb05fe1014005835d01de0e441ca823d08221454019811d02ba3ba41a54411832217fc77744058322123c2fd85a50b623a5a17fc19107f60bfc005848f0bf616942d8894d0e1225721fec3431cd10bfe0c8835d17660bfa1fdc2711ebd0fe61078b9c872f0d7c62f868b0e6616c4128800a85d706443ab82eb06820e5c13b829b8aea0a6a1d5ce3b1c6e0eac00542a58b122b4206cc2a501b10f9e0be81aa85071c64669871a85030a04141807a85370d046e2420f8b62083a146c7350e661cac137c4770355083e2d9800a831b0a3403d4155831a341414d82dd03c218e451d8ee502f2388c7888ef90c0a18c407b80eb02aa119c024872d038e083a0aac1e10c7218c475a800b04de0554743429b831a34140f0863905ae2cb478581791c463c4477c863101d63d7403e83eb009106360f086390c06063416b827d1c463c2a0c6c63903c2180c31783e70c5a0c3c00a818c83930b8c79d418d83c2) (ReplayFast.packedGroup 6 0x842093c029004e049c173875d03610b9e4da89c713422794504848105ce3f82189c4d717b10b9e74284c68363271c4d089e501b2283c19187fd16ce0c4c0a1c9fb00ee050a093ccc10a22049a014c1b10a0a12e44da84a319820834173882701e633641fe847307960e743ae80151ea200a478b44b9896e12e427080771d2d138610681b08973412c0d8c9a1004e27944ae8941036226d425c80d91d0a282411e848113e2015c5298abb19e112e60d880570362009c0ef8a0f136a25744d08941007a36cc3d284e1097225ca270c2e1059a030c08380df16061c1401d44b98362283c25c80770966079478b41b189ee05d65528127a0521d4c7f0407589ee2ea40d84027839a01d40938a090eb6009c431876e80eb049c50480750eb62c8a03ac9b5024e282406c8a0f004e26844ae84fd0a2e271c4a0817513f601dc4eb854f00ea25cc16d8c4713e2015c0d4807880eb282406c8a0f07b201d20bac0270a2e049c50481e50edd049e0ba89f080eb153c17082cd157e2f4c01d87fd16062d9c03a40a985b609f409380a8804f009c3ad8a0913e21d447964027804e190438e8fe089bb197c331847108810d9e18a836586ce0d9400544d7864e3a5a263c9d719aa27c2261c07b055512fe1768de881372c6455c809b0c1d0f5e28488370df10de61bc856303850de61428b5f094a31dc69d8379027a0f5c2a188f1001633cc5fd44b98e263a5a259c60118a112be347865e895b12b469c853f0a8611bc00544ad827629b2226c74d089912ae5b08326895309f46e9449f8b12221c2694375841e0dd20eec41903b912760598be688271ccc398836b041d0cde3988dcf041d09c61388bc281531b74464833701522c54566427186be104c1fa8413001209c43a285e10e691136763844c893718f459c44998c0603da1a4c9c713f634bc57f81cb01be0d2224bc69d06eb0dd439a40e38b3a038c26d448f808a065424b8515183e10a41cd80c91a8e048a244c4f7156906c655a81b0871716fc1c54485827a02d2233c749100a083c39841258c72049222cc5b90b6a002a1fac71306950f9e3b0830f1b720c3c44a800a87a70b8c07983a71dca0fcc0674373867e0dcc244434b9f3200241a543a380963ec21cec35b06ba002a19ec27d1b4106fe3ae81e504fa01a419e827715ce303c0df8157159e073405142bf841e1cda09fc637027d0a863a5869718a5093612681730021093684e81730025066e27983f509d102f60c88761054100ee23c803b1055021e3a883d280770b840438ddd0075010631d8c0c807700ec126808700760834020897512fe066c4c5897d073a251201dc19b131625d423c8985057e25dc05e8979007625f42c98beb103e2e8422c84ba833711e44c280870336347450c419b88f226140cd8479130a021c39d8a19022b28fc08a439d88f2261415f8977017a021c1dc84810976200c55c8b85103a33c4377892f041a25e2182c46f07cd0afe769808703361dd44c242b585b609f41608a8902f239ea093c2db04fa079c1608a8902f203ea05ec087024e25dc05e8509150e26140cd812712ee2a8405ec12712ee0afc4c2808712fa03644c4854b12f607942a380bd057e261406c898908ce021a05ec4a50c6a1b74067830500ca02f41ce83a309960ad43ae8cc6860b1294869839d1bfe132c2888d72817b129469b80bd0a7a0e6c18242bf857e2624208c75319490afe093897712fa152c4bd854705c20afc27b864914b50afe093897712fa152c4bd84a50a8e021c33489830c021044626843f057d049e25b81270b9e1524242909a8503313414086dc824f021c247897f0c6a26144be85470cda049c4c4448f959225f2201c75b08050a962a482a4891b20a4011448b98da121e33c8b44810f11e404344859d0a25ea043ce5313123b4c03b8087090732744c54087890625fc04389890cda261432085a8810f25fc06c89850a4e120c043897d0e76029c4af800f1c6e25e4242846d125d12164bb807712f6152439d8bd30ffa2d9c170835f15e2134c06f8caa810f0fe4043448380ee25ec4bf898112ea11e44c28e53131225dc333898307f225f4241800f12f1120e2a4880088f30364127446d8ea632ca235c975004625e2233c97f0c023f32228c19105be0e52043d00f0e7e021a01dc24f00760c262288308849f262454a8009150100ee01d83f9131500ee01d8d6b193900ee3ac8870800b1c2c43880050e3a25f2002cc9d10e21594252870b0e4a3ffc01d80051c0206ee84b8437023b15947df40058aca2ffc3908719000a119c4af852b063e2b7443a838703520f1402482131cb100ee64e88710aca12944c287251ffe06ec268824f099a0ebc4ba84f90dc212044bc885910a2216c2c98b8516ce208c5a9840d09b605fc01d80df023a119e39083830e3106ee2b284a5037507761f18daf0866077445c445f8a0218ec5a54459877225fa22bc35f21a106062cc818088a300247ff43f98e7e0fe2226c20f0e6911263018605186510e62c38830886713fc66c4401880212ea217c73b0e65074e67a81d2815700240554211801208420a2c0090289109e06790988847002462740bd894a02f2115c17704551076140889888330a1c5c341c5894a071220bcc5503190f5e14283d6856f09f415b42fb8d421732144c53105d1090e7a380ce8283))))) (q (q (q (ReplayFast.packedGroup 6 0xb3c47588f301a209f45ed83410e421b7406982a9051220f453c857c82271d6448581ed0dc6216442d87bd1046024c1a087210a8e1dca07dc8751c0900ce01980fb123e1c740a240fb8066044c165860103da0b4c16788eb11e60d045ed827d05520f8441e80fb020a187c32f41458066051405388f2828b18ec47d890b0066044c027805100da01bc038804d111a024416688eb041a3b4c742890311fe335448340338226013c028806d00de01c4026888d124600cc0aa8145123d055616982cf11d623cc13e83e11246242c370885b10461e743b985870a8e152c2aa890711fe187434640339246044c165804f00a201b40378071009a22340f6808b0122055448f82d3059e23ac47980330a2a142c37088fb11fe21641dc8a32806709f41f081910c0219b448d86370ec237041fd80331ce2002c6c280fb19190556027805100da01bc038804d111a051631a82448227051448f863b11f618d448d804f00a201b40378071009a22340f6811302aa024a089c145123e18ec47d86351236013c028806d00de01c4026888d011e022c08981cb03ea05563df87f31b120ee447f8ed302a9044e0a2891f0c7623ec31a891b0c02022c04881130f7e1eec3f9884708160f4431981b18cf23552089c145123e092c31d88fb0352022c046809104fa302c69782db151205e415680df020a0f4420587f50f1604244758113114e2a920a2c04f00a201b40378071009a22340f6808f01161b8c42c87bd170a024c0fa824b039606a413e81b1123605d40a282ae8363180404580910d1e18dc693863282eb0d040aac66d1245051605b808b011a1834373885310b2216c55c8b8516263624085863711d6246c069866d11fe248c60384c0820b18043198f13058903ee300862103ce07a4064898d001502a604580911522102a03cc601165d019e0d78fd480871c4c5ec8f9b1d2e010c07d8067031a01e452082110152103a07dce970ac204d419783611d360ad2054c32d0289019e303843f115204aa021c105136a1c4c74b8f9b17b200945068fe103be019c3708bc710a621641d780571572080402184bd016e0a147f08e9700f2290484982111d3627ec2c28493015219e40d7861306ae04ec33b817b07a2031405a40a99ece1b3c36582ff0c0e0df409e831680f310dc03c8ec300d602a407d87690289019e3898f9b17b23a5c03381c2820b1c4c74b8f9b17b2016602c86070c1204f403c821118ba3ac4761814480f3181c304813d0db2196c21b8ec30635016602c80a900f210dc21e8ec301f6002a03cca41036101660c6828b087e06c2012c213004a0b9401280590c7a041403c8f2f02aa282203cc7510de901660828059138e13f40ba405985ce01dc4eb89f113f6268402b89b5020a00941ec805901b21d6c15386430d72283c4a0804912e6153c1708be500f21ff40d48a7f1b910166173807713e20414504866d141e016413a42e7839a0412108ca41042104161738a09020a00944f8866d05ee2b1c50742e7820a07fc0124105804a15fc4f881051da63f62082c105042727c401286471cd600941d48fd8820b084c28281048427084c74287530e320e2413accad1315084e0248a0f004a27c47eb81c785ee1d7413c864304ea1ae41098197038d0ad62a184ad087e0632082c10505cd0a7e13c8ac4853b1d34350833684d71ccc2ea86a70071099e30084ae84b3354448d42458cda246a11ec859170a36220fbc2cf05a223bc475827906be11420dfc009118d06163ac88a4828709f46d782590641049e1e88bfc821f0f046b984ce820b15fc01240fb827629a2070c47d0b16175a058c10501c2074a054c355217e10dc227409b8e1625ea01ec0cb099d00a600a860909b9009e74b83271529009601380251da6283a012c025004e143408787b0804f25740148973004a026c5078027059a11b44a0402793e200a401e89b500ee009c012809b141e279411e846d0671026e3898312807b00944f8803d0df611b47ec403d92ba27c40148973036a009401389e512820b3401e80d904ce283c6eb89b4807b009431d8aa91fc100a6012802908be009401482f305b6079446280a91e2d00a601280290a020a74507878d0f6100a64f8802500521bec50480a71e5900a6176802504fa00a46978aff007a026c051c9290145026e286829d1d2d00f60128077094a099c4218f1680530bb41ae80291cf6026a014c27d05da0b145678929032e14346058377164500960138029024e00944b982ed030a00f43f58a7f167a072c5448d2f056a0d7404dc0fb083900f6012897312ba26840138029024e25040c289fb04fa2794176809b0162271c1ec803d18b6102c2048a0908f60ebc06c875d2052283c1a483f5073a0d743498373037e12a403584c50862117204dc9f11342271c4da80570286026c405418583ca0b9c0f28a0913e23b4c79640a98c0202a2012c127051e1dbc0128f1701b23eaa012c95d024e250416689a1007a249c45189f1036a3b4c5078fd90d7609ac3df87cd03ee07cc01282450ce619d40c2426b934200a44e3895d004e049c4a089f11da63f641358a0f059a0a3c01e89e516261fcc3c3840b08120ebc14f85871aae32642e98705021604243578479016e037c10e8417146234ec242429f8eea268401489c7179a27ea135c3d107b209ac4fd41b1853e) (ReplayFast.packedGroup 6 0x22341dc88ff12c613cc5c9807e81a7024c0e0829a81a300cc477827d0cf203444938b81019103463a6835f01ba0afa025c03311de0644025891b0dc221644248b851aaa19e406489270e9a0d7c64182be819319e401988ef0116024433e867f122e244c0f086010c662ce41e8863f17d101a66c580ce80970b2c02588f3006623bc3b080bd03ee0d4c0e18926809700cc477827d0dbe01c4037806d00a20134027804b01a601a40688515111a0324322863f1236000c33689071246199c3848112819301140ca80c9073e0e9421240d39b4606f40a0404b806623bc13e804b01a60346068890e81a700cc477827d009601a405b88ff00e201bc0368051009a013c370829110a621641d78ab9109212f42a3888d01a6191431f891b19ba19b46aa867f0cce248c089c92707f2245a069c04f00a201b40378071009a00cc4778515008a2234247842912361244336801b124501a601988ef03ba240c038806f00da0144026804f111a034403482b881a323fc053c8fb0dc20ee411e4069838206f428a8045025a048c03580df1a8e12441df81270841012e0698da303823bca019c0a71206012c48f8069011a0244019890b0b2601d661e85dc8067012c48f807505a623ac0c882cf11e60b2c3708859109200cc48d876101a20cac5a640d1838601a2019c06900da01bc0278071009a01440198cdd011e024433f86c0814f012c48f807505a623ac16788f3028a0b2c0348725006607b46d781431c4e065c47b81b11a15028e1428ec080eb01a40d6804b123e2a3c03a88f30682022c025891f04fa092c0d4808d05520abc16c80b7162e23aa049c27d06823eea03ac1ed051e01d442c87bd012501d602586e3123d01a64938069123601d4491873d0096247c0898075124601a448d892710fa23fc0fc80a312161524025891f011a0244373885b1046306c2ec40a381a201d6025891f0dc201a448d89270096247c4288b6700ea23cc05182d311d62d043a580f3173a037c42b8902814701d447988590f7a249c047808b03ea072c488407590b21ef4034891b124e012c48f808f01160b3c38281f511ee072c1b4828505921d2c1b8890c80d301a46a8892280d3249c025891f011e02443a08a8511e60b3c37188591092121c360404b80ea248c06c891b00da01bc0278071009a01440198cdd0096249c33f8068809701d44918753042223fc0198077120e012c046809104e2029c48588f30a9235bc5ce80a30b0e207c2ec406980ea248c02580d91236023c048806903be23cc05189e883bf00cc108807700ea248c14c8c9c82ab1c74485406980ea35bc491404b80ea248c0ef89270e7600240aa81f10cf2012c21782110e360a0c0348a770cc20c0c744421180ea248c0ef8ecb124d07c603a892303be249c0fc81551216036448d8d55109a208c0f888ff0a1a2f0a0f8c08d012215242ef41df80ea248c3858bab11ed070e38588f682ab01d4068c71d1245028e3f787a70066022c04685a30a0a13dc47588ff059a396a03ac2590eba00cc04680a311e6367c47d80d11b12168c1d78ce100ea23ac47f80770186241c5d188071c3d0346036806f009e01c40268051014623cc3fa87050eee23dc17083531c0e22340e581c281471d74389806d00de013c038804d00a200cc66e8aa70c8223ec051835306be249c0aa89031a3e03441ec87eb03962d9c5448bf501be241c26f858710890556244807703bd028e036806f009e01c40268051006633743ae8aa70c8223ec13e82ed03da34bc57f81cb01a20adc24480a281a3240c68f83d916e21faa019c07100de01b4028804d009e00cc3c780d103e2247a068c0d1042623ca068c27d01a105461e084ca828b0b3c13e88f281a3013c038805100de013403680330f1e223411c8211123e05440d4815501a2248c108891f02a206a40a282d311d62f6c43982eb016e034c483890b11fe1b842a48bc88473199c48d415182a223cc108891f04270b3c027807100a201bc026806d111a06d40a24211809e01c4028806f009a01b4019878f03e3034449180d9042105460a8891f006607c40f2891a83e3013c038805100de013403681f10f1d084648d81f18cce243a0a8c03302a20fd449141518362054405b808b011a1b8442d8b13021623ac1a08d6c83630b2c1a082a882a3034415d892281a300cc027807100a201bc026806d0f1e19ac487403381a2248c019815103e2247c300808b0122084414e89270dc221644288849170a2d9c0d883d1081623ec13e83ed12062fd448386dd05d2084c0f3862c8427023c04886790d1e1b0448d41b18c0233a431581b11235084648586e110b6208c3ce87730b0e151c2a58555120e23fc252828083e301c4037806d00a2013402781e503d10546068892300e201bc0368051009a013c0a881e9923619b44464151921e054447980d1124600cc17781cb03861c1447b82850f7a2164300835319de242448f84ab05c21d745818c090499054613388f300661804038806f00da0144026804f111a07a40a8886e83d308e401982ef1a1200cc068892305de072c0e187bd10b21804484891f0956077e3818906838706d4047808b03e1055647982cf028b1b8c556824a81a300cc0688aa9123d03460f680d102261b8c42c87bd1506024a089c2cf150623ca068c60103da1d6408982cb05a6)) (q (ReplayFast.packedGroup 6 0x1c6036820d11a501b603880891ace230c67a883310762c643bb80a9017622bc0368d33059a0c6445540bb99ea233c41c87f300e202246b388c305ca2cac45d8d67118601c4044802b006202ea054ccf5119e20e43f98d67118601c4044802b006222cc0548e5505e222ec05dcaeb1a2222fa054c071116633d44678833163202246b388c30c220b6c59180a915d614040d488bf14f622ea054cb6f05b62bac62340a7973a02766e8838a81230ffc047c6e1155e32fa046c2e3083101de169807681170b4c21988aa811301fc0384035904e00d41f280ce80ff01fc3ae88da80ff233c336875311c501de15b88aa80eb166c2c4802504e2232a038c8df005e00c40eb406f9a96238a036c06d11b6233c30888af0c9a34cc166866d115611b4471406d919e190432188bb115e34cc16681b514f61d7468b406784fa078478582d7165a388c22482aa80a32a0438889d4809f089410e8137025e10d4035404d8eae1c6c06c86bb0662261c43987110067274406c89d2803b1804350849a8003013c026805100da01bc038801d1246000403f81e88003000448f80670112241c03b8075120600cc477890b024e1e7440f87ef1db2168a044c01d0e06248a03fc001123e00cc2f488ee803b01d44818001123e0074483807f17f21d44485812703f2036448d879d0192208200ec07f00ea240c036806f009e01c4026805100ce3374000891f006623bc384892704e21cec485853911f6123400e407f8002247c3a9806700ee241c03a88ff01b2246c481806d00de013c038804d00a2337401988ef0112242c152807e8113000448f82710e12249a03fcaf111f501d6036806f009e01c402680510002247c01988ef05ee01d449381f904e21d1c485888d165623ec57588ff077215241e38d8880eb000448f806d00de013c038804d00a200cc47780751246022427e807e811301d4491803311de000448f8d511236190c0ff875d0632140402481c680eb00cc4778001123e0bdc038806f00da0144026804f01b206e47428ac71096246c44688ff120e13f447d81491215019e0338075035901fe0ff81e880eb00cc4778001079e247a033c9270002247c01988fd11dd012e2b68d8680431d2423388050d3a0dd200fc13300d5007648585890f390006000828511ee1c14491815500020a1447b804b0dce1c14491885b10460074481802103f2162465c401d8002033c36d804f00a201b40378071009a223400e801f11d60a1447b80cf009600cc477808b011a1b9c42d87051626248c084802101be249c6628eec803f03cc41384ed11fe140c053401d80960f441f280a911f5000602586e7003a249c00f890b00020d4c0e1400190b62c4c027805100da01bc038804d111a00cc47782dd0002248c33680670ec2246a000c00111e6012c03a807f123501d601988ef0116023405e88eb0216030c43e88fe80cf013c028806d00de01c4026888d006623bc3368705123623dc13c838f072a3b0c0c4849500ce0fd200ec01f121600cc477874d01ba083c4868c5f0039007e02586e50096022c046809110a2216c5b38b131046007c06f810911d603cc48184d303f2164c2ee401f803e248c01988ef05ba00845b989268043216c42c80c90042246a01ac0f31d562a4c66d847307390086411808d01221d5c04485dc803f00cc47782dd000223cc025808b011a007c4758bcf10b61c1458988f702120d4c661401f80960234048808f0dca249c42d88230bba1dcc069855511fd000601988ef00e201bc0368051009a013c16b827d000200d447d888d022223fc6d5861d0682007647b87051245000648788eb051e012c045806d011a013400088fb01d6044426a86e710b62c4c0858109003a02743cc80e6800323ac13e803311de0b5c025808b00e201bc0368051011a013402783ff0176008466e86e70002214c42c885b12062c641008b130216042404e801e804309f401988ef05ae01c4037806d00a2013402781e11e162cb431f8e2302f2180403a878f1d6a08e2000c28f009600cc045806f00a2023402686e710a6216442d8b1904022c4c085801d016e1e5c3cd82ad0f661f6c0d4860f004200041ed81d50c2d02ee068890b11d6012c045808d024a214c42c885b1632080458988230216042405d801f120632e4093c5890b2607e200fc06d00de013c038804d00a200cc47780df165a337414784d501ce2b2c3cf87a103961ed43ef861707be00041cc801f0c1d049602586e48223012c04580910772044437340d1921e23ac13e803311de0b5c025808b011a1b9c42d8b13021602dc155817501a2246a075c8eb009600cc477808b011a03ac59680df164a0422075c04b1522168a03ac03311de002c1ce8efa809703ac48d804b124601d43a0892700ff03245bf404b81d6246c025890b00fe1b840fc8859019321245c280c880eb012c03a890a819303246aa4113871609ba075c04b121603ac491875700eb01d4044c58718be249c2c6808881d7023c37f892680eb0234048807481a7161c2c98d2a811f1c9438181f880ff152c61e87728097012c47582d111e601fc068891b011e02443608b0d108d03463b0803311de03ac49380d3035901fe01988ef01a2246c33c829311f609f4045807100de01b4028804d0122013c3708859170a362420583af07a2049466e85a307b2) (q (ReplayFast.packedGroup 6 0x32c003812281d71c846cb887481d315dc01485a101d2348c09183c1000d03a606583e5105d039e76581851a41036e2b288dd2071036612180da805315dc4408565043600a2031c2cf00c502f600e86e113a500ce2098e96803b00cc06c89d50e76007405e825501ce21d453b82fb01a1039e01980d91c3a275205ec9cb017a337a06cc215017b00cc35d81fb1396036405e40c9934a29ec4c840bd8cd62752019c033134a3b4c74b408782ca020a019c025006612dc18989d480671b7c064401d81d6104400e89a5006615fc10a876a80671d7410a875313a9007605e893301d200cc4ea89cb003a14143648206803b00cc4ea80f5004a272c05e893301d224844c883b9136e12ec3fe8b670cda1c144e881e301ce00742c3808681eb00cc74a40e981d21d744e840e9843e00ce3a980bd126633dc4c886df006603d44e489cb01d2378c4e68801136d03d605e89330a2e03d43a88dba81eb02f449982a7043102f605e80eb81d6275205ec9cb01ea15fc4e88667139e0bdc07e84b70dbe2b1c38e851d017a003c01d870b004903d632380eb13aa0bdc6ed40eb8afe0852073c03b1162125c39840d38e660c1432e40d1801e38dc138835f04d5032604d80bd9756274a05dc11b031902c643a8f8c815333f42e44091972a15dc266408f810a0b741ce8b5881170874185408985d204f42a14087939a2f344c84001800202c2041c001195100ae015800116c901fe015800102990036000800c80e70004015807280fb00046cc40798002309a03bc00103a501d6000884080e300ac000816680df0004673406d805631a2033c02b0002287202fc0010ed901460008788809700043c14041805600041a84037835e1972018c6f50dee1404326402f80a2093a016c18701e20482015c02f00560b2c016804111be019c471806d11a609f401888ab05a622bc03e81e1119e020c1f58105011d00c6017827d00be00b403388e30c3a0be47d9823f038a3aec463402f80560b2c016804111be01b446988b3059e0b4445788ab0c7e011412181e118f601d401b402b805600b446788c300ce238c03688d307ea19b403c88da805700ac465803101122142015c04b115e00c442c87bd005e00ac0fa8261119e00b403388e300da234c1fa866d11b618dc34788548097019c4718d4d04fe00b2018c0411a3500b6016806700dd00b646d804111be00b401880f5117601c4465876100be01b446984a309e601dc0c485af0bf2012c27588311d3e15c4078817907e609dc1c983c91cce0cfc6d484ce80ef22ec03888cb00fe01dc005407f80be128c03688d30b56066a03bc06d11a622ec03888cb07ce18e4457830f00be13cc251907f08f6125403b85e309962e546a28d3480ef017c251804111be233c017802b0062022c37188590f7a2e140f9860d080d01c6467804111be017c370885116ce01fc461802b006221645c2840b08f610241d787bd005e024403b8087115e183477a8071115639f4459409180ce238c03688d30d1e023e33588d680ef010446f802f00561b2c367826106fa09e445781f5059e01dc459408996ce01fa038c04111be0b3c048406780ce232c0c2805e80cf017c02088df00e2019c45782d3059e22ac1e688b280cf010446f806d11a6021c03388ab07a6230c08f807e80cf010446f806d11a60b44459834100cd01c646780a91166010446f802f005601c445781b515c501c602088df00be01b4469887d11b61b8c044885111762d9c04780708153010446f802b005a02a44558bdb016e1ba2054c3cd00bd024602088df005e00ac57140758c0a388a02fc8cf117e010446f805f115e01b446986e101fe21645c280751176023e1f6863f05ba04641d38915093101d601580311a21017e02088df01fe017c473804111be01b4469807505a60b3c45588b3029e1c2446340758082237c37188590f7a01d469988b280eb017c47380750e1622da03ac02b005e21643de81f3035201b4469832b04fa0b5471380a3066a0d4c15882c303ce2b3407b405f80ea230c036805f11a50226020809111bd021e02088df00da234c31c863f011e236a03ac4d502961e1c42d80410dc2237a02ac35f0899010603a88cb00822d9c02a807180fe230a020c06d11a601c445d863b15f21ff403688d300e222ec31d88cb0082002425f8747118e22cc65e88bf19a233ec455404180da234c03888bb0c7601045548026808301b4469807111761434020407f805a00c426f84d30b2601fa03ac071117601b44698403010e01bc46d407180aa230c03a88e701120ffc016803100e2232c2c98d4880e301c44718d4b011101c6038816d115501c603a88e700e20154461802b005a00c4054859b0b26231c46588ad03de0ebc05b84090fea1e2c08382cb07ad02a603880a9039a232a054c03100aa230c01684df101e2e1404483ff197d01d604483ff00aa230c0168031001209c446388cb00ea3522044c06d11a6236c06c88e30112239c1508705116d022646d80d90dfe238a03fc1bf11cd01c602a88c3117e00ac01888cf077210243f58b671ad1015603688d300fe2bcc03888ab00da234c03f8cff1176233c457808909fa13dc46588bf060222cc0f288db0cce235c51f84b300aa231a044c06d11a601fc67f88bb119e01c44558b2311660b3469987b916320b845758bdf117d) (ReplayFast.packedGroup 6 0x21640da81b7170a36cc206807f00de3c1a016c9cb003a274c02789650122275401989c9110a00f44d2802d136e32744eb874101461b84429885910a201f41008b6708c60d7c62f804b0e66058c0bd867900ce18540e881cb08962532051cc9d13ae3b5c0fd402d9dae273c04889d5019a00b201ec091007a275201ac01d13a6013c4b28bcf0dc624cc1678034812323a438980911d2d00ae124802a81230e844e880a70e9600cc0fd8c3b121a194c02440118022050202cc01f0cb9013e02789d500b2275c1af809111d1016674a804f8146273c00e89d30f92274454289d7012602f402781cb032e0f8c02c89cd0dc22acc59d40bd85aa2a1401989b7193202f44288b6709b6037c581802c8147194c0f186531e6e028c18440a78e96029a051c75715c1013e16a80a31222013a01ac035129903363a083aa818f21f479b4011818e0d7c00840c7805a0d4c008c9cb0022275406680c70e721a4410340c79d2e004676580c7002221f44e8401193ae1aec64e85ed1116076c466833b00210336066888b03b605dc068c1530021033606680c7006625ec06880d50e0a3b2c4ea40d588ee23342e440d18d22013a066c6091902182432f819d034608846f0800a818f025474b80c7069a00744e9803313ae182406686e510a22adc5b380151926258c6ab84d90e4e0f4433c8c14819b00744e98033002a0b2c14381e719260b144b18d570765031e3048015050e18940f380df05820b2c06689d50e0a25ec2f68225018d033600e89d30066324c4b18d57164100a60bb8028812b02544bd82a113a2033410f4095812a03361af874101822bbc79b40cb86be1d0413d817b0095031e7b28f12817305a40b584da80b705040a8805a81630a141b3802380460c72054c25d014305f423b800a809f32744eb40338142274438e803313a9007e111821d009e002c2188bbd003d028638e821e812b1c144ea409195ca0cd41268a26810f0b5413e839d071a055c0b7833c80f72ddc25e407380460c52038cbc5142e0d1a024c369050a1a74137803902ee0122019c0331501016e0a084cb099a0f14066806a80b309f452e404b83262e72024c629196e0b22019c7131d2e31bc3a48691006500c64b580c31275009e11a874705c224340518b0308ee38f2007c00f004e003c54a800f141e1c247cc837913a9003e2d4800f0c761904323874705c200c402480d104a901261af874704e20a32007c0491cd6003a024c271009227140048363001e18d44fc8c6701aa31aa024c00f0e86012434e869f07161572024c00f0e862d12007c049001e32c2024c7470092267c138800906c6122c4e2404993f232c41388747022900a6040836d04c9008e0a9824c8007000c1a087211102008c11b80928047000c13e800306821c8444085791d9600a40c2887d1f66008c5ed807b0c0e197c33188cd08e20254005826904a20a8c1c6402386821c840148ecb114a21f41bd8b9900f6181c32f86631c7e069a001cecb1da6000c1988b5d1d22012c0c280ad10fa061476580230096000c1988b5d0dc2216c41180590a8e028442c8849009208043848991139a24cc442805b0cfe0b440c080731395016647c800280931c2435f40038096327401180490aca1c84452871710ea0e0c1a28ed310fa1294001843718ba01642118e4f07f9016e19888f916ba151c4e489911266120452f405986860e1c1c18d028097008c0248ecb12e6250402c89d7007a3b4c7658a0d13f626845e7885b104621641008b8510920b4443e8a09030a279424088a311f2151c4408577187e03842ef822d043a163c0c1805b12ba33c44f883b700e6012c038405b845a28344fd8bcf10b208044298b1f1632282445180b1035202e44f883b10cde01da02cced31d9622940c2800316ba01641a183870706340c81640239d960614769887d000e021c02d8a0d13ca26844fd89c70dc221644288b8516ce2f8401183af13ae3804252856500b206ea043c9c1018e277a02dc87d000e03f402d89e7132a3b4c4f6867f10fa30a4002870906622d744db405b9da6061402d889113b627dc4cb8fa3137a12043708c3f02ba21440a38b6707aa021c342806d02ca136a043c6e110b221243eb8fdd0cde021a02dc1851da619fc02d899d117a263c37087d710b221443858201156e2d9c2318b3b0e4e017612481690055016e33f81851da6016c2218bed13c1016e4528ed310fa091c4e189630e1226dc2b28721023a23e41a28377070610dc62e84231c9e332201ececb005b32b424140078946229476581851da613e4003803d01d222042bb85650e2e016c016902d214a151c690903712ea25f402e8c3e80b7087483484dd1d0210ec0548830800f229427c8ecb030a036c47c8331110215dc2b28029043a016c0c680cb000e0c541bf837b0241016e27c84a307820f9430380911a461684054805b0841036e27c80e71d96262c27c80db193503a6452872106ee0e0c44e402d894600f401687210996133443a83c308a6032c62b8662805b0bd4251803d01b63b2c0c288a5110215dc014871704e600b426480cb0122067c00585c91c7e42fc35e8e81021a13ba048c3ef12c100b617a84a31a4600b4048839b1429024600384dd042e002c6fd84ea807b181c30480cb012200f2073c2fd01b6061407382f5008a03ac01480e90c0e)))) (q (q (ReplayFast.packedGroup 6 0x240328029802600a43768a64808711a4367403584ca08a4032824c805f3d94012c31501a20c7200ac34b006a010c028801500221c0c74b80250d4227e4017825b06da00dc00780151d2e004438180250d4227e4505825b0d4e19e40bd855d184a3d52028c00f002a00443818e97004a1a844fc8a0b005e19e41658bef1b61010e00a80110e063a5c01286a113f200bc12d836d062e05cc01bc00f0cf2290c5054035802a0a140174025806a005474b802f006e181c32f82230716083c069865d08de00e40128a6e806f003c01280350b0e00540088703141600bc74b818d1c320e2c4e286e110a22d9c26d80df14de314a012c00f006a161c00a80110e060094505802f1d2e04a402186d70c0e029401b85bf071616b411186610856018407686e10f2a14a201bc00f002a00443818a0b005e00940218607006a271401b85870fad010e02c865e806f003c01a81770b0e009400a80110e06282c0178e970166029401b81ab0016008420985e706d6088c08185eb0bca133433080bf0dc22f044288b672112108420f864b0412081412f4037804a0054017818d01be00d474b808508de0bec330831105920f740f54035802a00d40174025802a17b4017401580122a5400a8025027a0894304865f002a002454a8025027a063409d813500a2290429d86090cf638c4035800b09423222012c01500a204aa00ac009152a0a1401b8009004a005437f84b1087e150c1b785870c0e2a5418e83170446058422c83ad0cba3f844e383d10cf21a3c63589fa806f0094258843f0a860dbc30380a911a100960048a95031a0174012836105d212b40218036804b0024021805d00122a54761843714e2009202ec009152a063402e843d0caa196418e8e3f064901760048a9500ba151452082e880bb002454a818d00ba11dc20282e90112151c2078eb101520c741118459007202d403a80438dfe010a02ec21d1b4e097433186d701421512028c009152a14d4028813d0c0e19740048a9500a204f430385350276035c0048a9500a204f43038535026a11d402e40518a6a00245208a94806f00dc0048a9500a204f429a8a7080a3002454a85ed004900de0048a950c0e10fc00a813b006e003c00a852f00a212c421f86070a8e282c3708859040201bc2ad89b3178e0ebc0af818b015e27e2037c00f0012282c370885116ce281c4e284b113c63e9461f84d9133e0f4406283c11c89005600a802480a310fc303805106de42fc22c4051887e181c0048a95026a04ec01b800f140e002421f8607152a283c50586e110b20804028805d818a116c834806a80a30f441f98b3f13f100960048a9500a201bc012805c80df0ba4732854306ca10dc21f818d089d01764d98009152a01741a9800f00122a540c68a0b144e0c5c4b8831f088a351c49f405d8c0e10fc1b7807d02f6035a028c009152a01bc012805d00a1009675880250ac6022a02ec00f016e151c505807b136501461748009152a01740048a95050a002454a807d06ca0dbc028831d04461162028c00f00de0ba44e28009152a282c05a836f00fa0d9418b8161023e014203ec36f0c0e38ba03ac00f1366282c05b807a80df0ba40048a950a8610dc21f818d1d8612b202ec18d0169014617485870a5a13641e880c5017602d201dc05d13b100b6028802c801f003c01d86df0e221c2c0088009009d019e004801080c311043b2845509a1009625283651cca10f42b18eb10a8a3b0c10e80a906361b64615400f801e00941bc8060804f01940a98130804b009c0124023833a008c5d3402580221c24012400f9756003c1938703002101865d583f5001d01764b389a7129e264c030893480b700ec4c3404f804a2832025c88100b500fe6a18ca307722e3c5298231149606d403780750efa120401f403594ca3a5a019c3e900150076390831f1519004600e8e97002202544e6401d8022273401a804b136e014400e89d3009e259401989cb00ba27443ab80670b920c3c03e894d059e1b8c0da8853163204fc43e80c880fb09e431c86d280cf1d5c01a817d02e20a7c00889cd006a012c4db8051009e00cc6908af712f501764e58011139a00d402589b700a200cc33389cf0c02017400889cd006a012c4db805113ae026c0bb88b480bb37ec2e44051943e0e2a025c0330022273401a84d5012a170a01ac011139a00744e9804f12ca00b44eb804b059e00d44a6404b803a274c0278965002227343728853163e00b44eb8713110a327417e8581129a272c020c1b5001900d600889cd0b023272016c741143e2cc40ad402b8c0207841f8839d18f6112c06780f91e263caa008c011134a00cc4e4801d13a600d44e886e110a62ae4048802b005a0bf40278965110a350c4e586710cde01443e98329088a38a4499403581222754620802c805702444ea802d188200cc00e89d313a21b844288ab7005a02444ea802b1d72275c64c8296805726dc01989c9003a274c3708859040221445b380b9005a0bf4020810100561852008c01d13a62fb404889d5005a21f44e88eb913ae19fc00e89d305fa00cc30a861307a200444db8c99045e1b843eb8851156e017414b40118096004404889d50c22000c0168eb913ae21f4027800709ea00d44288ab708720a5c1a68285022e22041c2404b8122031c4ea403d87721b842408b8f10a6) (ReplayFast.packedGroup 6 0x25cc4518007001e2684022800d019e271c4fd80110a8e007c16f809f0e420ddc00d86070c12351c5d240118dc221445b3810110a619c455c8ca31a86216c4118859040229645e38263076a165403b400f8ca61b8442c8b8510a62ae44518713007d001e07e88a319c6034c2a489a1001a271c062867104c5000e0028a0913e2359400080050e3a001c045807d003e40b400780310005003e0298a5d06ba0ccc0344007800a1c7400080070dc2216c411885116ce271c4f2801909a60f4406f800f1dd240b2007c71d000a279401980030a1e02fc39081b30a8e05fc5bc4001800a25cc4a08bcf10a62ae400089b5163e0b4450489f1114600aa000c0051e2e00144b9894105a21c744f289f11412035c816800f0002022c03e8011003a1c82008c08b006a0042000c97312822f3c42d882310a22d9c42c820110a62c7c16888a3001e19bc4e380e30032134c1e880df006627ec75b846307b60002019cf29013202bc1ae8332806302947df402b818601fc55e401b90ea0d0c1c380bb010a342459b820a800b00141dd80050035007643a83c50039006e38580611309003e015804b00050016385800501262f6c05b827d0682003c41e80310e121c840458089003625da018c3531b21003e1a08c350e1202a2002c005031e1c2c002800f0dc2214c58c8b1f070202c4050400f800a00c42938005001e1c7471486e110b221441008b670e0e27cc5168b3b01be0c32018c5812001001600280610ab100163858004801b03cc02f8083198a00ca002c0050e3a003c018806105be1c4c43c895f0dc2214c58f803d01623964006403d92ee1b8442d882310a22d9c55b88590402214c55c887900ba073c4c083d10cfe00f459d897500f21f5402f907b12f21c9c05c8249069d017e046850307c6285202ec97701fa0174067897900da25d2002c0610009014e63d81e1015e0724789806880631c74056400f8e3a02d400789d9126e25a44d480c305a23b84385897f031e007e1988353116a0a1444581171b22088c00f805e801f02d40078053211e39b4333803100c62552029c71d001e0c2416e833106a622d41428a571b22023c35e80970451003e38e80b50dc2214c58f800f1a42014c030c33106a622d4142888b022e3644111801f0e12017e048809501460204005806b0c0e197423b806080a7014c72c872f125e2fc44af400f8e3a02d4370885315722c6438980ad168e0194385800f125e257c4bb8bd30ce2017a032c7090135012e25180c709ea34ec1ce804b07d2019403d8426818f0b7427a8a73012e031c03d40698db6180403440d7850a0d4c19881171d9902865a187130e0e0e047da800c813723e419880a1011201ac10e82730482026a008c07d099600442664053925a014a06ac2950e4502762a484bb097a162400c84d317ee127c46c8401013902a6054872080c3022403040d38aa23502068cbcb1281033e300863f01b10336235898080d301a404c40c9930a1c3c4fe406980d21b72008cd530021031e032804a818b16242c689c6817f21d42bb80a50db60b7c1618377114902d605a8331000902d638480b4817b1b643048607098502ee04286628107061c041409b81760fdc04d40bb8db2181c051831a81370874834836501360c2a02fc5570aa60ca402f87d0816b022c39040b38e12027a041c0f10a0606ca030c08500c101b623f85930dc2120469e815d10b2214443f884916ce0f5426d816501060af403640018b120002058c28f059e014a057c1e1089502a6050808900d5029e3ab809f8e361c640448874806f00dc04f8707009d00460309085002102962878b0e813f019c3868036813b11841de87e30fd21edc3d180e5013e14a43868447085901c639e809d00e10026033800912da4234386896a801325a472f8741014a257c1ac87330e6a11dc45a800902ee002a052c71100cd006e3708853157212f42a3801a8023150c00840a3827a0042050c56b0021026e29a8010812b04d4008409182760042045c565002102262b48010810b10dc008408185d2004203ec4a50021004e5818cef07060d641ee828505920c740ce825303d622d4060801280f7129c087407585be03ba039c35b176901be39f839680bb0b8c02e401f844a007a029c05300a10176079808d07c60172030c53d002101760f08ee5058e1b6406783f31e5602a4278405981e62a72007c00f0835014600789588093003c4f04043801e147a01bc00f13fd00d60078522805f003c4d84029801e25ba013c00f1279009600789ec8047003c3254021841e0c1a009c01300121d2c6584009810202141b482850012314c75482570161004e009802118a624340bd820f02250086142800906d2004c01080231b622c1c142800906d2004c01080231b620b2c01781a50dba066406f8173199e04e45328587071612d41d186e314c2258a010c265006a01ca009c369050a0024164802503c20764132802104561274013801280430a141b482c3059207640fe8203004200a4314838b0092010c0d54029850a0da416481e114ca0fd401b89f8804b0a141b482c9004a1b740d081eb054232c2012c00f050a0da416182cb0592072c004802903d60674012831d02ee299433c8fb10dc621641008615104900a614283690012189413280b300a208a418a8153005101461b48625050a)) (q (ReplayFast.packedGroup 4 0x1d5c008804f12e626d402b8941179e2ba416880c310a6151c00640118016003e3ab80b2801b2c7c06a400b800200243a083ab006d002600080370002013c384801f00071c2c02d400180022a14000874100060024055830880130034001800118be1d041af873308ee19e400480b100ce10541d58ecb1c6e3ae403a86e710b221441008b670016010c02380230c260f44119803b0e220332005c9db135624e42a48bca8007000462f874106be1ccc23b8055143e00b4060800b007205dc00980c90002002400680b100aa00b4373885b104621445b388530f562ae462f874106be1ccc23b8a1f0016058c060861100ce3dfc7a2809d0006423a006c0010e820d7c002802100de0acc003c68b01ba33142288d28800b317c3a0835f0e6611dc00280070e561acc137805904da320c0ac8456800f1d0416e835f18be1ccc23b83ab1c6e096c38c803902e20b0c5d2839110de198c22a8874800b0b7462f802d03c2032a001cecb000300041a0871d000a28244f88bdb016e000c4da86e110a62ae46fb87208007024c16a83411a2a199c50180bd0e42220411b823b07ee021a000c0051e2e00144f8871d0dc2214c58f897311461c4c000895d1a4202c40204001800a28244f8871d13ca000c4da86e110b6208c4288b6710a62ae400082df01fa) (q (ReplayFast.packedGroup 3 0x4846800318821c240094003814e0006000800300a200940048a85005206d401b8c5f0e820d7c399847700ce012400180511c6e3b2c0608075005e009c2a482cd1581000e38e800b00060034002830904f21d5c026887d0f92423400389b512e627940d7854906ba005c068400d814e000a005c00f0005001e38e800504f21d5c36887c508ca197433086d90c1238140398343044d001616e833106a62e42001c0010016000c0278741000a0d7c03780070041000e000803700021c2404d80028017002c3e4800b10fa00340058071014e004471480138e22262a006c00b001a09e43228757166a03ea006c00b00e2) (ReplayFast.packedGroup 0 0x2a1c740008c410612)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  intro h32 h44 h52 h54 h58 h59 h61 h64 h91 h96 h114 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3710,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z985,Z4160,Z985,Z985⟩,Z1800,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z311 71),Z3918,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1251 121),Z2028,Z2812⟩,⟨⟨Z532,Z3994,Z532,Z532⟩,Z1455,Z2257,(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨Z746,Z4084,Z746,Z746⟩,(R u96 Z1624 96),Z2379,Z3372⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3761,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1043,Z1847,Z2627⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3936,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1307,Z2063,Z2843⟩,⟨⟨Z576,Z4010,Z576,Z576⟩,Z1486,Z2273,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨⟨(R u65 Z834 65),Z4112,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u65 Z1676 65),Z2401,Z3427⟩⟩,⟨⟨⟨Z163,Z3817,Z163,Z163⟩,(R Z1105 u118 118),(R Z1900 u69 69),Z2690⟩,⟨⟨Z433,Z3958,Z433,Z433⟩,(R (R u91 Z1370 91) u123 123),(R (R Z2143 u44 44) u58 58),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z628 u69 69),Z4031,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 Z1520 96),(R Z2326 u125 125),(R u96 Z3294 96)⟩,⟨⟨Z882,Z4128,Z882,Z882⟩,Z1721,Z2427,Z3515⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3868,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1163,(R u7 Z1965 7),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z478,Z3974,Z478,Z478⟩,(R u96 (R u91 Z1408 91) 96),Z2198,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4052,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1569 96),Z2359,(R u96 Z3310 96)⟩,⟨⟨(R u91 Z933 91),Z4144,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1769,Z2462,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z996,Z4164,Z996,Z996⟩,(R (R Z1823 u44 44) u52 52),(R u121 Z2532 121)⟩,⟨⟨Z315,Z3923,Z315,Z315⟩,(R u121 (R u91 Z1258 91) 121),Z2040,Z2823⟩,⟨⟨(R Z552 u44 44),Z3998,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1460,Z2261,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u96 Z775 96),Z4088,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1629 96),Z2383,Z3378⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3776,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1053 u69 69),Z1851,Z2639⟩,⟨⟨(R u65 Z403 65),Z3942,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1317 u122 122),(R u121 Z2100 121),Z2847⟩,⟨⟨Z580,Z4014,Z580,Z580⟩,(R Z1505 u32 32),(R Z2298 u41 41),Z3245⟩,⟨⟨Z845,(R Z4116 u114 114),Z845,Z845⟩,(R u65 Z1684 65),Z2412,Z3437⟩⟩,⟨⟨⟨Z189,Z3829,Z189,Z189⟩,(R u7 Z1127 7),(R u6 Z1918 6),(R Z2694 u114 114)⟩,⟨⟨Z450,Z3962,Z450,Z450⟩,(R (R u91 Z1374 91) u123 123),Z2161,Z2904⟩,⟨⟨(R u6 Z650 6),Z4037,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1526,Z2330,Z3298⟩,⟨⟨(R Z897 u114 114),Z4132,(R Z897 u114 114),(R Z897 u114 114)⟩,(R Z1742 u114 114),Z2432,Z3564⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3883,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u96 Z1191 96),(R u71 Z1993 71),(R u54 Z2755 54)⟩,⟨⟨Z501,Z3978,Z501,Z501⟩,(R u96 Z1412 96),(R Z2217 u123 123),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u7 Z703 7),(R Z4056 u114 114),(R u7 Z703 7),(R u7 Z703 7)⟩,(R u91 Z1573 91),Z2363,Z3319⟩,⟨⟨(R u91 Z942 91),(R Z4148 u114 114),(R u91 Z942 91),(R u91 Z942 91)⟩,Z1777,Z2468,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3722,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1002,Z1831,Z2594⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3927,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1283,Z2048,Z2834⟩,⟨⟨Z556,(R Z4002 u114 114),Z556,Z556⟩,Z1468,Z2265,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R u96 Z784 96),Z4104,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1636 96),Z2387,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3784,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u54 (R u6 Z1076 6) 54),Z1881,(R Z2645 u123 123)⟩,⟨⟨(R u65 Z411 65),Z3946,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1321 u122 122),(R u121 Z2107 121),Z2854⟩,⟨⟨Z610,Z4021,Z610,Z610⟩,(R u96 Z1511 96),Z2307,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z856,Z4120,Z856,Z856⟩,Z1696,Z2416,Z3472⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3858,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1146 71),(R u70 Z1935 70),(R Z2699 u114 114)⟩,⟨⟨Z459,(R Z3966 u114 114),Z459,Z459⟩,Z1391,(R Z2168 u122 122),(R Z2909 u118 118)⟩,⟨⟨(R u70 Z664 70),(R Z4041 u114 114),(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1558 u32 32),Z2336,Z3302⟩,⟨⟨Z905,Z4136,Z905,Z905⟩,Z1746,Z2439,Z3602⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3902,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u96 Z1198 96),(R u71 Z2000 71),(R u54 Z2766 54)⟩,⟨⟨Z507,Z3982,Z507,Z507⟩,Z1416,(R Z2222 u123 123),Z3098⟩,⟨⟨(R u71 Z721 71),Z4061,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u91 Z1579 91),Z2368,Z3333⟩,⟨⟨(R Z974 u52 52),(R Z4152 u114 114),(R Z974 u52 52),(R Z974 u52 52)⟩,Z1784,Z2477,Z3656⟩⟩⟩,⟨⟨⟨⟨Z35,Z3756,Z35,Z35⟩,Z1035,Z1839,Z2621⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3931,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1294 u25 25) u58 58),Z2059,Z2838⟩,⟨⟨Z566,Z4006,Z566,Z566⟩,(R Z1478 u125 125),Z2269,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨⟨(R u65 Z824 65),Z4108,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1644 1),Z2392,Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3791,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1091 70),Z1889,Z2680⟩,⟨⟨Z424,Z3952,Z424,Z424⟩,(R u91 Z1354 91),Z2135,Z2858⟩,⟨⟨Z619,Z4026,Z619,Z619⟩,Z1516,Z2317,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z866,Z4124,Z866,Z866⟩,Z1707,Z2421,Z3509⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3862,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1153 71),(R u70 Z1946 70),Z2742⟩,⟨⟨Z469,Z3970,Z469,Z469⟩,(R u91 Z1404 91),(R (R (R Z2191 u41 41) u44 44) u59 59),(R u121 Z2943 121)⟩,⟨⟨(R u70 Z673 70),Z4045,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1564 96),Z2353,(R u96 Z3306 96)⟩,⟨⟨(R u91 Z926 91),(R Z4140 u114 114),(R u91 Z926 91),(R u91 Z926 91)⟩,Z1754,(R Z2457 u44 44),Z3613⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3911,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u96 Z1207 96),Z2005,Z2806⟩,⟨⟨(R u91 Z519 91),Z3988,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u96 Z1420 96),Z2253,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z729 71),Z4080,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1618 96),Z2374,Z3341⟩,⟨⟨Z978,Z4156,Z978,Z978⟩,Z1795,Z2484,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3712,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z986,Z4161,Z986,Z986⟩,Z1803,(R u121 Z2528 121)⟩,⟨⟨(R u71 Z312 71),Z3920,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1252 121),Z2034,Z2813⟩,⟨⟨Z544,Z3995,Z544,Z544⟩,Z1456,Z2258,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨Z752,Z4085,Z752,Z752⟩,(R u96 Z1626 96),Z2380,Z3373⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3762,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1045,Z1848,Z2630⟩,⟨⟨(R u65 Z396 65),Z3937,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1309,(R u121 Z2093 121),Z2844⟩,⟨⟨Z577,Z4011,Z577,Z577⟩,Z1487,Z2274,(R (R Z3210 u118 118) u122 122)⟩,⟨⟨(R u65 Z835 65),Z4113,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u65 Z1679 65),Z2409,Z3430⟩⟩,⟨⟨⟨Z164,Z3820,Z164,Z164⟩,Z1110,(R Z1901 u69 69),Z2691⟩,⟨⟨Z437,Z3959,Z437,Z437⟩,(R (R u91 Z1371 91) u123 123),Z2154,Z2890⟩,⟨⟨Z633,Z4032,Z633,Z633⟩,(R u96 Z1522 96),(R Z2327 u125 125),Z3295⟩,⟨⟨(R Z894 u114 114),Z4129,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1724,Z2429,Z3545⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3875,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1184 u32 32),(R u7 Z1978 7),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨Z481,Z3975,Z481,Z481⟩,(R u91 Z1409 91),Z2201,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z686,Z4053,Z686,Z686⟩,(R u96 Z1570 96),Z2360,Z3311⟩,⟨⟨(R u91 Z935 91),Z4145,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1773,Z2463,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z998,Z4165,Z998,Z998⟩,(R (R Z1824 u44 44) u52 52),(R Z2537 u114 114)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3924,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1260 121),Z2042,Z2824⟩,⟨⟨(R Z553 u44 44),Z3999,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1462,Z2262,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u96 Z777 96),Z4089,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1633 96),Z2384,Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3780,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1055 u69 69),Z1852,(R Z2641 u123 123)⟩,⟨⟨(R u65 Z405 65),Z3943,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1318 u122 122),(R u121 Z2102 121),Z2849⟩,⟨⟨(R Z601 u5 5),Z4015,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u96 Z1508 96),Z2303,Z3246⟩,⟨⟨Z847,Z4117,Z847,Z847⟩,(R u65 Z1685 65),Z2413,Z3439⟩⟩,⟨⟨⟨Z190,Z3830,Z190,Z190⟩,(R u7 Z1129 7),(R u6 Z1923 6),(R Z2695 u114 114)⟩,⟨⟨Z451,Z3963,Z451,Z451⟩,Z1375,(R Z2164 u122 122),(R Z2906 u118 118)⟩,⟨⟨(R u6 Z651 6),Z4038,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1532,Z2332,(R u96 Z3299 96)⟩,⟨⟨Z898,(R Z4133 u114 114),Z898,Z898⟩,(R Z1743 u114 114),Z2433,Z3568⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3897,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1193,(R u71 Z1994 71),(R u54 Z2758 54)⟩,⟨⟨(R u91 Z503 91),Z3979,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u96 Z1413 96),(R Z2219 u123 123),Z3095⟩,⟨⟨(R u7 Z706 7),Z4058,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1575,Z2365,Z3320⟩,⟨⟨Z947,(R Z4149 u114 114),Z947,Z947⟩,Z1778,Z2469,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1003,Z1832,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3928,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1291 u25 25) u58 58),Z2049,Z2835⟩,⟨⟨Z557,Z4003,Z557,Z557⟩,Z1471,Z2266,Z3158⟩,⟨⟨Z787,Z4105,Z787,Z787⟩,(R u96 Z1637 96),Z2388,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3786,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u54 (R u6 Z1077 6) 54),Z1883,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z412 65),Z3947,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u91 Z1349 91),(R u121 Z2109 121),Z2855⟩,⟨⟨Z612,Z4023,Z612,Z612⟩,Z1512,Z2309,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z858,Z4121,Z858,Z858⟩,Z1698,Z2418,Z3477⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3859,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1148 71),(R u70 Z1938 70),Z2700⟩,⟨⟨Z463,Z3967,Z463,Z463⟩,Z1395,(R Z2169 u122 122),Z2910⟩,⟨⟨(R u70 Z667 70),Z4042,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 (R u91 Z1561 91) 96),Z2340,(R u96 Z3303 96)⟩,⟨⟨Z911,Z4137,Z911,Z911⟩,Z1749,Z2444,Z3603⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3904,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u96 Z1200 96),(R u71 Z2002 71),(R u54 Z2770 54)⟩,⟨⟨(R u91 Z510 91),Z3983,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1417,Z2250,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z723 71),Z4062,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1615 96),Z2369,Z3335⟩,⟨⟨(R Z975 u52 52),Z4153,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1786,Z2479,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3758,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1037,Z1841,Z2623⟩,⟨⟨Z368,Z3932,Z368,Z368⟩,(R Z1295 u58 58),Z2060,Z2839⟩,⟨⟨Z569,Z4007,Z569,Z569⟩,(R Z1479 u125 125),Z2270,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨(R u65 Z828 65),Z4109,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u65 Z1670 65),Z2394,Z3417⟩⟩,⟨⟨⟨Z141,Z3792,Z141,Z141⟩,(R u70 Z1095 70),Z1890,Z2681⟩,⟨⟨Z425,Z3955,Z425,Z425⟩,(R u91 Z1360 91),(R (R (R Z2138 u41 41) u44 44) u58 58),Z2859⟩,⟨⟨Z622,Z4027,Z622,Z622⟩,Z1517,Z2320,Z3291⟩,⟨⟨Z872,(R Z4125 u114 114),Z872,Z872⟩,Z1710,Z2422,Z3510⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3863,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1155 71),(R u70 Z1949 70),Z2745⟩,⟨⟨Z472,Z3971,Z472,Z472⟩,(R u91 Z1405 91),(R (R (R Z2193 u41 41) u44 44) u59 59),(R u121 Z2944 121)⟩,⟨⟨(R u70 Z674 70),Z4046,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 (R u91 Z1565 91) 96),Z2356,Z3307⟩,⟨⟨Z928,Z4141,Z928,Z928⟩,Z1760,(R (R Z2458 u44 44) u64 64),Z3620⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3912,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1212,Z2011,Z2807⟩,⟨⟨Z522,Z3991,Z522,Z522⟩,Z1421,Z2254,(R Z3103 u123 123)⟩,⟨⟨(R u71 Z730 71),Z4081,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1620 96),Z2376,Z3351⟩,⟨⟨Z981,Z4157,Z981,Z981⟩,Z1796,Z2485,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z987,Z4162,Z987,Z987⟩,(R (R Z1820 u44 44) u52 52),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z313 71),Z3921,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 (R u91 Z1255 91) 121),Z2038,Z2815⟩,⟨⟨(R Z550 u44 44),Z3996,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1457,Z2259,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R Z760 u32 32),Z4086,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1627 96),Z2381,Z3375⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3763,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1048,Z1849,Z2632⟩,⟨⟨(R u65 Z399 65),Z3938,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1312,(R u121 Z2096 121),Z2845⟩,⟨⟨Z578,Z4012,Z578,Z578⟩,Z1488,Z2275,Z3211⟩,⟨⟨(R u65 Z837 65),Z4114,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u65 Z1681 65),Z2410,Z3433⟩⟩,⟨⟨⟨Z187,Z3823,Z187,Z187⟩,(R u7 Z1116 7),Z1905,Z2692⟩,⟨⟨Z440,Z3960,Z440,Z440⟩,(R (R u91 Z1372 91) u123 123),Z2156,Z2892⟩,⟨⟨(R u6 Z644 6),Z4034,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1523 96),(R Z2328 u125 125),Z3296⟩,⟨⟨(R Z895 u114 114),Z4130,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1730,Z2430,Z3546⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3880,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1187 u32 32),(R u71 Z1988 71),(R Z2752 u125 125)⟩,⟨⟨(R Z495 u27 27),Z3976,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u91 Z1410 91),Z2203,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z691 7),Z4054,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u91 Z1571 91),Z2361,Z3317⟩,⟨⟨Z937,Z4146,Z937,Z937⟩,Z1774,Z2464,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z999,Z4166,Z999,Z999⟩,(R (R Z1825 u44 44) u52 52),(R u54 Z2560 54)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3925 u114 114),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 Z1261 121),Z2043,Z2830⟩,⟨⟨Z554,Z4000,Z554,Z554⟩,Z1465,Z2263,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z778,Z4102,Z778,Z778⟩,(R u96 Z1634 96),Z2385,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3782,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1057,(R Z1875 u5 5),(R Z2642 u123 123)⟩,⟨⟨(R u65 Z408 65),Z3944,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1319 u122 122),(R u121 Z2104 121),Z2850⟩,⟨⟨(R Z604 u5 5),Z4016,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u96 Z1509 96),Z2304,Z3247⟩,⟨⟨Z849,Z4118,Z849,Z849⟩,Z1687,Z2414,Z3441⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3831,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1142 71),(R u54 (R u6 Z1924 6) 54),(R Z2696 u114 114)⟩,⟨⟨Z454,Z3964,Z454,Z454⟩,Z1389,(R Z2166 u122 122),(R Z2907 u118 118)⟩,⟨⟨(R u6 Z653 6),Z4039,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1534,Z2333,(R u96 Z3300 96)⟩,⟨⟨Z899,Z4134,Z899,Z899⟩,(R Z1744 u114 114),Z2434,Z3569⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3898,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u96 Z1194 96),(R u71 Z1997 71),(R u54 Z2764 54)⟩,⟨⟨Z504,Z3980,Z504,Z504⟩,(R u96 Z1414 96),(R Z2220 u123 123),Z3096⟩,⟨⟨(R u71 Z714 71),Z4059,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1576,Z2366,Z3321⟩,⟨⟨Z951,(R Z4150 u114 114),Z951,Z951⟩,Z1780,Z2470,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3735,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1032,Z1833,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3929,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1292 u25 25) u58 58),Z2051,Z2836⟩,⟨⟨Z560,Z4004,Z560,Z560⟩,(R Z1476 u125 125),Z2267,(R u61 (R u54 Z3167 54) 61)⟩,⟨⟨(R (R Z814 u25 25) u49 49),(R Z4106 u114 114),(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R u96 Z1638 96),Z2389,Z3410⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3787,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1086 70),Z1884,Z2678⟩,⟨⟨Z417,Z3948,Z417,Z417⟩,(R u91 Z1350 91),Z2112,Z2856⟩,⟨⟨Z616,Z4024,Z616,Z616⟩,Z1513,Z2311,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z860,Z4122,Z860,Z860⟩,Z1701,Z2419,Z3489⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3860,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1150 71),(R u70 Z1940 70),Z2738⟩,⟨⟨Z466,Z3968,Z466,Z466⟩,(R u96 (R u91 Z1402 91) 96),Z2170,(R Z2911 u118 118)⟩,⟨⟨(R u70 Z668 70),Z4043,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1562 96),Z2341,Z3304⟩,⟨⟨(R Z919 u27 27),Z4138,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1751,Z2450,Z3608⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3906,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1202,(R u71 Z2003 71),(R u54 Z2771 54)⟩,⟨⟨Z513,Z3984,Z513,Z513⟩,(R u96 Z1418 96),Z2251,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z726 71),Z4078,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1616 96),Z2371,Z3337⟩,⟨⟨(R Z976 u52 52),Z4154,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1789,Z2482,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3759,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1039,Z1842,Z2624⟩,⟨⟨(R u1 Z370 1),Z3934,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1301,Z2061,Z2840⟩,⟨⟨Z574,Z4008,Z574,Z574⟩,(R Z1480 u125 125),Z2271,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u65 Z830 65),Z4110,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1673 65),Z2395,Z3422⟩⟩,⟨⟨⟨Z161,Z3810,Z161,Z161⟩,(R u70 Z1097 70),Z1892,Z2682⟩,⟨⟨Z428,Z3956,Z428,Z428⟩,(R u91 Z1362 91),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u54 Z2862 54)⟩,⟨⟨Z625,Z4029,Z625,Z625⟩,(R u96 Z1518 96),(R Z2323 u125 125),Z3292⟩,⟨⟨Z873,Z4126,Z873,Z873⟩,Z1715,Z2424,Z3512⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3864,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1156 71),(R Z1952 u118 118),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨Z473,Z3972,Z473,Z473⟩,(R u96 (R u91 Z1406 91) 96),(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u70 Z676 70),Z4047,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 (R u91 Z1566 91) 96),Z2357,(R u96 Z3308 96)⟩,⟨⟨(R u91 Z929 91),Z4142,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1763,(R (R Z2460 u44 44) u64 64),Z3635⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3916,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 (R u91 Z1246 91) 121),Z2019,Z2808⟩,⟨⟨Z527,Z3992,Z527,Z527⟩,Z1428,Z2255,(R Z3104 u122 122)⟩,⟨⟨(R u71 Z732 71),Z4082,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1622 96),Z2377,Z3352⟩,⟨⟨Z982,Z4158,Z982,Z982⟩,Z1798,Z2486,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3715,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z990,Z4163,Z990,Z990⟩,(R Z1822 u52 52),(R u121 Z2531 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3922,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 (R u91 Z1257 91) 121),Z2039,Z2817⟩,⟨⟨(R Z551 u44 44),Z3997,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1459,Z2260,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R u96 Z771 96),Z4087,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1628 96),Z2382,Z3376⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3775,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1051 u69 69),Z1850,Z2636⟩,⟨⟨(R u65 Z402 65),Z3940,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1316,(R u121 Z2098 121),Z2846⟩,⟨⟨Z579,Z4013,Z579,Z579⟩,Z1500,Z2276,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z840,Z4115,Z840,Z840⟩,(R u65 Z1682 65),Z2411,Z3434⟩⟩,⟨⟨⟨Z188,Z3828,Z188,Z188⟩,(R u7 Z1120 7),(R u6 Z1909 6),Z2693⟩,⟨⟨Z446,Z3961,Z446,Z446⟩,(R (R u91 Z1373 91) u123 123),Z2158,Z2903⟩,⟨⟨(R u6 Z648 6),Z4036,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1525,Z2329,(R u96 Z3297 96)⟩,⟨⟨(R Z896 u114 114),Z4131,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1741,Z2431,Z3563⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3881,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1190,(R u71 Z1991 71),(R u54 Z2754 54)⟩,⟨⟨(R Z500 u27 27),Z3977,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u91 Z1411 91),Z2214,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u7 Z695 7),Z4055,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u91 Z1572 91),Z2362,Z3318⟩,⟨⟨(R u91 Z939 91),(R Z4147 u114 114),(R u91 Z939 91),(R u91 Z939 91)⟩,Z1775,Z2467,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3721,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1001,Z4167,Z1001,Z1001⟩,Z1828,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3926 u114 114),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1269,Z2045,Z2833⟩,⟨⟨Z555,(R Z4001 u114 114),Z555,Z555⟩,Z1466,Z2264,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R u96 Z781 96),Z4103,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1635 96),Z2386,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3783,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u54 (R u6 Z1073 6) 54),Z1880,(R Z2644 u123 123)⟩,⟨⟨(R u65 Z409 65),Z3945,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1320 u122 122),(R u121 Z2106 121),Z2853⟩,⟨⟨Z609,Z4018,Z609,Z609⟩,(R u96 Z1510 96),Z2306,Z3257⟩,⟨⟨Z854,Z4119,Z854,Z854⟩,Z1693,Z2415,Z3471⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3854,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1144 71),(R u54 (R u6 Z1925 6) 54),(R Z2697 u114 114)⟩,⟨⟨Z457,(R Z3965 u114 114),Z457,Z457⟩,Z1390,(R Z2167 u122 122),(R Z2908 u118 118)⟩,⟨⟨(R u70 Z661 70),Z4040,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1555 u27 27) u32 32),Z2335,Z3301⟩,⟨⟨Z902,Z4135,Z902,Z902⟩,(R Z1745 u114 114),Z2435,Z3570⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3901,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1196,(R u71 Z1999 71),(R u54 Z2765 54)⟩,⟨⟨(R u91 Z506 91),Z3981,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1415,(R Z2221 u123 123),Z3097⟩,⟨⟨(R u71 Z717 71),Z4060,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u91 Z1578 91),Z2367,Z3331⟩,⟨⟨(R Z973 u52 52),(R Z4151 u114 114),(R Z973 u52 52),(R Z973 u52 52)⟩,Z1783,Z2473,Z3654⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3749,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1034,Z1837,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3930,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1293 u25 25) u58 58),Z2054,Z2837⟩,⟨⟨Z563,Z4005,Z563,Z563⟩,(R Z1477 u125 125),Z2268,Z3200⟩,⟨⟨(R u65 Z821 65),Z4107,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1639 96),Z2390,Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3789,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1089 70),Z1886,Z2679⟩,⟨⟨Z421,Z3951,Z421,Z421⟩,(R u91 Z1351 91),Z2117,Z2857⟩,⟨⟨Z618,(R Z4025 u114 114),Z618,Z618⟩,Z1514,Z2315,(R Z3262 u123 123)⟩,⟨⟨Z863,Z4123,Z863,Z863⟩,Z1705,Z2420,Z3498⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3861,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1152 71),(R u70 Z1944 70),Z2739⟩,⟨⟨Z468,Z3969,Z468,Z468⟩,(R u91 Z1403 91),Z2188,(R u121 Z2942 121)⟩,⟨⟨(R u70 Z670 70),Z4044,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1563 96),Z2342,(R u96 Z3305 96)⟩,⟨⟨Z925,Z4139,Z925,Z925⟩,Z1752,(R (R Z2456 u44 44) u64 64),Z3610⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3908,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u96 Z1204 96),(R u71 Z2004 71),(R u54 Z2777 54)⟩,⟨⟨(R u91 Z516 91),Z3987,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u96 Z1419 96),Z2252,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z727 71),Z4079,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1617 96),Z2372,Z3339⟩,⟨⟨(R Z977 u52 52),Z4155,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1794,Z2483,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3760,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1041,Z1846,Z2626⟩,⟨⟨(R u1 Z379 1),Z3935,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1306,Z2062,Z2841⟩,⟨⟨Z575,Z4009,Z575,Z575⟩,Z1481,Z2272,(R (R Z3208 u118 118) u125 125)⟩,⟨⟨(R u65 Z832 65),Z4111,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u65 Z1675 65),Z2399,Z3424⟩⟩,⟨⟨⟨Z162,Z3816,Z162,Z162⟩,(R u70 Z1100 70),Z1895,Z2683⟩,⟨⟨Z431,Z3957,Z431,Z431⟩,(R u91 Z1365 91),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u54 Z2875 54)⟩,⟨⟨(R Z627 u69 69),Z4030,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1519 96),(R Z2325 u125 125),Z3293⟩,⟨⟨Z876,Z4127,Z876,Z876⟩,Z1720,Z2425,Z3514⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3866,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1158,Z1958,(R (R Z2748 u118 118) u125 125)⟩,⟨⟨Z474,Z3973,Z474,Z474⟩,(R u96 (R u91 Z1407 91) 96),(R (R Z2195 u44 44) u59 59),Z3052⟩,⟨⟨(R u70 Z677 70),Z4049,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 (R u91 Z1567 91) 96),Z2358,(R u96 Z3309 96)⟩,⟨⟨Z931,Z4143,Z931,Z931⟩,Z1768,(R (R Z2461 u44 44) u64 64),Z3637⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3917,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 Z1249 121),Z2025,Z2811⟩,⟨⟨Z528,Z3993,Z528,Z528⟩,(R u61 Z1437 61),Z2256,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z739,(R Z4083 u114 114),Z739,Z739⟩,(R u96 Z1623 96),Z2378,Z3353⟩,⟨⟨Z984,Z4159,Z984,Z984⟩,Z1799,Z2487,Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
