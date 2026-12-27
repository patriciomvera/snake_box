import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2297677 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140754602934462) (lf 155653) (lf 155653)) (node (lf 56628003266595) (lf 136352864600136) (lf 56628003266595) (lf 56628003266595)) (lf 1153025970560958624) (lf 69825364418591)) (node (node (lf 647199) (lf 3326247) (lf 647199) (lf 647199)) (lf 4094009381) (lf 57729259970569) (lf 15369543845)) (node (node (lf 100615985488019) (lf 10201636888) (lf 100615985488019) (lf 100615985488019)) (lf 3422855189) (lf 7449862223) (lf 9150666052579048063144)) (node (node (lf 6375612447) (lf 13422960712) (lf 6375612447) (lf 6375612447)) (lf 103366643761306) (lf 999917878962077846) (lf 9372026984762097385646))) (node (node (node (lf 1089541) (lf 17249018097) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 126459138850916) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 4899512387) (lf 140202699612319)) (node (node (lf 401425) (lf 3162431) (lf 401425) (lf 401425)) (lf 4228259887) (lf 128107132035209) (lf 130857454854342)) (node (node (lf 7969714099905612644488) (lf 15436128358) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 279253966913945638) (lf 12396716465226540220432) (lf 62129722662957)) (node (node (lf 14966841503) (lf 17046839422) (lf 14966841503) (lf 14966841503)) (lf 16980091053) (lf 136903762043081) (lf 141303419347177))) (node (node (node (lf 1368199) (lf 3326217) (lf 1368199) (lf 1368199)) (lf 97318121824393) (lf 1026932878448541828) (lf 14832771233)) (node (node (lf 10134659219) (lf 3195211) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 14698537163) (lf 57731273269289)) (node (node (lf 120409073885339) (lf 11275395112) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136297) (lf 5839151171) (lf 16980484269)) (node (node (lf 3422871587) (lf 117659019165736) (lf 3422871587) (lf 3422871587)) (lf 12819325087) (lf 122610379350219) (lf 2072805))) (node (node (node (lf 9887797121271134814212) (lf 3277079) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11745468587) (lf 127008023060679) (lf 59930162520133)) (node (node (lf 30238247673875) (lf 3178861) (lf 30238247673875) (lf 30238247673875)) (lf 16174686381) (lf 14027432133) (lf 132506789404873)) (node (node (lf 6241361941) (lf 16107233392) (lf 6241361941) (lf 6241361941)) (lf 136901614182553) (lf 52232775720983) (lf 16175194343)) (node (node (lf 6778363941) (lf 138550679928886) (lf 6778363941) (lf 6778363941)) (lf 12819341489) (lf 12839492372788972978204) (lf 16980484317)))) (node (node (node (node (lf 548899) (lf 17249067261) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 125358687682646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5033730115) (lf 14967070927)) (node (node (lf 1433745) (lf 3260715) (lf 1433745) (lf 1433745)) (lf 11611234469) (lf 3837319128084159971336) (lf 61029942616103)) (node (node (lf 6715326495144419672198) (lf 12214902838) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4093943829) (lf 16040730831) (lf 9150666052578913616040)) (node (node (lf 4228112407) (lf 14630920282) (lf 4228112407) (lf 4228112407)) (lf 4094124061) (lf 8120901719) (lf 508967238281003056))) (node (node (node (lf 565253) (lf 3162371) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 139653278580836) (lf 1384489) (lf 1384489)) (lf 6778560579) (lf 14967087321)) (node (node (lf 1450129) (lf 3309887) (lf 1450129) (lf 1450129)) (lf 4228243495) (lf 8560262138234951729288) (lf 1071984270166769830)) (node (node (lf 7969822190145161560200) (lf 16644087928) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 279253416822489110) (lf 132505178595529) (lf 68726792429613)) (node (node (lf 10805829789) (lf 109961363914776) (lf 10805829789) (lf 10805829789)) (lf 34638576148527) (lf 14564270233) (lf 9445818464107210014928))) (node (node (node (lf 79790579942186610048679940) (lf 3260685) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128104984289417) (lf 56629748359235) (lf 999920078052524192)) (node (node (lf 1220629) (lf 3211601) (lf 1220629) (lf 1220629)) (lf 62125695688749) (lf 5167996997) (lf 66527500738633)) (node (node (lf 120409073868947) (lf 12483354682) (lf 120409073868947) (lf 120409073868947)) (lf 8120639513) (lf 6241804357) (lf 139104396091597)) (node (node (lf 11208532131) (lf 131952670539816) (lf 11208532131) (lf 11208532131)) (lf 17114325175) (lf 122060556427418) (lf 16712016089))) (node (node (node (lf 1286277) (lf 3277083) (lf 1286277) (lf 1286277)) (lf 102816082649251) (lf 127008023109831) (lf 486445941139456068)) (node (node (lf 47832447000599) (lf 3342703) (lf 47832447000599) (lf 47832447000599)) (lf 483379) (lf 15906480325) (lf 128108608430249)) (node (node (lf 12684861595) (lf 16912539772) (lf 12684861595) (lf 12684861595)) (lf 279256166205636650) (lf 52232641372183) (lf 140203907735783)) (node (node (lf 125905692565667) (lf 119859250413626) (lf 125905692565667) (lf 125905692565667)) (lf 12819308705) (lf 139103053766861) (lf 2089087)))) (node (node (node (node (lf 1597573) (lf 17249067257) (lf 1597573) (lf 1597573)) (node (lf 127004935774371) (lf 138552827412566) (lf 127004935774371) (lf 127004935774371)) (lf 6644359235) (lf 17114587351)) (node (node (lf 1695879) (lf 3244337) (lf 1695879) (lf 1695879)) (lf 12685025453) (lf 119311039013063) (lf 495453140528414790)) (node (node (lf 48932092846103) (lf 13422862408) (lf 48932092846103) (lf 48932092846103)) (lf 32988704571412) (lf 14966972615) (lf 16040681643)) (node (node (lf 10805829783) (lf 15436226662) (lf 10805829783) (lf 10805829783)) (lf 8389107757) (lf 66526426882073) (lf 508966138500743216))) (node (node (node (lf 1613957) (lf 3227907) (lf 1613957) (lf 1613957)) (node (lf 26940786647049) (lf 139653412798566) (lf 26940786647049) (lf 26940786647049)) (lf 6778626117) (lf 14967054545)) (node (node (lf 1812111379) (lf 3227973) (lf 1812111379) (lf 1812111379)) (lf 11879702699) (lf 1486230763086635074) (lf 66527500755045)) (node (node (lf 50029859659795) (lf 17046741118) (lf 50029859659795) (lf 50029859659795)) (lf 101167352037526) (lf 16174948557) (lf 16175177957)) (node (node (lf 10805813401) (lf 126454038577176) (lf 10805813401) (lf 10805813401)) (lf 69823216705567) (lf 1794139) (lf 9445818464106941382832))) (node (node (node (lf 6198790635083801870468) (lf 3211535) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560118005452542083208) (lf 56630687883331) (lf 1153042465383121056)) (node (node (lf 1946361877) (lf 3342685) (lf 1946361877) (lf 1946361877)) (lf 11216124826914795126800) (lf 7315529805) (lf 66528037642281)) (node (node (lf 981886983952621714) (lf 14362402902) (lf 981886983952621714) (lf 981886983952621714)) (lf 12416639129) (lf 6241689621) (lf 69826572574823)) (node (node (lf 1351717) (lf 102266795671606) (lf 1351717) (lf 1351717)) (lf 105015911309471) (lf 1810525) (lf 1153058409375531192))) (node (node (node (lf 1679517) (lf 3277089) (lf 1679517) (lf 1679517)) (lf 837765199746654370) (lf 8486466157489704943750) (lf 486445941139210276)) (node (node (lf 84023517438318590189256710) (lf 1105925) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3691405347) (lf 5436465223) (lf 136904835899593)) (node (node (lf 14832378013) (lf 10201735192) (lf 14832378013) (lf 14832378013)) (lf 279255615845777434) (lf 423386749323493398) (lf 140203907735727)) (node (node (lf 1026915284114751620) (lf 136351925076026) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 12685090993) (lf 1135028616763637916) (lf 8523595838)))) (node (node (node (node (lf 1335443) (lf 17249050873) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 131956025983066) (lf 100617059360931) (lf 100617059360931)) (lf 13624713411) (lf 122610245099727)) (node (node (lf 927837191354318982) (lf 3178813) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906349229) (lf 128106595147913) (lf 495452590436827174)) (node (node (lf 3246879176145877762056) (lf 14630821978) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 34638441930775) (lf 1712209) (lf 15973564586)) (node (node (lf 12819095707) (lf 16644186232) (lf 12819095707) (lf 12819095707)) (lf 12685107357) (lf 66526426767385) (lf 141303419363561))) (node (node (node (lf 319495) (lf 3350935) (lf 319495) (lf 319495)) (node (lf 3837174991453258285064) (lf 138555109113976) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 125907840344261) (lf 17248805025)) (node (node (lf 3422740499) (lf 3211591) (lf 3422740499) (lf 3422740499)) (lf 11745452199) (lf 13758980291) (lf 62129454243913)) (node (node (lf 102815008792731) (lf 1187975) (lf 102815008792731) (lf 102815008792731)) (lf 3825655849) (lf 745555) (lf 16980484325)) (node (node (lf 2617548835) (lf 139648178307096) (lf 2617548835) (lf 2617548835)) (lf 11732696719070832541726) (lf 423388948615282762) (lf 679987))) (node (node (node (lf 368657) (lf 3326223) (lf 368657) (lf 368657)) (lf 1342097980676988962) (lf 118210990497987) (lf 6913024067)) (node (node (lf 86321931657363) (lf 3318163) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849705) (lf 14027432139) (lf 136904835916005)) (node (node (lf 6241361947) (lf 15301927012) (lf 6241361947) (lf 6241361947)) (lf 136901614297241) (lf 50583038361620) (lf 69826572574767)) (node (node (lf 6778298403) (lf 125356540198966) (lf 6778298403) (lf 6778298403)) (lf 140200551833775) (lf 68725718605901) (lf 8389492796))) (node (node (node (lf 385041) (lf 3309861) (lf 385041) (lf 385041)) (lf 7315234859) (lf 40136939708425) (lf 15638241445)) (node (node (lf 118207768879251) (lf 1187845) (lf 118207768879251) (lf 118207768879251)) (lf 4094107699) (lf 6375989323) (lf 136905372803241)) (node (node (lf 8117414157133615939732) (lf 12215001142) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911211163) (lf 122060287959238) (lf 17114718415)) (node (node (lf 56627600613411) (lf 119860189937736) (lf 56627600613411) (lf 56627600613411)) (lf 855787295642878112) (lf 52232909938719) (lf 141304358887615))))) (node (node (node (node (node (lf 286727) (lf 1153061708313116862) (lf 286727) (lf 286727)) (node (lf 56628540137507) (lf 138551887888456) (lf 56628540137507) (lf 56628540137507)) (lf 1153024871049330848) (lf 12913148743045081579550)) (node (node (lf 647215) (lf 3162411) (lf 647215) (lf 647215)) (lf 7315234853) (lf 3837319128084159971396) (lf 1062977070777794724)) (node (node (lf 118208171532435) (lf 11274616837) (lf 118208171532435) (lf 118208171532435)) (lf 4094107685) (lf 14027448523) (lf 8855486620552901755048)) (node (node (lf 2080595991) (lf 14362001425) (lf 2080595991) (lf 2080595991)) (lf 104466155389082) (lf 122060220711062) (lf 1974385))) (node (node (node (lf 73733) (lf 17249018097) (lf 73733) (lf 73733)) (node (lf 8486285992611741450374) (lf 131956697071716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 55530236715075) (lf 140202699579599)) (node (node (lf 663569) (lf 3211583) (lf 663569) (lf 663569)) (lf 7449485359) (lf 8560262142083443769540) (lf 130857454854310)) (node (node (lf 7969822190145161576596) (lf 16107044869) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 279253966913945622) (lf 114912858317001) (lf 68727060930637)) (node (node (lf 8191210140627843104918) (lf 92369177608216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16980091037) (lf 119311441666201) (lf 132507057660081))) (node (node (node (lf 1630343) (lf 3178765) (lf 1630343) (lf 1630343)) (lf 128104984289447) (lf 1026932878649892996) (lf 17248755921)) (node (node (lf 10403094675) (lf 3244363) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 14698504387) (lf 66528037642341)) (node (node (lf 102815008776339) (lf 12214255623) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136281) (lf 5839151123) (lf 139104396091621)) (node (node (lf 6644097059) (lf 119858042454056) (lf 6644097059) (lf 6644097059)) (lf 17114325179) (lf 121510733373595) (lf 16913465572))) (node (node (node (lf 1286289) (lf 3162395) (lf 1286289) (lf 1286289)) (lf 102815948431523) (lf 118211393151171) (lf 59930162520101)) (node (node (lf 47830433718291) (lf 3309933) (lf 47830433718291) (lf 47830433718291)) (lf 16174686377) (lf 14832771277) (lf 132506789404841)) (node (node (lf 6241624093) (lf 16643981319) (lf 6241624093) (lf 6241624093)) (lf 1116994424628641944) (lf 48934106488855) (lf 17114734831)) (node (node (lf 88255274378863047984037892) (lf 139650191573046) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12819341473) (lf 14832853197) (lf 16980353213)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249067261) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811120685952352403462) (lf 126458199326806) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5570601027) (lf 17114587355)) (node (node (lf 1695889) (lf 3309867) (lf 1695889) (lf 1695889)) (lf 12684992683) (lf 3837319128084159954952) (lf 61029808365639)) (node (node (lf 7895918115861830975622) (lf 12482723845) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 32989107339300) (lf 13893198023) (lf 16040960203)) (node (node (lf 6375596055) (lf 15301640209) (lf 6375596055) (lf 6375596055)) (lf 8389107771) (lf 5973401625) (lf 4169459615997977296944))) (node (node (node (lf 1122437) (lf 3187075) (lf 1122437) (lf 1122437)) (node (lf 26940786663461) (lf 131956831289446) (lf 26940786663461) (lf 26940786663461)) (lf 5167980613) (lf 14967087313)) (node (node (lf 1712273) (lf 3350935) (lf 1712273) (lf 1712273)) (lf 7449468967) (lf 8560262142083443769480) (lf 130857387475110)) (node (node (lf 1269787) (lf 16912449541) (lf 1269787) (lf 1269787)) (lf 105015642742935) (lf 16174948559) (lf 13429734148748914294828)) (node (node (lf 10805829785) (lf 117657945423896) (lf 10805829785) (lf 10805829785)) (lf 34638576148511) (lf 16711884953) (lf 9445818464107210014896))) (node (node (node (lf 79791760533807327459983364) (lf 3293453) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 6789194545579406164104) (lf 47834058006599) (lf 1153043565163249824)) (node (node (lf 1677893651) (lf 3342673) (lf 1677893651) (lf 1677893651)) (lf 62125695688745) (lf 7315497035) (lf 66527500738601)) (node (node (lf 837756402579759250) (lf 13422362631) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279021593) (lf 6241804309) (lf 139104396091565)) (node (node (lf 11476967587) (lf 136350717116456) (lf 11476967587) (lf 11476967587)) (lf 17114325167) (lf 999920078253801626) (lf 16712016057))) (node (node (node (lf 1417349) (lf 3178785) (lf 1417349) (lf 1417349)) (lf 11745452195) (lf 7896134315035445444742) (lf 486445941139456036)) (node (node (lf 47832446984211) (lf 3252619) (lf 47832446984211) (lf 47832446984211)) (lf 417827) (lf 15906611405) (lf 136905372803301)) (node (node (lf 14832345243) (lf 17046683655) (lf 14832345243) (lf 14832345243)) (lf 279256166205636634) (lf 423386749323591750) (lf 132507192058063)) (node (node (lf 125905692598437) (lf 125356808634426) (lf 125905692598437) (lf 125905692598437)) (lf 17248542905) (lf 139103053766813) (lf 69826438225983)))) (node (node (node (node (lf 1204359) (lf 17249067249) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 139652339056726) (lf 100617059377319) (lf 100617059377319)) (lf 6644392003) (lf 14967038111)) (node (node (lf 1433759) (lf 3309873) (lf 1433759) (lf 1433759)) (lf 15906250925) (lf 128107132035271) (lf 495453140528414758)) (node (node (lf 3246879176145877778452) (lf 14362001413) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 32989107224596) (lf 16040714439) (lf 15973843146)) (node (node (lf 12819112095) (lf 16107044881) (lf 12819112095) (lf 12819112095)) (lf 8389107741) (lf 8120901705) (lf 141303419363565))) (node (node (node (lf 1105927) (lf 3260675) (lf 1105927) (lf 1105927)) (node (lf 2066251531580122365960) (lf 136355548954736) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 97926681079912863791333380) (lf 17248805081)) (node (node (lf 3422724115) (lf 3260741) (lf 3422724115) (lf 3422724115)) (lf 11879702695) (lf 1486237360290627659) (lf 57731273498697)) (node (node (lf 50031738707987) (lf 139271) (lf 50031738707987) (lf 50031738707987)) (lf 855785096552431766) (lf 16174948553) (lf 16980517101)) (node (node (lf 1319069) (lf 131951596797976) (lf 1319069) (lf 1319069)) (lf 69823216672815) (lf 52233044189211) (lf 9445818463007429755056))) (node (node (node (lf 7379382255801213173892) (lf 3244303) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560118009301034123400) (lf 56630687948871) (lf 6913040483)) (node (node (lf 1946361877) (lf 3162463) (lf 1946361877) (lf 1946361877)) (lf 11216124826914660876304) (lf 6241755205) (lf 62129453998121)) (node (node (lf 1286173) (lf 14630469639) (lf 1286173) (lf 1286173)) (lf 16711622839) (lf 50583441129540) (lf 62129856897103)) (node (node (lf 24741763391523) (lf 109963377180726) (lf 24741763391523) (lf 24741763391523)) (lf 140200551866551) (lf 6241869901) (lf 2072701))) (node (node (node (lf 1679533) (lf 3326241) (lf 1679533) (lf 1679533)) (lf 1417261) (lf 1646665) (lf 15906709733)) (node (node (lf 84023517546408279781031942) (lf 1089543) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3691405331) (lf 6376005711) (lf 136904835899561)) (node (node (lf 12684861589) (lf 11274616849) (lf 12684861589) (lf 12684861589)) (lf 105016045559979) (lf 423386199232135190) (lf 17114718439)) (node (node (lf 1026915284316102788) (lf 138550948364346) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 17248526521) (lf 1826911) (lf 69826371108926)))) (node (node (node (node (lf 1597587) (lf 17249050865) (lf 1597587) (lf 1597587)) (node (lf 127005338427555) (lf 136354072559706) (lf 127005338427555) (lf 127005338427555)) (lf 13624729795) (lf 140202699612375)) (node (node (lf 1187857) (lf 3195197) (lf 1187857) (lf 1187857)) (lf 8707709976289488486564) (lf 128107132035269) (lf 131407277777063)) (node (node (lf 101715094462613) (lf 15301640197) (lf 101715094462613) (lf 101715094462613)) (lf 34638307680279) (lf 62127843434569) (lf 1941613)) (node (node (lf 14966579355) (lf 16912449553) (lf 14966579355) (lf 14966579355)) (lf 16980091067) (lf 14564384969) (lf 132507192074449))) (node (node (node (lf 581639) (lf 3178761) (lf 581639) (lf 581639)) (node (lf 3837174995301750325256) (lf 139654620758136) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 918844288368394372) (lf 14832836817)) (node (node (lf 5570224147) (lf 3227975) (lf 5570224147) (lf 5570224147)) (lf 12819226795) (lf 14698520779) (lf 62129454243881)) (node (node (lf 120407194837147) (lf 10200743943) (lf 120407194837147) (lf 120407194837147)) (lf 3825655833) (lf 680003) (lf 15906676941)) (node (node (lf 2885984291) (lf 100066832859176) (lf 2885984291) (lf 2885984291)) (lf 11732696719070832476190) (lf 423388948615282714) (lf 6577340466))) (node (node (node (lf 630801) (lf 3162391) (lf 630801) (lf 630801)) (lf 1342104577880981547) (lf 127007083520195) (lf 6913024035)) (node (node (lf 85771907383428) (lf 3342687) (lf 85771907383428) (lf 85771907383428)) (lf 16174686383) (lf 13758980293) (lf 128108608659657)) (node (node (lf 4093911069) (lf 15435874311) (lf 4093911069) (lf 4093911069)) (lf 12416524441) (lf 50583441014804) (lf 69826438291535)) (node (node (lf 3020234789) (lf 126456051843126) (lf 3020234789) (lf 3020234789)) (lf 140200551833759) (lf 68725718605853) (lf 8389361724))) (node (node (node (lf 647185) (lf 3211559) (lf 647185) (lf 647185)) (lf 3288703013) (lf 48933703852103) (lf 15906676933)) (node (node (lf 100615985504407) (lf 1089553) (lf 100615985504407) (lf 100615985504407)) (lf 3825623061) (lf 7449731147) (lf 132506789159081)) (node (node (lf 1302559) (lf 12482723857) (lf 1302559) (lf 1302559)) (lf 104466222637226) (lf 999917878962077846) (lf 17114718383)) (node (node (lf 30239724216359) (lf 125357748158536) (lf 30239724216359) (lf 30239724216359)) (lf 1153025970829459632) (lf 69825364451407) (lf 141304358756543))))) (node (node (node (node (node (lf 286739) (lf 140203706269886) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 139651399532616) (lf 56628540203047) (lf 56628540203047)) (lf 1597507) (lf 12913288357382577569822)) (node (node (lf 9961593105864873607174) (lf 3195179) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7315365933) (lf 3837283095438648967176) (lf 1892455)) (node (node (lf 118209782145171) (lf 11275378728) (lf 118209782145171) (lf 118209782145171)) (lf 4094107669) (lf 14027448519) (lf 9150634525732254580904)) (node (node (lf 4228112411) (lf 14362484822) (lf 4228112411) (lf 4228112411)) (lf 1548349) (lf 1777753) (lf 62129856946225))) (node (node (node (lf 172037) (lf 2105593) (lf 172037) (lf 172037)) (node (lf 8486322024707362447494) (lf 136354743648356) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 5167947843) (lf 140202699579551)) (node (node (lf 1187977) (lf 3244351) (lf 1187977) (lf 1187977)) (lf 4228243499) (lf 7969930299079227113608) (lf 1071984270166769830)) (node (node (lf 7969822186296669536392) (lf 16107217008) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 252231819058266134) (lf 14027448525) (lf 68727060930605)) (node (node (lf 1318945) (lf 100065759117336) (lf 1318945) (lf 1318945)) (lf 1135011022429847708) (lf 136903762043033) (lf 141303419314385))) (node (node (node (lf 1122313) (lf 3195149) (lf 1122313) (lf 1122313)) (lf 128105521160359) (lf 1630279) (lf 14564335777)) (node (node (lf 10403111059) (lf 3342667) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715651750) (lf 981897982156300482) (lf 62129454227529)) (node (node (lf 120407194820755) (lf 12214919222) (lf 120407194820755) (lf 120407194820755)) (lf 3825541145) (lf 6107586627) (lf 132507057823949)) (node (node (lf 6644129827) (lf 125355600674856) (lf 6644129827) (lf 6644129827)) (lf 12819292335) (lf 122610245001371) (lf 2039929))) (node (node (node (lf 1417361) (lf 3195163) (lf 1417361) (lf 1417361)) (lf 11611234467) (lf 127007486173379) (lf 55531981545509)) (node (node (lf 30238650343447) (lf 3342701) (lf 30238650343447) (lf 30238650343447)) (lf 8855234388183685070992) (lf 15906513101) (lf 136904835915977)) (node (node (lf 10805813403) (lf 16644104312) (lf 10805813403) (lf 10805813403)) (lf 1531963) (lf 52232641470487) (lf 16175194319)) (node (node (lf 95119098552483) (lf 109963645616186) (lf 95119098552483) (lf 95119098552483)) (lf 17248542909) (lf 16980353243) (lf 139104127525053)))) (node (node (node (node (lf 1204357) (lf 141304358969585) (lf 1204357) (lf 1204357)) (node (lf 96218610196643) (lf 131955757547606) (lf 96218610196643) (lf 96218610196643)) (lf 6644342851) (lf 14967070879)) (node (node (lf 1302663) (lf 3178801) (lf 1302663) (lf 1302663)) (lf 15906218155) (lf 114912455614661) (lf 56631493189671)) (node (node (lf 7896026205551422750854) (lf 12483338298) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 32989107339284) (lf 14966972619) (lf 16040960171)) (node (node (lf 6375858207) (lf 15302008932) (lf 6375858207) (lf 6375858207)) (lf 68723570860077) (lf 66526426882121) (lf 508967238280806448))) (node (node (node (lf 1220741) (lf 3195139) (lf 1220741) (lf 1220741)) (node (lf 22542605918217) (lf 136354877866086) (lf 22542605918217) (lf 22542605918217)) (lf 55530505183301) (lf 17248805085)) (node (node (lf 1204243) (lf 3178821) (lf 1204243) (lf 1204243)) (lf 7449600047) (lf 8560262142083443753096) (lf 1908841)) (node (node (lf 50031738724379) (lf 16912523388) (lf 50031738724379) (lf 50031738724379)) (lf 104465954168998) (lf 14027432137) (lf 13429788193594314162220)) (node (node (lf 10805829785) (lf 119856968712216) (lf 10805829785) (lf 10805829785)) (lf 69823216705591) (lf 136903761928345) (lf 8892402629997261095088))) (node (node (node (lf 79791760605864921497911300) (lf 3326221) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560118009301034123428) (lf 56630151028807) (lf 1153043565163184288)) (node (node (lf 1677893651) (lf 3195229) (lf 1677893651) (lf 1677893651)) (lf 62125695672361) (lf 5436448837) (lf 57731139051561)) (node (node (lf 981871590655615122) (lf 13422878792) (lf 981871590655615122) (lf 981871590655615122)) (lf 11511308765289750265880) (lf 5570600981) (lf 9298240007367613317292)) (node (node (lf 11476983971) (lf 138549740404776) (lf 11476983971) (lf 11476983971)) (lf 17114325151) (lf 120960977551514) (lf 16711884985))) (node (node (node (lf 1679493) (lf 3211553) (lf 1679493) (lf 1679493)) (lf 12550791339) (lf 8486430125394151096454) (lf 468429893160960036)) (node (node (lf 47832447049751) (lf 3187075) (lf 47832447049751) (lf 47832447049751)) (lf 417811) (lf 8707854109071898132676) (lf 132506789388489)) (node (node (lf 10805813397) (lf 17046757502) (lf 10805813397) (lf 10805813397)) (lf 279256166205571098) (lf 423386749323591702) (lf 132507192058031)) (node (node (lf 774711505958748292) (lf 126456320278586) (lf 774711505958748292) (lf 774711505958748292)) (lf 12819243169) (lf 16980353229) (lf 8523726942)))) (node (node (node (node (lf 1335431) (lf 17249067249) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 125358956118106) (lf 127005338443943) (lf 127005338443943)) (lf 3615931174303144902723) (lf 17114587343)) (node (node (lf 1695903) (lf 3227961) (lf 1695903) (lf 1695903)) (lf 12684992677) (lf 114912455614601) (lf 468430992672604198)) (node (node (lf 3246879172297385738248) (lf 14362386518) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 1499191) (lf 16040845519) (lf 15973843114)) (node (node (lf 14966595743) (lf 16107315312) (lf 14966595743) (lf 14966595743)) (lf 11658900734477227884572) (lf 5973286937) (lf 132507192107217))) (node (node (node (lf 73735) (lf 3293443) (lf 73735) (lf 73735)) (node (lf 3837174995301750325284) (lf 138554572243056) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 125907571876035) (lf 14967054497)) (node (node (lf 5570207763) (lf 3342661) (lf 5570207763) (lf 5570207763)) (lf 12819243183) (lf 113813212455107) (lf 57731273498665)) (node (node (lf 10404224882845128286226) (lf 1187847) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465886920854) (lf 8855378520966094717072) (lf 16175177933)) (node (node (lf 1319065) (lf 136349643374616) (lf 1319065) (lf 1319065)) (lf 69823216672799) (lf 51133398278171) (lf 811091))) (node (node (node (lf 7379454313395251101828) (lf 3260687) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118009301034107016) (lf 98530627489893313900199942) (lf 6778806339)) (node (node (lf 204821) (lf 3211615) (lf 204821) (lf 204821)) (lf 11879702701) (lf 7315497029) (lf 66527500509225)) (node (node (lf 1946378261) (lf 14630838362) (lf 1946378261) (lf 1946378261)) (lf 101717107875993) (lf 50583441129492) (lf 62129856897071)) (node (node (lf 2751766563) (lf 117659958689846) (lf 2751766563) (lf 2751766563)) (lf 140200551866543) (lf 8389369947) (lf 68726792364093))) (node (node (node (lf 918828892453732484) (lf 3178789) (lf 918828892453732484) (lf 918828892453732484)) (lf 3020251173) (lf 44535120453701) (lf 130307766132933)) (node (node (lf 87421443301523) (lf 1106053) (lf 87421443301523) (lf 87421443301523)) (lf 3959840803) (lf 7449747535) (lf 128108474212521)) (node (node (lf 14832345237) (lf 11275477032) (lf 14832345237) (lf 14832345237)) (lf 105016045559963) (lf 122610110881991) (lf 16040911055)) (node (node (lf 1368103) (lf 139650460008506) (lf 1368103) (lf 1368103)) (lf 12685025441) (lf 52232909938767) (lf 69826371108926)))) (node (node (node (node (lf 1597603) (lf 17249050865) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 138553095848026) (lf 127005875298467) (lf 127005875298467)) (lf 111063963566275) (lf 122610245099679)) (node (node (lf 139273) (lf 3277117) (lf 139273) (lf 139273)) (lf 1433647) (lf 128107668906181) (lf 128108608413863)) (node (node (lf 119307817394327) (lf 15301910628) (lf 119307817394327) (lf 119307817394327)) (lf 30239992635415) (lf 62127843418185) (lf 68727060930661)) (node (node (lf 12819095703) (lf 16912621692) (lf 12819095703) (lf 12819095703)) (lf 139100906021037) (lf 16711885015) (lf 141303419363537))) (node (node (node (lf 1122439) (lf 3211529) (lf 1122439) (lf 1122439)) (node (lf 3837174995301750308872) (lf 139654889193596) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 8412634141899923931268) (lf 17248788697)) (node (node (lf 5570256915) (lf 3342663) (lf 5570256915) (lf 5570256915)) (lf 16040452267) (lf 120410416439491) (lf 66527500755017)) (node (node (lf 102814874558611) (lf 10201653272) (lf 102814874558611) (lf 102814874558611)) (lf 8120639543) (lf 679955) (lf 15906676909)) (node (node (lf 3422855203) (lf 102265856147496) (lf 3422855203) (lf 3422855203)) (lf 12819325111) (lf 414381199000682522) (lf 2072825))) (node (node (node (lf 630789) (lf 3211543) (lf 630789) (lf 630789)) (lf 1342104577746755618) (lf 118211393167559) (lf 13060754226330580041762)) (node (node (lf 85772108734596) (lf 3195235) (lf 85772108734596) (lf 85772108734596)) (lf 11879686313) (lf 14832738507) (lf 128108608659625)) (node (node (lf 6241394717) (lf 15436144742) (lf 6241394717) (lf 6241394717)) (lf 16711622825) (lf 1761367) (lf 69826438291503)) (node (node (lf 55528357437477) (lf 131953610063926) (lf 55528357437477) (lf 55528357437477)) (lf 9371806279240076607646) (lf 8389369933) (lf 68726725247036))) (node (node (node (lf 253959) (lf 3227943) (lf 253959) (lf 253959)) (lf 4094042157) (lf 44535120453641) (lf 15906676901)) (node (node (lf 118208171548823) (lf 1187973) (lf 118208171548823) (lf 118208171548823)) (lf 4094058533) (lf 6375989319) (lf 136904835670185)) (node (node (lf 2214846487) (lf 12483436602) (lf 2214846487) (lf 2214846487)) (lf 104466222637210) (lf 122060287959190) (lf 140203773452495)) (node (node (lf 56628003282983) (lf 126457259802696) (lf 56628003282983) (lf 56628003282983)) (lf 1153025970829459616) (lf 69825364451359) (lf 140754603065566))))) (node (node (node (node (node (lf 548883) (lf 141304359002353) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 119861129461846) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4765294659) (lf 14967070935)) (node (node (lf 1302673) (lf 3244331) (lf 1302673) (lf 1302673)) (lf 11879686315) (lf 3837319124235667931144) (lf 57731273482279)) (node (node (lf 118209782210711) (lf 12214255621) (lf 118209782210711) (lf 118209782210711)) (lf 3825508373) (lf 14966989007) (lf 9150666052579047833768)) (node (node (lf 6375596059) (lf 14630469649) (lf 6375596059) (lf 6375596059)) (lf 4094124077) (lf 5973401673) (lf 508967238281003088))) (node (node (node (lf 303109) (lf 2105585) (lf 303109) (lf 303109)) (node (lf 8486322024707295297670) (lf 138553766936676) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 55530505150531) (lf 9371950412022486253726)) (node (node (lf 1319057) (lf 3277119) (lf 1319057) (lf 1319057)) (lf 7449468971) (lf 8560226109437932765320) (lf 127558852591782)) (node (node (lf 7969822190145161576584) (lf 16643981317) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 279253966913847318) (lf 14027448521) (lf 68726792429645)) (node (node (lf 1297054836638056464) (lf 102264782405656) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 1564735) (lf 16711885001) (lf 132506789224625))) (node (node (node (lf 40134926082057) (lf 3244301) (lf 40134926082057) (lf 40134926082057)) (lf 128104984289445) (lf 47833655337027) (lf 1153043565163249872)) (node (node (lf 84672462880915) (lf 3178833) (lf 84672462880915) (lf 84672462880915)) (lf 1450033) (lf 1679437) (lf 62129454227497)) (node (node (lf 120409073901723) (lf 12482723847) (lf 120409073901723) (lf 120409073901723)) (lf 8120639529) (lf 6107586579) (lf 132507057823917)) (node (node (lf 3615787041520735256611) (lf 126455112319016) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 12819292319) (lf 122060556427466) (lf 17249018089))) (node (node (node (lf 1679505) (lf 3244315) (lf 1679505) (lf 1679505)) (lf 12550774955) (lf 127008023044291) (lf 59930162274341)) (node (node (lf 47830836387863) (lf 3285391) (lf 47830836387863) (lf 47830836387863)) (lf 450611) (lf 14832738501) (lf 136904835915945)) (node (node (lf 10537361557) (lf 16912449543) (lf 10537361557) (lf 10537361557)) (lf 34638710399019) (lf 47834326425623) (lf 16175194287)) (node (node (lf 125905424130211) (lf 117660227125306) (lf 125905424130211) (lf 125905424130211)) (lf 12819308721) (lf 14832853149) (lf 1153060608667254972)))) (node (node (node (node (lf 1335429) (lf 17249067257) (lf 1335429) (lf 1335429)) (node (lf 100616656707747) (lf 136353804124246) (lf 100616656707747) (lf 100616656707747)) (lf 5033746499) (lf 14967038159)) (node (node (lf 1433735) (lf 3211569) (lf 1433735) (lf 1433735)) (lf 11879686309) (lf 128106595147973) (lf 61029808136231)) (node (node (lf 1253401) (lf 13422362629) (lf 1253401) (lf 1253401)) (lf 30789681315860) (lf 16040714443) (lf 15906463915)) (node (node (lf 10805829787) (lf 15435874321) (lf 10805829787) (lf 10805829787)) (lf 68723570860061) (lf 48934106505241) (lf 508967238012370992))) (node (node (node (lf 1351813) (lf 3219847) (lf 1351813) (lf 1351813)) (node (lf 26940786663433) (lf 138553901154406) (lf 26940786663433) (lf 26940786663433)) (lf 6778593349) (lf 14967087265)) (node (node (lf 1543675923) (lf 3195205) (lf 1543675923) (lf 1543675923)) (lf 4058562945784431853606) (lf 1663051) (lf 62129454243941)) (node (node (lf 32437673615379) (lf 17046683653) (lf 32437673615379) (lf 32437673615379)) (lf 104465954168982) (lf 132505178579145) (lf 13429788191944442740780)) (node (node (lf 1319071) (lf 125354526933016) (lf 1319071) (lf 1319071)) (lf 69823216705583) (lf 1117012018962432152) (lf 9445818464107209818288))) (node (node (node (lf 110512261243017) (lf 3162383) (lf 110512261243017) (lf 110512261243017)) (lf 8560081976655523119240) (lf 56630687899719) (lf 1153043564894748832)) (node (node (lf 172051) (lf 3277149) (lf 172051) (lf 172051)) (lf 11215841098488869093392) (lf 6241787981) (lf 66528037642313)) (node (node (lf 981886983952629915) (lf 14362001415) (lf 981886983952629915) (lf 981886983952629915)) (lf 12416639145) (lf 6241853461) (lf 1957999)) (node (node (lf 93469629776035) (lf 139649252048936) (lf 93469629776035) (lf 93469629776035)) (lf 105015911309487) (lf 122060489179290) (lf 141303956185305))) (node (node (node (lf 1417373) (lf 3244321) (lf 1417373) (lf 1417373)) (lf 12550758563) (lf 8486466157489772093574) (lf 486444291670442020)) (node (node (lf 84022336846697872777953286) (lf 3219847) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959873587) (lf 1695823) (lf 132506789388457)) (node (node (lf 12684894365) (lf 10200743953) (lf 12684894365) (lf 12684894365)) (lf 270248416591036442) (lf 396364601467912214) (lf 140203907735759)) (node (node (lf 1026913085091496068) (lf 131953878499386) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 17248542897) (lf 16980353181) (lf 8523726910)))) (node (node (node (node (lf 1597575) (lf 2105599) (lf 1597575) (lf 1597575)) (node (lf 127005875314855) (lf 126458467762266) (lf 127005875314855) (lf 127005875314855)) (lf 13356277955) (lf 17114587295)) (node (node (lf 1695919) (lf 3277113) (lf 1695919) (lf 1695919)) (lf 15906218149) (lf 128107668906183) (lf 495453140528185382)) (node (node (lf 3246879176145877778440) (lf 14630469637) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 34638441930791) (lf 8781650092566125297862) (lf 15839346858)) (node (node (lf 10671579287) (lf 16643981329) (lf 10671579287) (lf 10671579287)) (lf 12685107373) (lf 8120901657) (lf 132507192107185))) (node (node (node (lf 188423) (lf 3326211) (lf 188423) (lf 188423)) (node (lf 3837138962656239321096) (lf 139654083887216) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 125907840311491) (lf 14966988961)) (node (node (lf 1812127763) (lf 3162439) (lf 1812127763) (lf 1812127763)) (lf 16040468655) (lf 13893214411) (lf 66528037642343)) (node (node (lf 10404368998033204142098) (lf 1105937) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1515577) (lf 712787) (lf 16175177901)) (node (node (lf 1335331) (lf 138548666662936) (lf 1335331) (lf 1335331)) (lf 11732412989545260630046) (lf 52232909905947) (lf 811059))) (node (node (node (lf 237585) (lf 3293455) (lf 237585) (lf 237585)) (lf 1400875) (lf 98531217785703672605851654) (lf 6778806307)) (node (node (lf 237589) (lf 3277151) (lf 237589) (lf 237589)) (lf 11879702697) (lf 7315628109) (lf 132506789404901)) (node (node (lf 4093878299) (lf 15301640199) (lf 4093878299) (lf 4093878299)) (lf 136901614297257) (lf 48384015106068) (lf 69826572574799)) (node (node (lf 55528088969251) (lf 119858981978166) (lf 55528088969251) (lf 55528088969251)) (lf 140200551866527) (lf 6241869853) (lf 8389492828))) (node (node (node (lf 253969) (lf 3227941) (lf 253969) (lf 253969)) (lf 4094009387) (lf 48933166964805) (lf 15638241477)) (node (node (lf 100615582834835) (lf 139269) (lf 100615582834835) (lf 100615582834835)) (lf 3959840787) (lf 5302214727) (lf 136905372803273)) (node (node (lf 14832607389) (lf 12214255633) (lf 14832607389) (lf 14832607389)) (lf 103916399583387) (lf 122609976533143) (lf 16040911023)) (node (node (lf 30239321546787) (lf 117661166649416) (lf 30239321546787) (lf 30239321546787)) (lf 17248526513) (lf 69825364451415) (lf 141304358887647)))) (node (node (node (node (lf 873787397950718084) (lf 2105597) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875364007) (lf 139652607492186) (lf 127005875364007) (lf 127005875364007)) (lf 1613893) (lf 140202699612367)) (node (node (lf 270353) (lf 3309885) (lf 270353) (lf 270353)) (lf 3288719399) (lf 128107668971721) (lf 131407143297191)) (node (node (lf 6789122479188201341064) (lf 15435874309) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638307581975) (lf 12396576851988690042896) (lf 62129722662989)) (node (node (lf 14966579351) (lf 17046683665) (lf 14966579351) (lf 14966579351)) (lf 139100906021021) (lf 14564384921) (lf 132507191877809))) (node (node (node (lf 1237127) (lf 3227913) (lf 1237127) (lf 1237127)) (lf 101716168335525) (lf 1026930679425286276) (lf 14832836769)) (node (node (lf 3025491222364862709779) (lf 3162443) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12819226791) (lf 13893198019) (lf 66527500754985)) (node (node (lf 120407060603027) (lf 11274616839) (lf 120407060603027) (lf 120407060603027)) (lf 31339772715033) (lf 6107619411) (lf 16980484301)) (node (node (lf 6644080675) (lf 109962437656616) (lf 6644080675) (lf 6644080675)) (lf 12819325103) (lf 423388398255423514) (lf 2040037))) (node (node (node (lf 630829) (lf 3227927) (lf 630829) (lf 630829)) (lf 102816082665643) (lf 127007486189767) (lf 1876069)) (node (node (lf 1237015) (lf 3228003) (lf 1237015) (lf 1237015)) (lf 132503030833321) (lf 15906480331) (lf 136905372803303)) (node (node (lf 4093878293) (lf 16107044871) (lf 4093878293) (lf 4093878293)) (lf 16711622809) (lf 48934106587159) (lf 13503521126143398363182)) (node (node (lf 6778331173) (lf 136351656640566) (lf 6778331173) (lf 6778331173)) (lf 12819341497) (lf 8389369885) (lf 17249050845))) (node (node (node (lf 385055) (lf 3309863) (lf 385055) (lf 385055)) (lf 7315267629) (lf 44535120437257) (lf 130307497435301)) (node (node (lf 118209782161559) (lf 10200743941) (lf 118209782161559) (lf 118209782161559)) (lf 4094058517) (lf 7449731143) (lf 9150666052579048063176)) (node (node (lf 4228128799) (lf 13422362641) (lf 4228128799) (lf 4228128799)) (lf 855787295844155546) (lf 118761685827734) (lf 140203773452463)) (node (node (lf 56628540153895) (lf 131954818023496) (lf 56628540153895) (lf 56628540153895)) (lf 1153025970829394080) (lf 69825364418639) (lf 140754603065534))))))
set_option maxRecDepth 524288 in
private def p2297677 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e925f4c1df152518b620f84a48c5318a4308862c97cf077c3364be5966a1c4a5f1c46113212f8622a8aa1954202125ebc0d5061d2f3e3298a8a8fcb077c185462d934218a430389890c5a2f3c2f985d10152029c5eb87e515d60ffa5efc7330f652f7607f8bdb86a2049a5ecc59716d92f5e29c85f317ad2f4e05380a5066e0d245e94bd78b721fb42578bd58e9e1c4a5e9c97117a303fc0934bcf8c52019c03186070be12eee222856a975f14dc5b74629930a174405380a50c522ebc5dd89990b122f365c98bcb819204845e4c0d512e12f1e09389708e871ec43d987690e862644358898c978b16245ba4bc396ea25c25ddc985014a2ebc0538bbb024e2f064b8858b177f17445ba4bbd870a1f6a5ddc9850ba22edc1af89709773077c1874bb78b162dd25dac7bd13312ece06f8baa975f037c4c285370be62ecc5d78998976717cc06f89850a6e2ecc4b8858b0ad92ece05380a500c623f45d980f706b2036c0944bb3814e02940438939021a03041af812897631dcc3ff4baf8b1215b25d6c589175714dc2b64ba981d215b25d3c4ab13012e9605580a90ec62e8e39987ae9743161405580a7101e169c32689810ba22e7e2178552973b0e141854b9b8ba219325ccc60b0c992e5e29b8552972b11142534b938a6e15525c8c21d0d552e3e10e86a6971b113c34a4b8b885a19a25c4c54110552e1e29d853d14bd2e1649a88f9013603340698a5e94f30b9c192482d91de20b2417c82f085229e2534ca6901092e0e074856e970303a41924b698152029c19e8b6896ff03441864add81aa2b725bec37b12f92dee37486a096f3210c0304b6b815602a435686c316d52dde2f9864c96eb14dc5b64b738d922d92531c3a706f520ae4158a6296e30e9c1c283fe96df113c2b54b6996d225e25b6c0d50aa92dae3d9899496d30f242004b6781aa0c325b2c42f0cd12d8e47688be96c3106426d8440963b14c458e4b5f869e085c1294ac387462b0a5aec76d16b7086c3514b59869e0cb25abc1b30bde192a5aac7fd10020f345484b3788d22cda5a9c4e708812d463b687b0969f029c05589850b3a193a5a6c3451697011c08c4b49832206741ff4a778bd629da5a3c3c910012d161ad8b43836a049a5a0c5a90c9d2cfe22f86a0967b1d843504b3b85c60fea567c33d159d2ce63d982b70f512cde3b586a0966b1d3c3f64b3383ea1aaa598c58915c12cbe0fa8320965b07d4198480d8ec62032595c7510fd92ca6013802506252c9e04283b715e3215447388a6913723bc44d4ac5889e1a42088c11115e2249c1a48027004a0c3c3dc8ac495ff13cc57f48d391da234a42cc8db1073021441c885896070e2c1b54af195e204445704af19226037c578859d066e2c0c19d890695e3244c2ce891301be009c0128af1159a241a592cacf120d2afe2f98abe8223162c0884b2182920e0a088c11116411d163a2807495e30d4c58141119226037c0888af1120d2c8e3ad87ec95e32bc4591891e95e316142bf846115e12c8e2c28b0306ae240c3df891b0d6a2ae2088c111159d2c862cb8926963f11842bf4b1d8e8a1eca57cc74915f12c6e32987ba96331d4458bc6530d212c5632986949627194c3a886af0d252c461de832e961f085c3514b0d87a60df2585c75d0fdd2c263be87fc960f11843504b05847207d419a4b0391f223c42be857f06620cbc0d0851116030afc04c4aff89ea1fb257ec59b0af92bee303857c95f31d2c03a4af78c22200257ac4610b012bce177832090c723b44314af18b2a243a577c7f10a021fba428c085026e2144432c8ef10c92bb638e86af15252bae1d387f095d315ac27f87ec95cf1d5c3f64ae585c61002571c6090982172a570c029004a2b7256fc7790ff92b7629b855695b7186426085ce95b30e6c1be4ad78be61fb256ac7690ffd2b4e10b833095a317cc3f84acf804e0094566c2e7061d2b2e30e858295931d8c3fe4ac78986173a562c029004a155a561c3a100e92b0648d8ab9123d2afe2228582957b1d443f74ab98ca62ae255dc7b50aad2ae601480270cd92ade30d8582956b20ac441825895670aac3f7487d91d621f2558c7610d451aa63b486a8955f1ee42ab4aad804e00941874aab88a615ac280869095531efc48d4aa78c26193a552c4610d4d2a8e013802304792a8642988bb91d622ea54fc53f0bea114c2b54a9d8a72155a54dc8170b361844327488991ce222254cc2e907160c2a54bc2e706720c3a54ac42f0cd92a4e329866a9523144c1618098901b20343fe4a8f898609bc00f4a8d89be1732545c1ff0d252a263b788070ff92a1e07680eb149d2a1609c837c950705242e44a8187820df253fc0e9064529f621785870aa529ee0ff832094f320b40054a5d8016078452e4a778bd201d253ac3d5070529ce1cf8a5894e31c5438c829909be01d2537c5a30afd29b615f81ce94d71dec38a4a6990a2299e0308845905e2112532c82b019e298e414800a94c3035c52fc00b14bb018441488ed1085296e361866a94b31d0439f807494af130430f85c694ab0eb43f74a5388c215e2528c4bd0839293e1018205149b002c042882d11de2142525c8510109292620c8712948f03fc2bf4a45842e1a9a521c9d30b1a2752520ca41144a28b43578a329483290451086b71445290635886c3145528fe0a5800d00e9) (q (ReplayFast.packedGroup 6 0x21265dc60b100132e62f98800996f113c6314cb585060c2a659c3930fb532c615682ab064132be0688393061932b60f58267053532ae173833d19530e4c3ed8ca782c20c32652c50b0e25212e03088d91095328e2fb8ca18a7e15aa64fc7b50cd132760ba86488c8b19143d94c9b8f5613943d84c99858e1e4264bc1b307fd32563038578905b20b40054c938d2e037c2228580908b0b3c0308845111d22c647588b099230a8414f8320991f09b41bd48af91de22ba646c6fd0b5a1f42644c74f0fd63222645c0c302ce036a644c571088a1a92643c04f023d321622286a099070b9c19d83249903013c2564c7f8ee6201263ec74f0d4131ee0fa832498f3080c32d869298ef1f6463ac71b0d052bc63a98755010a2bc41dd4c738dfa16843e84c7184de0dea637c61b1009318e631869098db0e143ec4c6b8e3a1f62634c82518cf1bf43e84c658e621ccc3e14c638f6a15ba630c8270a661ec23a3c38306f605a453847458e8e1d1245bc8ed116d317e10b832c98bb0bbc1d6836a98b7087419a4c59889e15c262bc3b518ab18043f84c5381d2163c2b74c518bda17bc03a4c4f89e215aa626c6b10d29312e1e380fb065d31263298b64960301045804c478ee20f543ff4c4585b21dc43d84c438a722e7a60ec2e905ce2742604c3db0c4a2002427c8ed109d055e4c88c2b133a055c4cc898d0fbe174429b85890aa610bc4c087d70e3a26543708c1c97cf0214077885511ce21825e1c2e906152e9e06f856e97430f4c19a4b4f81560294222844f18112c6639887b282af1f7c0ab89910c5202ac05285d10f7e26345a789a1174218f43e38821132a1abc58c8445089e2e9a5d0c0ab014e193c2c285ab17852d3e3df898d0a6e02ac053880f1742193a0abcb4f0156029447e806702ae26042d384ab095a116c3df844082af1f7c0ab85e5133a2d3c2ae80ab0152019449c808b00ce17442398be70ec226545f78c398f7e26325f3c6a108d6130c38987bf0e9a20843d84b4f8fbe174436c86e5131a260429b8a7c8fbf1f7c4cc8629104a2d3a421c6530d6a2f9a3efc9850fbe30e44218c41904e265261ccc39134226744218995015602a405385d1187f1f5c3ed871b070a1ebc3a78c35986a1fba3f1c0ab01521c6c3f14c298aa61b5c6144ba385ce0cf419147e38ec21eba3efc9850fc6210c4ca87df17451f8e4c28c39134230f405480a70fbe1f8c1ff4c3d874e1fba61dc0df0b0530e642189950c5230de4098ac8986b0e9c1ff4c2781aa156a5e9c34f0805210e0ab85e5108618a42e8899d0c7a166c2cf8971184e26445e989710f8a02a4053808711fa24e4033897906861f5c3ed8bef0e360e144c68c2d08760b9c06a830f03a2100c34186dd06c530b600d84670212160a613c5d117a625e41a180a9014e0b9c06a8bfb061a25f41c283ff074e0f0c55e89a097a702a40538bfb12fa1f6c1c283bd07fd2a3e329871d16c9210e0ab86290ba230ac6138c2d132215f407f89710af2111408280df133a210c47e893917a62fec4be8c3504de2a3c00f85cf08b20de44c0859901aa2f6408a87b5008e1a544ba81f516b130d64ce8bd90f6a1f5c348871b185f1d3c38a4c2d984e18a42be80ff12e2041406f8579185626743e288fd1272174423084671302007c2cc821d17a62fec4be826f039e1f0c06a81e7022a011c4ba4c279856267431485d1185a30bc4c8857908ce25e419e8c26986710bc2ad4c2781be25e447e89390fb60e145fd82e712fa0c8c1d3837b184e09bc07c801e985f30b4615899d108618a42e88579185e268431480ab014e30c640b864e985f11144bc80a9014e1d443ed86970fde29541c281ff074e25f44ba8c2706b60fe2616c6290af930ae2f28156985310bc4c64c27810e24e408480c506f930963db86909847035408948438d9e210c4c041578c5202ac053806300ce055c2f88c21903e193a5d1c0ab01522e8a60fc6af1631307605580a90e361d843d64c1b90422fbc4ca4c1984221a8a60ac7510d212f8e0238238908702ac05286ad0d6e2f8c25547438b26154a0abc98900c6019c2e88157130a166c2f889810a721d0c4214c13883e154a3a1c585173d055e031806702ae26643de85f082af262431e862900c6019c2e881570bee26842f88743181625e25fac6ed0f651d0e4c485f7134217e42fa853f0b0a2e4c2a98c1316d21d0c60a83a710061d3c5fa8569182f0c7c34b4bf58b0a24d404d88f90ade113c22889810b5225c40668a4f17e930562c28935013623e460a856f064e0c8c22882f3149d305649a809b11f215a407489710b5226042108a870d2a1edc19047438e861adc4ca4b69866e2da2429c85301092f26227856e917f037c08f4157931214fc2c285d102ae2e4c2a98bc90b52260421788438f8226320abc9890a7e16142b5809b11f217444ce87d70fb616e42dd84cb02ae0a1427b840f00c2210c47688bf0961304e4c88c118ee61ff25d1c74f17451d0e05580a90d5a1d0a607c6ef12e9303620784b09817202c5a34c09894a2602603c0df0645301613783829807173c600c71107052ffe29f8ba897fb0d4c2004bf997f225d25fdc38b0fb52fe65af899097ef02ac05487630f612fd619287b70d252fce3c0871297e31c6c3eb4bef8e3a1f5a5f6c0a7014a03fc1ac812697d70b9c1854ba5900e) (ReplayFast.packedGroup 6 0x15f42bf832f0662186434e83c5002a088a6cac04b0471364e29b8a129b2303fc58fc5a3163d363e10e84691ad9363641c8853117a217c07780cf08ae362e21785569b1300d401c82389b0f0274050823c9b0b10bc36685530f6a2a526c1c2a3055608d26c0c7c112ad35fe3e0898a9afb10343dd4d7b8f8228926bcc53d019e1552212c53b084a154a68dc3231962346c0784bed92f225c45f689849aef10bc3384d7586be0d4c4d24ab5956a2de26b9c2650e2935c6174838901ae0c326b7c19507fd35b600b8013008135ae023823a9ad32ccc11c4d6790ca220c12c836f016204da6b2c0470915358e0ef8bc29ac3077c3384851946a1d4451742a7854e21426afc74f15ad357632c8d5b8cb629326acc41f0aad355e3e08a149aab0d1c698c2e91a61354e3e08a1c9aa30c3c2a6c7b50a9a19b26a7c75114a935360ea81db170d352e3de8a1a9a9314ec29e882a9a8f1f044e24d4581fe048a6a1c0d51345151e2a388309a8313ec534472d8e5a01844724d3f99e226ea69ec98f12b629a269dc0ff0af934e62a287ba9a6f07f40fc8a4c9a6b07443414d3381fe0cba698c38703b60c2a697c23d047606e41054d2d875a0c8a695c51308d534a6165878e9a4f0ec41d78a689a4b1c6c5f44d238266297a690c85d01dd2a8601d83af0fda13fc550845689ef16ec27b85b89a3f262400b8013002a2362005c433001622d2456c41109e215542a980cf08ea13344564d1585d21eea45bcd15026913de2b5856d09ee060c3dd813505d620c443344f78ca6195c27b48ad886622b445b882b0cb6115a68ec3af17cd346e42f88529a331ef44e644f7807613dc22b800b1179345e21885529a2b21945254d138a7215b2688c347067a26ea687c6230c4a005a686c5070a2212aa685c26f0e8d34260cd814c9a0f28a436589ce9a0b0af416081ce9a07086c3554d0193be27c46788a3a99ff09bc660871499fb33043894cfb812e143438c894904e133e6288850d083933de021803f0afd33d6288847099e7066c0a54cf1875a1fc2677c9ed13b60bbc3d0c3ad06d11e663cc87a10e2533b60cf810a99d7067c0864ce98d8e1b445124ce7814a0152672c929133201d256cc9ad01d2275a4b6c105065d25a6172829312cb0a1c38a496180e2052a4aec04300821aaa4acc7bb0d2a159c19249558e2625243a64945839625124a8c1df15312536261841c92931c4c1468718928b0a240f649418b0e2eba00fc925003d24f648a89409273242449e4937925a24e248cc929126d23c649888f091df244447748ed920223b2475c92111d5239e48e88e691bf241446f48dd921a237246cc91911b123d61de8ad8813323f404c48cd91fa2332460c8fb118100f6015803c806723cc01948ab804222aa02ac02b00a90146015805080a700ac029404b813a012a024c09d0091013604e804c809700d40254049806a0122026c0350099026647a8098802f005c04c4015802a0262009c0130131007e4b0801e9283254400f493d928a007a49cc969003d24de4b2801e91e325b400f48ef929a007a476c93d003d23ae4ae801e91cf256400f48df9282007a46ec949003d23664aa801e919b24e400f48c1926e007a047c08f003d0236046801e8087010c00f40418082007a01ec03d003d00ce019801e915723c400f40918122007a01fc03f003d01864558060801722ac0054873915621ca440c8ab110121064558840810b2364042483591b220d2424c8e7109120de47388369067239c41948b391ce22ca426c8eb109920c64758830912b23ac44a487791d621da42fc8eb10bd20fe475883e8cbb23bc32e48a191de2332442c8ef1181220e477888490b723b4450485791da220a42ac8ed10b5197646e865c909b237c32e408590ae0212424c855010901864268060908f211c030483790920182005c837001520d641a800a906720cc00548319062002a578c75115e131662c68c5898931acc6244a87806e2a1a527c039149d2a3e35c8a8e985b005c6164b5580862d52414c027105131363298c4c991b0d846464c4b86a2312a5f4c6b517d12d5e40f8b5681e300dc07842d181420b42169c0a105a5069e04f81a6859f028416741e3804e078a079c03701e503be01b80ee841300e410442078072081a105c0390415115601d845488af00ec22b4433805210ca28fc0a30a3d012e011804a8093008c024452181461482026c02300992fb62d28bec96a700c45a94471808611c2235c04308d511be021846e88db010c236443f806210fa02ac03d00a914d6055853481b700b406d42e581520b92028c03d00a1014e01e80529523010c5484109807e0422085c03f02150896020822484430104110410d807e043221dc0310875037601680dc83e700bc0f942278082089a111c041044511060188440887b00c421e44438062110a0f8c02f03e107be01781ee83db00bc0f64c8b805a322a5b0c03116c1338e2ce85789053194c32c865b0016078c41488ed10e933862c88ba899bf013c0934cdd88d21aaa66dc64d0c8e06d42d74cd98366100a66bc4c10e2506c60d8840299ab145428387b099a71eac28487b299a32cbc3514ccf89821dd43894ccd867629fa665c04f0251332638785cc998f05941fe4cc583360df2661c5310c99330639a873700e932fe133837a997b05843ed484f909e))) (q (ReplayFast.packedGroup 6 0x6d42d4835107fa0e845618c510a5a194270ac4731c2a28343f6834716fe34c44c9892312be0ba47318df31a4e03542cb830f03aa36746cf85549cc71d3c1d689dd074e0d1c492899509de1d6c51587c108c2288c3558d63043e08741c289691ada06bc1ff4e158762264c17485910fda14dc2b587bb0822385232ece630cb9235e4248a4b11ae180c29c8a671ce310ac737c5d30aa538262cf8d3a9bef1a843e087088cbb339c174881f12ce266c51c8a3514060d1c698856717a226dc0da81c51422167c5ee89e1075a0c8c5798a5503ee2bbc0c582ab010a346c44580b71bed07161a38d31146a1b44501892b1336259c174858d0c0217fc2fb8e090fde2af43ac8849149621a429b8d710f76299c28e842b0e86120c2ab84d7088e033c6b0865d026e07141b84e17898212ec29a4bd1868e34c4368892b1336259c023859916fe34745e887ef0eb203545a68181109221c40d34d1d95fe13f42444bd18fd6349c28e878709aa35922b3ca03146a28e4495899b12ce339c17487f119e21fb41d883af13c21d3c3a887571092292c43088710ace26dc0da83511a3a28442cf8bd09a3b28bc4cd8967140628e42c685371a3a1eea2b3c6d1068e0ba4023859916fe370c0d3851d022e387c2448e170ace07543dd81c30471398e73185f3103e28e451a83470da2399c57787ef0e9e1d443ac8a2f178a26dc2d48e6d14221184355858103ea03fc57989e09cdb24ac4cd896708e618042fb8da190a620fc0258a4b110621946aa834705d214dc6b88589054e1eec5338da105d20c240678239026e070c6fb4bc5868e0ba45e28a111c1a289c735c0d517712f16495899b12ce18042c88a4b1b862f142698adc9cd303542ab4e678be60eb44f08e67136e16a47348d3b142139a66aa86d1068e3826495899b12ce381e2fb85ff05d235c42c48e071af23822733c7eb1aaa1b441a3892b1336259c1748b7f1cce28bc7288e691be6381c6ce8bd89cd32bfc27e878f0d2e08ac5eb4e67868e2dfc3f58d550da224ac4cd89670be639a47038d271cce1644735878709aa2e5a735c4cd172d39a62f985ff1ccf2844732c59b14a5398e3f887ed0e9e0ebc1d683b1074e11cc174881f12ce266c51c8a3513c20d1c36887510eae28bc6f98853107e21f41b389b7009606d42d483511a5e0b1c1fc83851ac60c3451380c90db6048c35186a101ee087422d893686cf1b441a3892b1336259c1748dc31cc6289c36d86a30d4207d422283671c1a28421b3c34705d216442b585710f6a385c0ea81c706ce0c2a731c1df0e3e0c3c33580cb1b49398634887b50ad5397e3ac87ee9cbb0b343c84e5b871a396639287d89caf0a8c155823a9cab1d3c3f74e5385061f62474c23b047209ec168475f91d21d7a728c65b03f21a4a727c41909b610f2726c44f0905392e41f88469c93111c71c4dd790aa20ac2238dd69c8f02bc0784e45854208ea721c38b1c830ba46e94e3f838a09626e3c84b11160e2c1748dc69c7b196469b4e3b8a6e2eea6e9c34516cd371e54c8dc71ba538e62a0856a9c6f0b3439287889c6b009401383109c67104c2584e319096077c717c8e30e5538b629b856a9c5736743dd4e298822115a713cd71054d38962d08a529b870d145bf8dc29c37386c2e34e23905a37ca710c3ad14fd387e0238b4d022e032c0794d1d87620ebc42988bb10be37cc6eb856d088a104468e86a108ae0014239865d0cbe1c2270ec047090d386e0cd85cc9be31b540238df09c33087c3554e1781c620b42a087bb082215aa70ac68b1541384e3508a209c230eb4707c1ff15e5329e1748ca69ba7374c1b74e0d8db62c1a705c6570caa135c52f42a785d20c341b58369019e061c1534e079be6381c2678a669c130ebc1d683b11be6347421288531092299c00488bb11ae180c29b856f0f76154c32d842b08ad329e1c48ca69c0f1fac6f9878709ae299a702c3ad128637ca701c1d5061d2dfe174838916fd3806003865c9bff20ec6fec0490911000e00182589bf70d1c6b84df98afa03fc4da4df784b20dc26fac38d0fb209e41b44d298eb234a26f9c3b1075e292a6f8caff09fe1222696c2ef1a5937be06f857c9bdb0dac2d987f09bd717545fd4de9935e276450489fb1b2228826f3c7bf12ad37963df8a148307060c05b81369bc706240bf81169bc3194c35a866c9b8f06146e34ddf854a09626eec01511bd376e00a8918959f2b3c4834dd9837609d412c4dd78ae215ac05d80ee9bab02bc2a1856c9ba7075412c4dd1804a008c08881149b9f03fc0924dcd978634c46e5c1d514bd37264a8872a9b8f0ba4698830d106e02c46e2c869026d370e6988a669b831efc5144dbf909e2fec2ee85df1a622de26dec38b0fb20da43f7871b185f095c6174dbb81ae0c426dcc5ad1b6f1b943e84db58dee1f42574c5ff15d136ce27f856a9b2f17fc5914d758f7e26ba5f6cd7517da36cc3df8a091b2e27626d9c7bf0fa216945044db1868e0ba41c58bfb0fb235545e18d71061a135c0ea80cf16f2218c42b81371b5f09641b74425909e10945254dad888a120a6d5c42f090d36a63708b06884b2de4212882c9b4f1184355482f9b4a1eec33682f5105d369632b86551059368e29e80f29b432e4c6cfc4d30aad367629d853d1059366e16384009b3307341384d1d876234726cbcc4b01fe) (q (ReplayFast.packedGroup 6 0x292c3dd8557019e3692369c9cb139226fc673893f12e634fc18a86d313822f744d1859906922dfc3f887ed1b420ec43ab884f10a61f04435885f138a069c21780d50226368c2ab46d3939627244df858d0fda1d3c3a889c71c7637da1b3c1c5139a27244e583670be61b4c4e0859b0f82271444085789167231c28f4881888a118460f89c68da724fc4818973139a0ba430085ff0bee1f044e285370b121eec6d08a4b114236940678d790aae10c43328dbb0bc10d9e4e48367138234fc3f6859b120a25d43a78751138e1184355821f043a15e432ec6130c1e35b21b3c47312e60ba429b858906ce351a2b3c0c90aad0d9e3dd86530caa15ac3f883b1154107161b38ce70cba0ba445986d31472280c2b383470be62f444db81c5036a28442cf8bdd0c96193c4f084e3075a0c8c29a80df0a0a1602369cce71102235c6cf8a0f1c7a1f045128a010da6266449485f3178a286c2fe85fb132e258c4938e019c02381e5258df31cbd38066988d711af737a45334bc58bca35ec2e3864d097606cc5e24d9f8be615742fb8a1b0bca336c6bdce170b8d235e6738d9f068e1b443e082391b5a36846bd8e010fde29541d88d55068e0ba455685931ae2235c57f84fd1a3a120c023842f135e28245ee89d89c030d1c36882391b5a36846aa82e9155a140470085fd1c0d08e601a803912ae077c11c4e01868e36b46aa82e9155a164c6b88e011c3e2852700c593068e0d942f28e811ac610bc7004e818be628244ab8e7911ae167c0c089af01aa2d326bdc2e9155a252c4fd81df1bd20c3c2a68d7b0f7539fe05180a10f1d39f60238d1c9cdb029c05587df0c99381e2c98d7111ad36861d78e5e9b3f1f0438483470da21f046d68d9f1b4138061c28e011ac136b66c381df1315367e2c685ff0c020d1c6aa86d11b5a1fbc70f8d710bfe0ba455689571b3e381a731c1b506a20ff26d6c58d068e35541748aad0da21d3c3a887591ae236b470fc1df1ac610bc6c283851ac21744700c71b0fcd36b651089571496299c28e842b1b5a1a826d0c34705d2252c4bf89fb03be0c3c06a8da0910322047008a0f0f8228940ef8e1e9c7b0d1419c89b517ba277a70fcce705d20d946808bdd1cd938160be81a69c03220450085870a6e1fb43a78751145a2eec6fb48818fe21fb43a787510eae220467387c10e1235541a382e9155a1b446b88e0103be398c6f48d8714ce349c702893b17ba253a700c9fb12ae262c70985931a4e111428e8df18856120a440c7c10e120d1c3f687570ea21d3c3f883af076233c436882e90a6e16244408bab0ad600dc22284471c26077c7318d871b1936266d287ba9b03360405380ab0c521942459c2e9146628d44ff8347116617cc6c48a0d0f82288c0ef830f1be2167c06a89b29be30d1c0ef86d51326248c4af83651cf228642c98d85152a174c6bdc6550cae39d2459ca33068e27fc4c9895f19ce1fc467887ed07620ebc4ee88b3141a2f744d98b7f0b3237c4427885310d6217c0d38e1e97bb06d42cf8bdc91671fb43a789ff1466163429b856b088a113c6fb8a2a86cf197417483670be638044598a391af6283c2cd87c1144a15e42228461183e28b26bdc5f30bee286c2f28d7b03be38f42d48e6d936a399e1a28bd69c7b26644948b570c8e14b45e2cac314b21f9a459c5f30da222cc73387ef15de1d3c3a88759145e2f144db8e6d0b52294c50848b3868e35541748aad0da211cc4598d710f8238f40ef8de91b0e0c3c53380d50a9a20f43dd804b0caa195c11c80391ce938f61a382e9155a1b442f983651412166c73c8a150bf617f429c87bb1316255c2bc857d088a118406f8a211c2a38f273ccb570bca39ec2e481af0296031457d4e3d8ea238f434b4e158a720ba40678133017d360605380ab0c9d22ce1a382e9155a1b4423985370b121eec45981df1bd2195432b8d871cea00ec01b856e91670d1c17485370f7635c42c485f7116635fc6c08da18bee17fc30083471aaa0ba455686d11c0e1fbc3ac8da0919f20ec02548b38a6e03545ba8557081a134c21985e11166233a700ca33146a0d1c491895f08e60ba46aa87c11446077c365830f01aa1534067882f107a223c0258d9b847a08e414f82d09b130d1c4c9892312be0ba42fb8537143217943e08a2303be1b2c6b183850fce1eec38d86550cae35842188e7486cf11cc32e8e151b12259c4cd8a39068e1b443f88cf10fda0e9c1d883af13c21d3c3a8875710a6292c517883f10fa0d9c4db804b036a0d446cd8d2e9b130d947008d89136a06d473c4e7b8bca181c3254e79933224a43f887ed1a020e9c3a7835107fa10041d18a71056225a273bc51f00c2232a6ddc2e9071236ea73ac2e91a6235c41878a6516f137a6218871f1ac1362623982e9068e1b4455687f119e21fb43a8875711021f046f481df1b0e0c3c2a680cf1b1220bc6f948818fe20ebc1d88cf10a6e16243dd856b0822115c55088bd013a02844408d2e9c0338041a282e91ce71f0406a8bb9144938061a282e9155a2dfc3f88cf10fda0ec41d787510eae398c73987c112ae262c6f98853109e03542cb885f10d60c3c0d381d5022636740798e010f7539ce1a28b7f05d22ab469885910f82367a731c34505d239aa6cfc957131603545ba85371b3e349a70aca33146a1fc44928995074e0eb44ee8e151366) (ReplayFast.packedGroup 6 0x20be1d683a706ce0ba44178929133228e440d8e17070a2b0c2f685310ca206d47004e179036277c73189b5068a39ca417c3ad074e0ba41b28347105e0e145b38e17133a27844db882700ab06d41a8840105220e940bb81730ca204a429980549c2f0ba41a3838516ce358c1d687c11036360448e89af0742385c0da8c511d0314c43284e17958600ac0168909120224b60da8351025120be1a383ad074e0ba44178d6316ce37e440d87c110f7276473189ae905f0d1c1d783ad07620e9c3c182e907120e1c105887b12ce266c496892b133a289c6fc88270b2e035418781d103aa387c2e8882f1cf2385c717c7ed16461d3c7178a2e9cf3349c6f984d31b3a155a717c6d70d421ea434185330a62105c21d4e1f81aa165c6bc8b750aaa36740794e178be6191c3258533034a36fe5a68a02905f209c417874490f71e0c1d683af070e082c1d3881b1b021f0448e89d910f617442f28c51142a0b8429c83fb06a22f644d7487b903636043f38af9105f06cc6df420b868e0ba432f81df0d962ab41878239019e153441787bb10f6223c32b86530415381e29c85ba9acb16646b24df993c226dc4138e629bef0b843d74dbf87fe1e8c3284daf836a0ff26b3c6071cf1082e10582d1046903ce42e886d01e6069c0894d198e661f9a1b3c3670006272468c8d669a8f0e2c1748bfb1cb6351c3f84d678fe224fc481897307160ba45fd8e5b1a8f17742ef8a6706d636845778187149534661c58d1913921efc63589c49a33272449f890312e6272c68c8d671a8e0d244d1859f1b5d351e49f890312e60e2c1748d47061a17fc06a89c10b3e268a6b3c5f3075a26ec4e4893f120625cc6b38349134634ec6d7ce171381368e36189c49acf17cc1d689bb076224fc481897317f6396c6a385dd0bbe17fc53389c110da34ec2be81a71346037c611c597184534664e4893f12e6240c6b34785837e078a2d9c0df1759000e1b382e90f0a34646fb8e1f0b6616ac2ce800311fe0d14556400385d20e2c6d18003068a24ec4d58e2f0c0237e2001c2e90716368c00145b387160ba471a85b317db028c0508d4515531b1c6df45b3871631ac55483391bce0d145fd8e5b0b6617742ef8a6717da18042ff8e06955325446a289511552000e5fd85df1cb61774425888b07160ba46d783691b42000a71ec7511cfd387e6fb8d1907160ba470f85ab0b3a368c71e8345127623fc7178d469c7b0ba41c58da3155a38bc71e4e6781aa045271ec38b05d2374c49d8d469c5f17fc6e989aa9c3f346470f8df697db35d44128bed1bc9387e1c587d90e3a0eb46a28de715520e9c2f9836517f6351c2e885d50bfe209432581af03661efc4ec8a1514120d4c2e4896d029537de68c8923132637dc2d589b3068a37226fbc993124617cc6e48345136620940da8d2f0c9537261c58bfb0fb217742ef8d311096238c6e44da39ba625ba68cc7f11b4634626dfc71d0f21368e1c587d90e3a35145548de71acd35163df898a9a331fc41d383ad13ba0d4c41287bf065a288c4a88345136606d420083fd05660a44172478586ce1e146d18d19124e258c4cb8d451b7e0d144da859f141e18042ff8df89b7f34646fb8dbe9c2f17fc6a34df7932e258c493838b05d2351c2ff8df69c03374c4da4d459a8a368c68c833913be0d144da85f31a76283c30085ff132e258c4938df987162fec3ec8e5b0e46177c5338e069a8b35146fc45b387160ba45fd85b306d537e66d18d191b7f265c4b189271b5f0e2c174836b1b422bbc0c38dbe9a8b368c68c8daf068a26d45fd8e5b075a277c4cb8963124e17cc6a285ff1a76283a6d7cda31a3234c41d689df132e258c49385f307160ba45fd87d9194e1c8c69385ff141e374c6fc4d1987160ba41a386d117f61f6472d830b1b421c6c39181d51a3230be1b48c2f0fdd346665382e9071638d43f58e7f16f2371c42b85b31b5d1e161b38da30fe21e1468c4df79ba6283c2cf89b48f0b0d1c3c287f09b470e2c519892313260d1c6b18d5517f61f646538d9f89ae35ee4258e2e9a33249c4b189971acd29c60da8a708f0b0ebc1d683b10fda1d443c28deb1a3134be2e88bfa8f0b1d5c3a88d3105d22ab41d783ad07161b445fd87d9194e1c8c3c288471a4e21f401a8d2e9acf1fb43ab8d4797f6396c6a2c5df0bba349a69fc5891c59346654c81d51a623464105887b05d20e2c1868bfb194e359a68cc09d0142265c5e8c6d1047529c61a88d4486cf071468c81c514e20d9a5e2c5030a692a8632c87ba94e317cc17487bd146a29c43df8a2703be2a845088579178a399c4db4bc5904a06d41af864b0c9e1f4427184930a0a14d221ec48f082e10f2550c82514e21efc51381df133a24ac496899b12ce17cc30085ff0bee28745508345136e06d432585e70bc601d41398e071b761b1c6bd4aa18f7e289c363892b1336259c7004a719336259c2c285ab0b3a169c4db8a11140618042ff8da1109221c406a83451ae2069c5a6485990b2180a46bc41b0a1611aa440c64b0ca2141c29a4367838a1ef41b3899d125a20941b287f119e21fb41d389e10e9e1d441a98a2f065a087c4b4840107f606cc1d2828b14e11b4e43681a686cf1ef451a41c5838a27244e5893f120a240c4ba8973139a0ba440f8367137e1b4c2f985931b421f044e2842f178a270c2fd85fd0a72)))) (q (q (ReplayFast.packedGroup 6 0x3cde3de89369e6b0d7c73e4f33885e3a6a796c90d1d763cb44844f318bba1f5a796c9311e5a0e2c1d682ef11f623cc5fd87ef19e22bbc6f68f2f994e0a9a73ec02d005639f2796c02d00560cdc19d833d120224a4793c5ab1cf93aee75d8f271e5a0f0c1e583cd0132003c67d4f2d9d763cae40b87fe9e5309b404c43df805a00ac1f183df023d3c9e75d8f229e4b0fa432547dd86f61c541c2871b0fb93c8e40b87fc9807051c6014ebb9e363aea790c1470b9130060a38c010b953c6e1e688171e353c7e1c287e69e3b205c4004f1b8c2e2002742c0d51d093c66741893c9d771dec75d4f1787360dea769c0df01fe3b4a78ac34916cd3c4e008800f001a17442f288d91e2314e42aa4f0f805a00ac0da85a902413c362c48b929e1720243fe4f09899a133c5cb4f0782c6057c5c94f05876a292a781c5ff15cd3c0608a8e0502313bfe47d80210a6e03a45d483231c463a2c2b74efd85ae0b125e2c1b50c9619342d48bc49df71dfc04c4ef987161f6277bc213078a0cca77accb114953bce1d98cb10fdd3bc647d8011001e0084006874f0ec21fbc3f688eb07663a2c3588b169ddf09b438a4eed8ad2160c49e4eeb8cc21f5a774c33711f623cc008800f004200341ad88ed1d1e03545bc830f03b235243dd8ee78cca155a772cd6103be3b8e2a8830e9dc315dc32746618f7619842a94edf836a100276ac02b005e3b5276ec53309593b6e36581df0cd52a2630a8a889db3185c04c4ed79d8e24f276ac2e304a93b4e5d689149da3172446c4ecf83be23ec47980211bd23b0c54a4ecd8caa195c4154ecb8022003c00686df0df223ac42188de9d931d443c44ec7805a00ac6e74ebf9d7e007a762c7291d87195432b8a5e9d83247475fce8911d53af629b858b17513aee3bc80989d730f0c40888009d6f0ab45344eb58e3a007a759cd7903c20764758c0d71d5f10c42148a5e9d5b065c2e44eab805a00ac0d580fb023d3aa63bd87fe9d4f1cf439d80749d4b07fc32c832501d620c2751c44f18a53a8637b84ac9d3f11442298a4c9d3b1cc43d44e9b8a6e162c7344e998a6612aa74bc41708e13a56299865085170df414583829d271edc1854e918b92173c0bb84dd00e929760ec8a5c9d1f0e4439487d89d1b195c17587ba9d13194c35787511d121a42745c03b1d193a263a887ed09fa3a2c01d87ef1d12063435786530e3a39fc3c3884f118e19a427e84cd0a3d3a365338e729d171d4435786530e3a1e1c23a86689d130aa45894e878f760c8c190865901c203945274e8587160c32741c81715ed39e60cb81089ce713f471ac18d1495388e19182a9064937ee2a084470add2ece10b835704a121ee06582ed061919ee37a804f095101565d9836710f619ec02a4db1868a254233dc58506ca1f4c41383ad074e19ec4ef8e43136a16a42cf81b506a2339c2008291074a05dc0b9811f01be36c26e3c015002e00fa6d8ca0f0a6e2804413856d0ade17cc222844f19b628b43d3879f0d4119ee1c583af07620ba45fd8e350cf637ec2ea85a91b8e25fc6d8467b87160ba41a38b6680ab0d9c1b28bb30fa621ec413838b075a0e9c6c0867b1c4638bc02a89de9c4719ec1b3836517661f4c43d88271b020e2c1d683a713b2015673c80551ce519ee1b3836517661f4c43d88271b020eb41d38e790cf6277c02a89b48cf739e41b3836517661f4c43d8827075a0e9c33d8ce71b8e274c71189a89cfb06d40944e2386a206d42008129052205cc1d24df98bf62c8a43dcbb307160d9c174887b1ba60eb41d38e23075e0eb41d883a71bf616a46fc4dfb97f61754174838b1c6a25bc6d8487b97660e2c1d683a706ce37ec721887b1c5e388a43dc82710f537ee1d683a706ce39e46fd8e23904e388a6fdcbb3075a0e9c1b38e7d1bf3371c4138df89b8f0d1c1c583af05d21b542c98d551bf62fec71a830d0baa17742a88e1f1b8d39f65d9867b86ce209c6c0853317f6174432881b51202014433d4e799c862eca739c9b5135e38be1a38d628cf7209c6c085330dda12b433d84390f660b8403a81b31a5e1942711c9df1cc626d26fcc9d31cc626a26ebc5990b1e283a5d9c3ad06ce0ba410587bd13c22ecc1c28dd70b56374c4db4dd790420d4c3e887bf0dbe1bdc5138a2f140636fe0ef842f1bc12ece3de8821075a27841a983a71bf20ff40d280d5176616142d38dbe976703541a987d10dee280c417c5951699082e1d6836705d220bc2c2820b070a2ecc4b3899b1256278451c834706160c340ea80c916ce033c4db85a90b3e06d41a88ce71406284408f853701be2eac2b785ff088e388a5d9c3850b0a0eb41d382e91036375c494899913be2b0c2f685311ba626d42d4859f06a2283c66d832f0be62eca6ebc81b070a16141d683b105d20d1c6aa8d63155a0c2c18681d51bf6035406787c112ae24744c5898d135e0e8456185a90b3e06d462884c70a6227ec504864d16f217cc6eb4e1f81460274245897e841716141d783ad07620e9c3c182e91ce6259c4cd892b147237e441383471aaa2dfc06a820b061e289c0e881d51c3e39e43988e2f0bfe28442cd8a030daa39f2739c3a710363a0c49489991ce53a0e40d83af075a0ec41d3878305d20d1c6aa8aad1bf6082c3e0895710f6035418781d51c3e174468c4e738e661f9c31f83ff05c2314270bc5f71411) (q (ReplayFast.packedGroup 6 0x39d613683829c57035408c4c3382260694325489f8b2a30ca05ac011001e003405a8929113e3cda6dac011001e003437b86e51d7d2e062ce857c913f227c48e80b50f7e24a244fc0b51252227c532c901124b16ac79a4909904636d244fc909001e003400880b512523aec498889f124224940e288de924b0cec173802b005e0d74373825103ea20943e8859d1702245244fce89124a0714482835d11331be476a41c581aa077c54b40b5838a24240188011001e003401780b511be226448e889f0d5a1b447158682913f242475d8931038a0044007800d016a237c44c891d113e24dc19e82e711f623cc0188021005e31d473a868314ca23ac0ff832506420ecc774874f0eb61d4438a8a4b124a095c37689110b263bb432d8659105a033c6bc830f0bba177c0ed8a669ddb23cc01087bb1b3a07540e34ee981be0044007800d0fda1a5c2f984451dd9299601789091d7624c40e28011001e003405a88df11322474018889f126e39d434182e7067a31d447d88f300421b5c36d801f122239642c98ee90fde1fb41d383b31de217742ef8e8b14ca299c3ea8a4b061a2bfc2a884829de3396447d88f30022003c010800d0fae1f6c391838507260df41bd8a6704da292c27785fb0132051c46c4ee9838a0044007806d0e9e1c4c38a826d04421aac28584c5013211ac1e0861d028e0df42e483851dc317443ed4e7585ce0cf438d87d70fb217742ef839114ca38ae398892494cb23ec0108a67119231d453287871cea301e57f851e94cb23ec4798ef0913f0044007800d11be38ac44cc365180e227c44c81df0d960cf4173830f0616057c1ca827d050a08f46b0842f10760354025489f83be1b2c19e82e711e60084187830b113e299476d489f82be23ec4798021050a0e5444f884b09aa19b4532c6570caa2992603c1df067a0b9c18780d5180d31d61da832303161fc2603c1df0d96301c63a4ceb816204d263ac33d05ce1f5c5f78925061e24040da88270a9a3b843304c07867a077c17386cb06161f5477240b592123aec4988c07016a071477a8ee9067a31d42e8822905ce1f1447d8011001e008400685dd0baa177c46c8ceb11da16bc7608b6701aa181c1c28391061e17245bc8847028e21dc0f181b9037e0c843dd83a71e7e0dec2778f2899d70714016802b001a0d6c0da859f023e04346758f209dd30cf42c28c75122208a417388fb11e600b401580210d923a3c2ee85df085e3ba45338eff107a240402481b50b3e122c08f891515fe037c62b8f0f9c46292a77acc7512220cf41738011001e003478288ed0b3232bc77a8925017624747478eff91f623cc01085dd01aa0c3c2178b7903b235242ab4ef585ce0cf47608caf11f623cc0108e590bba2d9c53387d51cea3bc63ab8ef49cb30e4472c4ec1876a03941914e758d9e23ec47980210fda1fbc3c3818d0766146c28e8a6898eb0044007800d1cea007c7788f0511da31d437486f51d8131d6018802b0022003c006802f095a12a428c84451dfe24f423088eb1d121d4435b891d18ea1e1a77fc5371dfe16442b74f0586b639f277fc0df01d23c3c4804ef1867a0b9c008800f001a16142d4859b11da24545b385dd0bbe0e4477f4e75867a0b9c0158011001e003401782e30df63b54127835b03ea23b419280e9127a1216018802b0a66166c25640b5980e07141b28ebb12622424018802b0022003c006802f090a0b8c41380b511de1bec299824f18c2129c160869f044d121617388fb11e600c4008800f00420034017801f17de247424289110d9e1f6c3eb839307221c6c391868316f2211c36e88eb0ea2164c63c8d791a922a8441844858022003c006801f17de2474018802f0dea2fc434140b5816a247405dc7311ce902d6114833d05ce23ec008800f0042003436487db0fae3a3c1c9871b0e4e2de44238a67107e3bc43d787ab0a321b8c47586530f7602d418781d90cce02ec24184850b32012205dc8fb11e600842268449105602ec1918e231e0902d6329885705ce23cc01080b5061219b4211882b0406071c19082a504b539d6018802f0dde1a0a603c22912120714008800f001a24dc1cd8c0711da39d4492881d1a323cf606a85971e2539d6006800f002224dc1cd833d05ce0d9473a8f3c9e7f23ec47980211a92213c0dc81bb0766324465882ae9e7b00340078011126e23ec4798021103e1f0448e859701aa2d9c1878f13050207643f3871b1e761ed429d853d1b3a2dcc3348831107a10c4423804d02b6046279dc0d50b2e23ec0108bd90aae058c2698f39872a20dc44e4f2d8cca1eea73ac6c31c571f0448e4c0786b6301a59dc81d1675301e0e2839b005a00ac006881f036a39f41fe811f0b3e0f0408641c592123aec498802d00560044007800d121a0bbc1d68f2d1e722464715833d120206d40e2890506b6301c08f41c5801a003c00889370f82247471589011262246419e81b5103e0eb417788fb11e6008411486cb03be0714770830f06460c842a680df03ee1eec7878655122239d42178d8509ae19c2770c031005a00ac008800f001a16142c4859302423b8449e41c5838a24c2770c8ef0a663b842524e2b8022003c0068919126e24c43e0891d01aa0d0c1d682ef11f623cc010830f19e21fbc5778323064206e40c58cb101c2292c6d28e2a9e73003400780111e5a) (ReplayFast.packedGroup 6 0x3c0068f61003d108e21186550cd93d9e175882a9ec301b448e86c9085e3584036891d085e1c840ef8a950f6a155c06780d71d9d2cb606f8b2c9ebb17dc2b64ced80da247432980b5001a07d4109869316261d3c49888050be6067c76980990c4633b276cc0b507a61ffc196880105823b627aacced10013d362fb87f09da3201c400481980da2474008800f001a206440889371d1224c2532c0b50b4a3b1a479c00f001a004419b88f3125202d45328931079220441978f4d11da0d144828ed1033e20027a6c0b5066e0f2419688111d563b443ff8efb801e3bec7ad4ed1816a0cdc1e4832d1022084c40087ff15c7145404c4a6594ca003c006801111e624a405a8069077a0f141e3890d029602643de893717f617442ea8ae311b12996007800d002223cc4948ed111be0d145324ed1816a23cc494833700da2474008800f001a317c76888eb1e9a007c7448f369e9b0cdc76a4f1989821d943894ee9805600bc12881f500da247405a8011001e003400f8b131e993b46036891d002200340078d0911d61be437e801f1222351e5478f369a1302d4015802f17671b9c5d943df9a1202d4015802f07c20f7c195824a9a1301b448e80b50022003c0068c5f065e23ac07f8653122a28fe29b87ba91e70cdc05a8011001e00344798921147e317c6844a3f866e02d4008800f001a0e9c1e483c5078e24c404c87ef0e9e28fc10b8d09868e237a51fc0b506621aac06f844508d2245447ec5370add23ce3e283370022003c00688bf069223b245fc0b500562f7473e85a9117d02ee2d48e7c80db0044007800d0f7e246405a802b00da165c2c4890117ba24f2036cd470022003c00687c1126e01a40368095017623640a685d517f63ba43ed40bb8022003c00687c1126e01b426080bb0fae174434dc6090b8d02ee007800d00221f0449b80bb003e01b451f83930982396447e81f511f623cc0188021005e1c6c39187d50d061c4c4238d790d5a1d3c34d88eb0d262c3632c865b106128fe26087db0fb2174438d87dd8b8e187e28a871280db0044007800d0f7e24643e089370176007c03689311cb223f40fa80b511f623cc010861f0bbe177453387dd01320a7410f88eb0d6e1d4455e86971ce61fb23eec00d0022003c3e089370baa23642e889311a8e02ec05a860d0b92051c0cb890d065e0d3c1b3461f801e004400688fd1a8e1f0449b80b517f61f6c46e83851eba0df415c80991896051c7b7406d801e004400687c1126e23f46a380b500da2fec46e87dd0c3e026462588ed16ea3c6230fc00d0022003c3e0893700da2fec46e8d47016a01a43bc861f100a34245de8b0c8fbb1dec15c87dc8c3f1de430f880480db23f46a3800d001e00443e08937016a00c401785d10baa2364305880500da17242e382c1032e1c2c19787730d06091411148fd9a8e0044007800d0f7e246405a8335065a037c768800d001e00443e0893711fa24c46a380b5065a0cdc19a80df0f7e246405d801f11f6008407f88ed01aa165c72c8113147e177c2ee8a6710da3bfe0d38c0182fe06043f84a3f8022003c00687bf12321f0449b80bb003e351c05a832d066e165c06a88fb11e600842aa87db0fae1ee41c9872316b20c3c6a688de91fb351c05a83350022003c00687bf12321f0449b8eff01fe23b406a85971e86236430d8f1c80db351c40288fd00d601a403685c9180228fa77fc011001e00343df89191a8e02d4196833501be3b4648a8589175617cc768835102153b46008800f001a1efc48c85890f8224dc05a80fb032e23b406a8b751e8617447684dc98ee61aaa6a3c3a70022003c00687c1126e02ec00f80b511f623cc01083c9077a24c46a3890c960b088c1608efe81772c14008800f001a02ec46f8f670f061f0449b80b511f600841de8dc912192c164138011001a003c7b088eb0f7e246405d88df0d7e3d5448a85891ece14dc05a8f711222113c2b780df065e0cd41a881f504460acc4768695160a1edc6e94f71806200bc3768f5e9eab3d547b3c011001e00343df8919068e02ec4824f559eaa0044007800d0f8224dc05a802b17ba3d9c7b7c8ed11b23db606a8f429ed70d447b4c0ff16213d9e018802f0c0e3d7c007800d002200ac05a8bdd11da035441380bb11be3d547b086730dda2444023811501be160c2368513012e14ac11187af066a0f9c1984f6581fe167c57d4f6387a620127aac011001e00343df8f5512313d86018802f0dae3d7e39886829ebb003400780110f8224dc1c2838b06f6237208ec11d0b3a042a7adc2c104453d6613887189eaf0d440da83f8960b0e1405a8011001e003473183ff11da06940238119022e0c2406f8b049eab164c47786ed09093d4e1118334917f2444016802b122a16bc29b844f036a22fc2b74f51835e19227a7c3c90ffd3d361e489309e0b161448a85911e0a24027a5c2f30a7a1eea7a4c87d11212aee2178abb16e530063bc877b180202625bbc1a516ed3b6630a8ed89e8f17543ed4f4595f623627a1c5390baa15527a0c7510d2d3ba61c28ee89e7f211c79ac87703c53ca627e86909df71df477d4f218f7a24a277fc2b90e293bd62cf857c94eb09b453a4ef18f8224da6e5c1db1b953bb62ff844b0ad53ba61be88dc9c1723ec4798021172e19c4705866c9dbb00c401586fb1db93aee3f88aef10b1))) (q (ReplayFast.packedGroup 6 0x14fc2f98585177531a60bb816b06fd30ce7598b9297d717dc3f64bb98dd21a9a5bbc74f0d552c4e1448270926300344984ae382da0ffa532c33d17d529762798e3492631d3c3a8895d11d524a6218842914b924962b784fd0ad924860fe8d830d252476073856d0302044a48ac56d16ee044a482c5370aae077c05a8429061e0c4c3db82ed1e0e19ac4188285108d24060e88c7691330d3c1de8c5e90330034020803f05ce0ba449c8ba111b902d60ec82eb061d01b61e4802d869e0cca015c0e90225008639987a880230354242400f8df21f42006c0210b0a01b419b800d1cfa2402006c00d0b162452006c02b12520cdc2c28011001e003453288ed12420d144778c69120900ae19b8585016a00b40158347069224144808dcf1e0901b6008800f001a01b448c80210b2e240405a8589127a00ac5ee406d8042161405a8011001e003403689051a120d5c475892111de3b7437e801f10321f42036c06d123a00842c28011001e003444c87bd126e20943e8892111de36d449889511db22372490c585016a0044007800d0b2a161c76b890091330d4c05a4021816a008444c8351120124463bb8eee921b201c3ff48fb8ec21c4a479c197021522fe3ca864c913301b448e802111e602d4008800f001a03541a9834f1232237c36581df061e0c4c3db87b905d219ac2aa82850faa3cea242c6cd17710f7e23685828487037c19a411d81ce17e45d540f38d6a113c2178e1c817714e43dd4069870a3d1a018c107066900be06a8312804302d4017893107920cbc1968021102e1ffc400819f1df5008605a802f12620f241978021001a00c44948811191a31cc7aa40318022003400780b5005e24c41e48c5f11d60084034801f065a00c419740698df63b52018c06d123a1ac4676402f80da247401880210022003c0068069005e1bec3748ebe80d73a2400f4069806201b448e802111e602d40358011001e003446f8069003e3a2449080bb125236d408e40bb8022003c00688df00da2474034801f0d8e00c438e88f317de3b6c3db8ee480d30044007800d11be00c401088f300da247405a80691b6a1b8448c88eb0ca6254476d88dd0e360ef4196822305820acc41385330f5d01a601080bb004223cc036891d016a0044007800d00d223741de8b11065a07d404c89190d96077c11a82c7090a209c08581af080102662d3890880d300c4036891d11e62542018c8f300da2474008800f001a24dc0348931013203cc4768031121a0ba40178e6b11bd00be036891d016a00ac008800f001a00bc1288ed5042e07d4121801e80630044007800d0f7a2464034893101e602d458888f5032e00c2121cb1311d502667908069013224c2034c0b50792302c034819f065d026640f88f301e601b448e800f001a004405a8031078e06bc19683fd08020e141cd8243121a358c46f40318022003400788ed00da247401088f3016a00c42cd8915021614dc06a8b110aae24341748f2d061d00c640f8011001a003c476802111e602d40188099065e037c06a8f131865026640f80b5078a02642938f3d0c8d00c62f98aeb016a00c4015800d065e0cb408585770c1e129404c863705661002079c0bb004101a605a83c91816202c19687ff05822b8a010c06d123a24442178011001e003444c891911e624940108915172e174405a802d005603cc45f81b51242047c06f8ed30be623ec49b8c0b1262351c46c8069070a0e6c48682e91ac60f7c4824069816a3aac034800d1c16052c2e448fb80da247448888f30d5a14dc47d8e0b121a0ba454c8ef90cc61eea705c06d016a0ef462f8e63104e1c2247dc7d300da247421785370aae003c0068011019e2e5c0b080b500d601a41c283a50fb20ef462f872911be077c70540f380da2474488842f0022003c0068f5b0043244449286ad0022003c0068899123202d40798ec711da23ec498855d00da24742178011001e003406a80210aae037c29c8f449d9f035444f48fb816a0f2474140f3922224943568011001e003444c8919016a3b3c19780df01fe23b40798e83126103ce2ae802180da247421788f3016a0c5447d802101aa2aec2ad85570226135c3da853d1802057454a80f303c2299a767c06d123a24442178011001e003405a8069074e0ef41e283c70792052c04c89310fe217cc76789371dd223642f285c89dd314e42ab80d50b3e2402767c011001e003456d88d90a723b2e2ea85529a8f14fc7ae4899924a2444479800f001a004444c88df00da247421786ad0022003c0068ecb1772358400f80d7019e1c847674bb983be2ee43db8a94924b2444036891d0022003c0068ee91252351c41187d1085e24942ce8f5b91da2b7448a4d47801a003c00887bd126e01b448e889911be23cc05a806b003e351c490811d92a223741de8b11065a087c1728825001a1f4420081910239351e008800f001a237c036891d016a1a1440c87bd126e254474488dd12620ef43ff8f5b06592266036891d0022003c0068d09113223ac6a3801e9dd32444036891d016a00ac008800f001a00bc3648f61120a094410982171daa07d4475801f162631343298ee91262113c349832f127a1d3c08380990c4620127b0c9111ec223cc036891d0d9210bc036891d03be35846f0871b12421d8459e86a3088a07d424182350a320b1c3d64f618022) (q (ReplayFast.packedGroup 6 0x161461587e7070a02ac053864d010e022c313859f0b3625c44c0842f155d3c8629c8f13885e39a2782c81f0fcd3bee34886970cb6081a777c0ab014e19243038067130923360db88cc9dbb09bc4664b678d922a52557c34916ce03545574ec782c60c32736c335048a0cba701c149070132f62c487de981f0e4c65e831297970224043808b0baa182c68f4b4f8b1a2dba573c5d50fad1a760a485cc8a8316746c041d7930a18447364157888a02e62c488fc80cf162403389810172392476e81d71d8d02e60ab80df014e02945e580b883af055c06f80a5014e03240908971177e3b7205cceef0a82055c06f8b4f1322075c36e89750d3a197c49a88f915ce2f6c418884d0a8602e43dd4bdb85d6380a573c15701be2d3c4c8854103ae1b744ba8ae70d3b029c052869c95cf019c4c08b4f132215040eb86d7132a2b9c60786dd12ea1ab40ab893501362f6c073804710a61d6416587f3055208ea5edc97901be029c0528bdb12e1303e5a789910a82075c36b89950dba25d40ab80df00ce260449a80a7014a026c47c80e901da03ac4b881210192303c77d8e4915ce36245264efb82ae037c05280a701d225c409080c91ddf3b74763c5d11725303e1a08c0e9b130ecc3ac87f2981f0bc470141d782ae019c4c081d713192f3649a88f901d60c6c6c441d781be10bc0eb4541969e26442a08edd0fda1d3c76e8537190a15aa2a0c15701be174405380a51799075e05380a50a6e2f2c2ab41578a8214dc0eb806713022d3c4c889350152029404d8089010e23e404587ed0bfe17dc76e856f1a3e17440ab85e50aa6267420f842b0fae1f6c3f7871b070a0a1478383a71d160ecc3418d2712f225f41bd8b5f128915060eb8b4f0a812f1e0948127018204322a0c74f0a6e2644642856e83af2d3c4c881d70dae265436e89750d5a019c4c089350136022404388f9011614dc2b68d470ade24943008edd1a3e17442f28553133a10ac23a87db0fae0a147838a671a52292a0ebcb4f02ae3b745d64067969e264449a80ab014a23e42398c0f131a055c76e8eef0d5a1ba43708975132a019c2b8856d0fda11143da85430a821d5c2528457083e22e433681d71059019e5a78991181e3bbc3748975014e029406f80670d3b0cdc1a58bc680cf037c4c886e1132a1ba44ba86ad02ae3b744c680ab014e0294033897102421a744bc80ed01d63b1c20f8e3b09493b1e0648efb0aad1a7605280a70242032437489750d5a02ac34e84a5083e077c772406781be264437089950dd225d435681571dba263423980ab014a019c07480e701c625e434e84a5083e3bec220856b080a264449a809b11f21fb43f8874f0eae1aac0fa8ec68d3b1a7457583349df724d404d88f90f6a15043f6866d0eb21d5c0eb8a4c9ddf303c05580a500ce12ac256841708813b7605580a70be61922607cb4f132202ac05286db095612b4222841f0a6e02ac053856b0be619242e88552969f157405580a51dde2d3c2c48edd181e260429b856b088a12ac3768b2b1329303e49a80ab0152026c47c844f16de15c473087b50a8615043a787510eb61fc434a899503121cc469b8c0f0f592d3e2ae8b4f1ddf1a1405580a501161ab435e8e9713012d3e0438089011617dc68f80a70be602ac32485370b1217944ce85d10bfe180449a809b11f2154c20f8b4f0aaa1f5c3ed815f09aa0a145338a4b0eba3ba634b82a90fdd3b764c68edd1b013b9633687b7061d3a5e2558e9709593b7640f8827133a3a244ca4ed9810a21fc10344378e7610dc76bc7130a26107276ac2e30f553b4e1d18a589d8f115c45c88bd105a20e40eb82a104693afe2c98b9e9d6709bc38b4a6d8e160a5c53687469cbf0a8472f4eab8fae1f6c391838f16f13a9e210855106260c3414181bd05da297a2a3c4eb02ee01d22a2c5450a8d3a460b2814c9cfb16e470387f109f606140588155055a21244298a4b10d220c46d281351cd70bd43dd48b78b7e16e40c28159116d38e63718e35842a1a8a5c5c727171538761c58391076e216c5bc4e0b8efe373e1e587fe9b8f25e400a8013002e24e26dac81d05c61eca55dc5931575363e29988270ca135b67a582f11061358e3318e9296670eb452a83210e9e2cca476c971002a005c00988ec9a170b9c58d4b9990122e62684c4071c7100360068e908cbb003432e4cff801a371a67ec00d1d4d33de0068d8e99db00346b64ce5801a33fa660c00d1a15023e006808e98ef003467e408d801a023201fc00d007d02460068090808300340204c73801a33da021c00d00852576006895c8e8b00343a24c51801a31423a3c00d0e8d2e560068cc095f3003457c4ac3801a2b0a53bc00d14ed01d6006807494b3003452c4a73801a29ca5b4c53713130b9c3dd400b9b0214dc2c48b690156029c0528089010e022c2d4897101aa2dd42ab85d1083e2e6432689151a3e17cc071856b00162e52314cb930a6e155c2e8842f131a18a44c48b998156029c5cc46299e861f044ce406580ce01940318ce51776022c04380891a3e14fc31485f30b0a157405580a50b5e25c406a856b0ada038c0058d59094d002e06a84730a7e2da449a809b11f21ab45ec85d30bae155c203800b070a1f9c3e0871b131a2414494897515261ba44c8400b926a026c47c830d06260bac494800a9777022c04380891a3e) (ReplayFast.packedGroup 6 0x1f7c5ee86491dde25e42f98d1f0baa15540648b75025118b6527800b133a075c4d080f30156029c0528089010e022c2c28d81104a209c4cc899500ce32f42c989850c923bbc4c08bdd0be6347c4bc85d50a7218b45bac935013623e419b82e718ea1f6c72c85b90fda36241c98d408c5b02ac05380a50252049c06485770c5a1562527c00b133a17743eb800b133a1774079872309aa26544138d810b0a167c5cb8984931b177c3ed48cd8bba10ac2a942c983ae26840798089010e022c30085fd130a1f7c68f859f1ddd075e40b80f3021e24d404d88f91b02075c2c285ab0b5214dc4cc8981119a0b244ca86cf0e8610842aa898d1322113c5b7856f0be6062c0578b4712f22dd43a7869718f207fc527882b0a3637fa5bac5f30ff92636005899d0112021c04587730ffa17cc3058d1f12e316e43eb84af09f50b2646681d701e636042d489810a6e16145fb82c918522642164c0f31b0216a44c0876305912336005899d0156029c2e88bcb0c990b2605480ab0f5e1c6c624873113190606775843281e70b240c089710b1602ac05380f3177e1932079c0f3134225c40c0858b001626745e58b7481e70b246c081810aba02ac05480a7119a26545dd864d0be61fb43a787af0f621c6c07985af0dc21bec376899112ea2fa44c640f3830225c42c585a70dd61be436f8981131a25d4079899097831b7c59e4bbb97820602466c9710302162c29b800b133a2ed457482c9126a02ac053809b11f22dd472c85d10bbe1774533864d149617cc3ac87ec85930b244128998859325c41648343119a25e2164c7c50016267416485dd0bbe17440c0853712e2162c2ae80ab014e23344bc8ba90be619242d7847317761f540748925126a026c4138817132a26845da8bf904fa301c4298839109220fc46588710a3e069c3c881170da20132603c75907661fba5fcc935013623e40308a671196292c28f87591cbe1e325ddc0e90ade2ea4005899d013623e43ec882705ce26547118a7f0e4a3a2a5d2c83911b61812017c283005d23363e2800b133a0b242ee85df030214dc4b8858b0aba24d404d88f9104e205c4ca89a100ce2ba42d78473119a2e943ac8bb51496213c53388c70e4a301c3ec827d0f212ed607386010ad92e96005899d0fda18045d287250fb209f43c44ba5926a026c47c8b8580c2299c4658a4b180e397c3c74b7d869e317a466c0a9014a1ab435b86d117f115062808db2859306045db89708303002c4ce80ab014e0224043808b130a1f7c0c089990b3a19243038d1f0baa0b2461c44fb8e361c4a164c00b133a306c2a0418192e20604164898c89931c7457342c98b2e2614005899d126a026c044808711f2022c16485f30c22181c4d08d1f0baa14e42aa85530fda10a473e42c997761f7c4c2800b133a02ac05386490b362604164871d18810b2621786c916e62aec3ec87d70ce2195432b85dd05022e120c0c9710b2e1f7c4c2800b133a24d405580a70136022404388f9011606042cd86490be6184430389a11a3e175429c855501a6154c7a387d71c0e16e43f687f1099213ea0c0c971176a2eec1648827132a26044c28ba51b1a3a9c4d0800b133a06043ec87db0e46177c5be41818016267472c80d5010e02240458d1f0b2e1f7c49a809b11f20e4c1c5897d0b92171c0a48eb703021f54391855516f2352426188cc9d6f1fb43a7871509863b72753c81717753636005899d185714e45e6c5d517b12e962cb800b133a24d404d8089010e23e404585f30c22181c5d289a09777165c3ef89850016267449a80ab014e026c044808711f2022c6c0864d03ae166c2f98607134226045d2cd1f0baa14e42aa80d30aa63d1c3eb8e070b721fb43f8842b09f70a140c284fb1d6d2df62cb8935013623e47538aae85930b241c2871b00161f644ce42c98e361f7c4c2800b133a02ac0538089010e022c1648b7d0c990b26164873113292df63038ae71a3d0b264b8871b00162e942cb87df130a26740448087011603547a18d1f0c0e171c38782c90fe23be41d38b7c976b0d244b84ba583020b2640b89a08303261405387df015617cc324859b13021b3c5cc800b133a1f5c2ef85d50bba06041644b9989e614043c341818b2e062c0c080d50692044a164c935013623e430188d511b6299c41c82c90eb21e22005c81f001529167738bd680cb130c2e3400b8f7a2664032871b1b0229144c6800b130a167c2cd89711302035455d4b6b809a0462005c00b13421ef44cc80650e3602ac0538c2b0c9a17cc6c085850f82263439989950d863cec5b5866b05fa28fa5b5c5370ad615b449a809b11f2194c20887ed0fe21d643ab8189149636945e680e31b19002e3de800b1331291639c80648c531b745224065976a2dac005c7c50156029c615864d0be636042c280a50112021c0458b9903ae1f0468f853f174a002c0328bbb130215b45b7862901be26440648773048a047a5b5c7c1134230ac3f383850156029c32685f3015226345b58f2d0c0e261479d8b350f5d3cee6c085850156029c615864d0be6263429b856b088a24d4052809b11f2265479d841f085e10c44c085a9094e25c41a480d5120a25d43f686e90ea2264279dc5850a6e15ac2228bad01be1f1405380a50aae2abc0648971023e16a44c08b6f13222cd4122c6ab0d4209143844f2d9b02))))) (q (q (q (ReplayFast.packedGroup 6 0x1e943254feb87320e5c03a4fe98db62cfa7f3c39f073a01d27f2c26f039d3f8e1de832c9fc3113c2fb89f89da73b4c4e286bf14413b4e35886cb138d002e0058ed294db002c53645478016151a006c00b00191976005865c99ff002c67f4cfd801633f267bc00b19ed33960058ce49983002c6604c77801631da00ac00b0029004e0058012802f002c00b4d0f8016343a3a2c00b0e8931460058c508e8f002c3a34b9580162e5257cc00b15f12d560058b549587002c5614a77801629da028c00b00a1014e00580529523002c5484075801601d252cc00b14b129ce0058a729fbf3f7c51387bd14493f7e3e087bf14713f76005837b06fa099c0a080749fb71ac40f08a93050a0c2a7ecc6530d6219a25e4c58d17913f5e14a81f09fab0d546994ddb8016005c6ed4fd38d821edc1924fd18c96193c2718534917f002c52c871486eb002c1cf839d06ea01d453b84bb0b951e4e3c988be9bbb002c00b8ddc9bff002c19886a71bfe1a8a7e7c50f0b9e2adc2e38fcd82d63eea662c1a119893f2e38b8713057a09c27e4c00b002a004c00b88dc9f8f0aec13846c183fe1b0434a400f86ba208c0074fc58a16106c2624fc38bce17227e0c00b097601d42f3813b0b912a963748aa49f7f041419a4fbd83ce34127ddc1971eb53ee616182bb0e293ede36b86a29f6b05041c04fb38c1e39ca6ccc6fb1b313ec626c84e50e253ebe0d081990b913eb64138ed49f5706d43274ceb8b7a16e40c38cea9f531dbc3fe4fa78df61eca7d2c2e108053e8e0d0864c9f43002c3f08df718a13e7e00587ab0f520b842988c5115861f9a7cec10301193e6e0ce80c69f331c6c28c87a89f2f0f041f88a849f2b0ebc5854f9385de1eea7c8c0f501193e3e3e487c70c8d3e3629a86469f17067c0d0832e9f13002c31b81b3172a1eba7c3c21316b13e1610882509f070e9c2004f81843e1a8a7bfc1a10d461a847bec51116013dee30087f1031215ca7bcc58716dd2d0e1af8b429eef002c37b85330b4e2424323835f06ba014475084ab082e2d4a7bac44f0d662c5a7b9c9ef13d626f447c89ec9ee327ac0ef89bc9edf173c2e3816b02953d864088f549ebb27bc38e89ea9eb703140a54f55801620046ff87fc9e8b1acc35789fe9e7b002c0098cfe9e7703e406d81289e5b03f42be4ef7801609b43a34eef8a6e342a775c1f501153aa61ec8ea89b9f1dec6e74edd8c462b7a74fce9f10013ade1e68e3e9d4f0d7c1fe4e7388ba15e21eac7bd145e203c73983d51d3f1ff416183cd0ef238fa1eac7bd1c3a284429b87bf144e194c30a81a11c7e0f641ea8e79983a1eea739c7bd101e1ffc40086150c2e1dec71fc00b002a005c00989369c7312a425584e1088138764078af700161674308857d0ffa15e46ffc19d152137a640787fc9b67013c12a4d99809e094a6c6c2c116e93606083857c96eb002c5ba4d6d8016189468780150026371c020803f06692cce1778b32915b1ed445640038452000a1b3c7e906cd13de29f84f684171fa41054d4d8f6e35b26a0c3931c3901561148054955f165c55740038fd2000a494c027125134f635f8a8a9a6f00ec74f4cfb804e353225ac0391a6d10de25a843699db0ba47424ccd923e34f265ec6c71bd1327e28a8cfa98831db471c4a5d8146297261fc03b1ce530e61a78ef6985309e471f4b1385723662043c50b010d072e0e58b129837031473c4bf78ef22f2e00580150026005c4754b3f967e2eea479c0c511e52eee0058013002e00544ae4b0180162c025bac01519d9293e0e889a1883e1a0a4cec3ad15e526661c28a64932b032c18740679cbe019a4c8c4190875261606a833b06192606137871492fb2de46a487ba92f3083c1964975844e24d600c80da91f31c745f447df8b8a0df2316c763102a0b261e187fe83af327c2a940f381d229e2055c01d08d502a61e48b58814f1d743f782a9011502961408a6881370b9c666408b8ca61a4a044c72116f1021e20d846c80cf1d643c740638a7e17dc5b7400b801603cc05580a70112021c04585370a7226143ef8d1f0b3e181c324400b859218b40eb89a101e6019c2d589990b3e2614005899d0b5226045748a4f126a026c47c8b750ba2177c05489950d9e2f2c5dd89791cb22de442a8bf712fa0ef442787591cbe1fbc3c782a900c615bc227847d1322317c4ba83470475018e08780a7014a018c06f80ef023e02b406d42c98c5a03cc03385ab1332075c4d0859f130a0b245fcc7f10adb06242b64bf791f2026c53389351a4e36843f8860114952eee5748935013623e45dd4bcb926a026c47c835112f22eee62b87e3980e396453440a98016267431680f300ce16ac2d4898103ae26842cf8985015602a4053882719b617cc3f88b6f074e26441ff87e318d92dd60eb89a101e6019c2cf8985001626745ba85ff0c022eec4ca8827015602a40538c3e977f1d3c61e4bbb83ae2684079859f130a18b4527800b133a24d4054809b11f21f5c3ed8285070a3c1c5bc884f180e36844bc897d077a3d5a5bac00b133a18b407980670b3e26140eb89a1149e24d404d88f916ea265478187d70fb61fb43f8856d050a3c1c3ac818914d12dd60eb89a10016267441380a9014e1f6c5b887f080cf18b452781d7134203cc005899d0156029c0528089010e022c6c08825104e26644ca8067130a) (q (ReplayFast.packedGroup 6 0x104016510b84322c12884c2910749371660e89f5146e28f44f190d11b8a02c41865049812a437430e85c898730d3c009821318720b5c07b9048a20f1a6c30690dd0b911a6e260869aa14b1c546c690a50f0144161b48185026d440e5058ba9136144064ff89b313ba41c462950ff8cb2373287ec78f04fe1e1a851d0a3141e162c4da4ddf86de377c1b550fb889e1a5a87cc249023d371672d87d90fb60dbc1b484d7075620dc6e24cc782d2331a571c17315c543de2ab81610aa543d65dd8d0312b943ce0758d368183030401f4cf396a62d8467985c6a1e31c4c15e8716a1df0ae435550ed867a0d244d250eb93d629544ec50e9a1d21d444ee8cf113dd43a64f68cf113b501ae0098e3f17960054035902899e72d4c2208b6100e201cc67950e793ba439619e830ca1c7004c71f8bcb002a239c00f871d1fb143865088add136d437e0f281cea1bb024c3c088faa1b7051404650d98e3a3be286bcc7f199e2ec431087f71b921c5415c8bba99ff33fc085c213065a0cd41aa810aa1ab276474489dca1a706bc6c750d193ea28f4867c38b06dd432e7f987149c9f099438b4cf38b9a33cc00c8fca91f704ec0a290cb00e9030e2e380c30b991c1672788fb0e0943361c58e2ea19735cc04640c38336030a864c9ab0b1a26a2863c21f066933fe0098cff16ea0cd283dc9f3075a278264fc2db0f5d2586009814a86f3327c4b084190e2e3ee452483790b9e068483d50c5867a2762861c2670e2d41f64f182e720f9430650889e1013626da85fc61b0af125864b090bd8cee2d4a85dcfb904ce42e638a871709821e0285bc19d1e79327e33b8c9ea16b424c85090b3a11a284a850c537214142c65fd89f0a15f0d0453d509b8036130c84d50ad939e374c4dc50ab8bce01d2854c5371421427604a909ca14f279c07489a687d70b0c3fe43e987d20fac32750a5839e023a851c5970b1226aa7d5c8171f5542862c48552a0f7145400b4c9f92c242842e0907b03422d4c00e8c9f002d42864b08b6116a6006c84d509f93e627845178e0f139940ae161902aa13b025c1ee509b8b9e05ac0cc814a92c319dc4b08b610e2e0de42e650998dee1b943c049618cee25825c6c013213125865c68960a04f27d4174830c89c3289451d8a3909c228b24b0cb61204e41ec4b08c9f0b8d25865b089610b99426656888f0a12f004c286869ca12b162449e509393e228ec00189ca9e4b0fac792499189b62642848cfbb0b95423e4f98a3d00062732846c36713cd422e5028587142537466e888fea1130cf44f14b17889e2c5a843c017002631ca085c0c502154216009801e92c3005c00989610881059e40e87ae8187030c0b35083818a306c0b3812889c33a24519449b893613842214b8d971a3ebc7dc80148aeb15d4235508184d2073a83fc9f11e2a269a83ec9cf14760d1c4e78a3114f6278a83dc2c30e2541e641387aea04f06840cc85ca971b130438990270b8d059e0b3814a8c3f143430f4b03942628c45c68a0482db0ba45814125824a049c0b680daa0ef14dc50650758a6e279a839ca2911f228c2838ca2b089e27fa837c2e7064141b61738a7aa0d719dc2205069873e01d2833c4e10875419619b833d0662371a743c14102e60e026aece870f760ecc6ae406b80d6239a831c075097631da086c197018a0432830ca2f0baa285a82fc07100e60e9282ec8271f55416e358808aa0b3062c08b50578c26183c814c01520513a064138e80a0ab13842738650a0a70b5c828c3c50801413e17186e304a5400e5cb85530a72281a5a0c533168135b602785a90251348e108903a9a1f1a8435586dd04411fee2bc857d08d203f479e47f98dba1a8a096c12d1a451df640a87fe8e5f0184472872e80631df431187f90ff61fdc6b6821f066a00c42bb8d028ff31df431186250ee61ffc1ec8bba8efb1fe43be8b468ff3006481287f907b20f6c80a47f9a04a201434f8fbe8efb1df4402900318b640dc2c1477d87b20f6c3fc877d202a2eec0488d0f06561aaa826c0ff20970d44199490d8ee22432824c0530495411e1098332a08b1854785504385ae092a687c01708c6343a820c0fb066540de2338042a007041c801403180620cd47df9003206e00fa81fc5970b2626a2018c3db006140f66c686a6a0771b743535039820e0f1c19a502188d20f1c1e29020a06f119c3554ad3869e2b4a81ac3bd06f940ce10b834f0dc640ba818cac30fcd40be6ff8b7ca05b041c80e502b856a1eba814c013002e23c2813c51503420b0c00a5025820a160a80fd01f0661408e2349021802a405280fc6ab203b1ddc3ba8f3ca0371dac3b68f3ca03321dc42350178ed22054401501588ce11a400980428efb087400a877d19b924f600b8013002a24f2809c21f19ee160a808c4050961403e41d804ca01b14d4324500b86964026023811497c70d2c5f150078d46087c59f5005851e0b92801c77d0efe3cf2800cce7024d343e68785829f8318347e04fff86b606d40914ffd85660b926f8cf091be13fee1a88b109ff3311c3ff876f1e793fde2ea85bc871f17242e38141097601d21b6c39d197d0bde368878685eb0dc41b682f505ee0e3c1c68a5e9a571a8c69586a69bdb0e2c1748ded17f53fd63ab85fb0fd93fce13580149fe31aac35186db08d53fbe3bf87fe9fdb087410787068f4b) (ReplayFast.packedGroup 6 0x432c01f50b5934642ae1c5909785d23c52722c0550fdd31a6634874f0e2a1c4c26180870c0e40942c188dd020e3fca634c9bd068e27943f687ef031a25ec4a3855d0b623d944d38599008e2efc42c8aff089a12225dfc1fd1c8919d65df867513d92efe3038abf0e9e1c4c04385790b06167c60d8d2f0b912afe3f78a5500aa26ea33acc1d1a2226f44e881ff064a037c33a874f0e26021c30385828ceb037c3f68abf0d2d14860238487890e12242668520893719d424d41e98ce607a2478cfeb206923ae3878380851b0e5c146837a91bf280c2278a108b831dbc3d741e98f82052c46f81e90b8241f44788bbf0c3e23ac7dc81a1205107a6759826f214a12ec260871503d201d43c081411f7230122e0c8df18d2187c89785c1098623ac7dc81a11796425c00a801f1daf1d4456b48eb8c3e44bc26185c1097623ac89e4c698296237c76b907d177e44c485584bb098209bc0f48715071e01d43c08fb918d12efe0a48ddb1506173c85d8fb90976130403a8bbf002542ae0a5907d0122023c3c090b4a0fb130c20e87130a2644ba76bd0a520fa3b5a852ceb304de073c260871505821e0283ec1491bb6173c7dc84c10782004a76bd07d09823b5c048507da25e130c04690ab2149412e22c841c9bb70524541828b18fd2b2e1458aca971b31fc24f4acb801a0df224fc64d093e192a46fc6ef1e3230b446f90290c1a3c646169029028e2b2c1d383d120f9237e46f85f31bb6099c5c68cc50fda1d3c1cc9062971b3c646168ddb04de099c00b8ad70e9e2e343899063074e17141cc837c9bb7357c38a48df8dde237c6ed4bbf833a2efa6edcf19185a35cc6ed8f19185a35cc0a385cf09763f0413391409bb7051c4a287171bb612ec1c789451bb601d40bb83809bb70a541c04d738026376a5dfc175018d2d8629b8bc891bf30b478c86ed0dde1ab45b088df1ae6051c2e48c7f04ce0a2c5df87149ae7005400b8013127a163447748df91be05ec0a385c90b9e174425d84c3209624ac4cd8a2f139a280c5089121089e2e4c29b80b91af210840648eed01be12d40638697126e3f043a78d72a09717443ed838507823f7246fcbcb16ea005400b8f3d002624f446f88ef089e412c3a790b58e2a42ae133906b98fe0e3a825c7ef0d2e0e9c0ff8fc3866a24e2679cfb9191d31fe2f190aa9863167c82e4b618dda2d82616cfb90f312d8678c8b61074e3ee43f783df0e9e06743898c03810e160a5b0c79907be051c565cc031f860a2c83147998ece3bda1efc0171e7a0f7a382c3bd209519de1df906a85a3213c44682d0838f075417581f9038d123e25e8016887b0ce41bcc2e717ad098e2e7814904c6097c02184630831052e24d814b091e139c89f414b893642f41bc8c7f0295106600b81470b9d052e24d90bd091e139c2e88677087a4524679801b0832173c0b58fbb02962b2c382841f08861ba485a449d8af2167c616449b8cee123c27384410036110c24e849b16c242f42e785e70f3245240a5818f18611e6624784e70cee110485e85e716c2173c00d8443093a126c8a4814b012a063c3278799225d452624784e70cee179c03a8b61218542fe57b863d217d451e32083fea28b0ffc1fd81b506c5450e021803f0b0145061708feb053544fe36c86e508850dfe7f5837ea1df0af487750bda17a123c2e090f1224944868908a38a17b42f424751258c12183400b50e38dca339a86bc37b05620fea835c2db07fd29d62c3858b13511fde4fd8595135d1e963d28648891f123c20c86208fbf077c4e5469d8a0e14543d746219c361f748788016891f44fc2478cf306f21ef43108a750b8d18861bc848f1976435c1bc8cf318e2123c33b87df0d3a4494896448f891e33cc1bc906b0cee450c3fb841f06ee136c7f3914111d6188487147f7891e19dc8a1837919e641ac8a0841f0fba451434e912f0e261fdc3f390e2a28b0de467987df20d5450e86b913f86f233cc89f906aa2833acc2e28c04a27f0ddc26d83770b8a0e0c133839900e9435e679837918e241ac679837921ae1d8c3ef8712a1af17cc86b8a7589b63f72475c3770b8a30142f9838304ce09b403a817311d629d484b48eb91d6007c59588f0a27b1f7c89750d78d3a435c389437786ee173253ac19f018d1886310814914ea425a64fc771102a327a637c03f00820cdc19e83331271123e6798379199e244433b8705091e09bc00a814707051c163708704891f123c33b8cf320d617cc637801f11e224c43f6506b8b8e136c83550d7966a23c2637cb610d39123e667837921ae1dcc2478c6f08d544ee840821b002944e60ef89cca26f098c03a47058dc61c1289accbf00e9438e48c808f012202348715081a1020052899c9fd0b1a282a898ceb3012244be38990f10f010dde1bb8716a25b023c048808d00d544ae74489eaa253087c196512791f2273a7b9d12706ce3dca893c9f3145e28d46a789e097e743c43ee8bf2a12342442be51258db21b9421f4cbb901e32ea679c67719e5448e07d8f3ca2434284508511f8c0e171a864c7a70801375e8648dd70b2227da88ecb751e7a0cca88dcd930aad44660d98fbb0b91445e1b389eea22b031401f50e9a1d21fb2889ca31140a43ec50947dd89821f72130c26105aa0a6a888cff32149443e383869b220e30e40168fed221b3fcc0e7402d807e))) (q (ReplayFast.packedGroup 6 0x35ba825cfb502820aec1be4f8985b61d9c7c443778e663c6482587e70b9a386c1bb90f1074625823a5c74b07421f9a82ccfeb077e0ffa6a8cd510f753cbe41e8f2ea09712ec399903096832d047135049869e33be4bc896d00592d0639985e5103633bc81844b3814602744c1844f091110562178653152a2d04747898d03b22de44238b631a9212cc3dd82ed1062112420a4cef8a6233ba7f6c71b1df12e1e2ad855301ae2e1a7cdd11f010e15e27adc74f1589099678c80150ece432a0f2c1e504ca0a6a797c04909153b661ad81b508053ace5fd88dc9d4b450c07c857c9cdb376c7cd80129c8b05042e74e2782021f0a6feceb318e212ec7f54dcd8986412a6e2cfeb1fb90da66b181df06d219b26dec0131bb9367e7ee836d20d1360e7f58c8e94ef0db453b4d3d9b061fbc15082a9046933be39a814b19dd34c60fe875d011533fe26b866899df1cd425d85e309d932de01d80390d2930e61a38dac982f29dc1c74bf3897613b24c6c39313192f862ef8f070fb52d0621887270cd12cb64138b05836a2d0255ac39b0fcd2a86299859b0c8d187e1de837a86d3154418941e981be045a0c3c59313c904063e0810115421bd41b48a3d03d227d40c38a37146225ac497899f0d5a0ba430f8e5b1df22fec38d8723069e2ad43a787550ea61c5412b90d118d206140ac8a68956b28145188a13147616348898b2d196d187e0f4818702022a841b48a3d13ea126c77c8bfb0e36174483e87dd17e612ec82486790c3e40a47dc8e6c954304040f481871462273c51e89f5146e28ec4b5892f133e0ba41a3838b061a035c06787d917f61c8c2a58aa11b990da60c38101146e28f40f489f514620da411489e305de28ec4b5908907160c345328e5b17f6033c2a588290f750da60f48101030e28ec2d883689533177c2ee8b788af7181c2cd857a86d328dc4fa8a3d13c6273c1a08e5b14620bbc53d83a9125e267c5fd838b1df22a64653872303aa2ad46e2410186d22c1437a8a2d0936061c51c81e913e228cc3a88c17069e1fbc3f683a70be63be438d907d0cf20cb47368fed17c200b426081011871305e1b48a2d030e28cc3a881e913e229544ef4b0586d2061c0f4836713e12afe07b803e90a31964348436983d2061c1b486f5211e0d9c35684730dea214488b849b121625ec4f687510fda17cc72c87ef074e19cc33c8c17157e42342c48b05065a0cd406f8c6317c212ec2608cef0ba2177c8838f3d053a17747454cef976e0d444d34be1a25e2fcc2e780950bce3d6a582cb0519de086485c4abf8c3e125e2c184970af9214688b8c1d1a220d9c4a3897b13da26f44e887511a7a07fc6038c750fda196419286970ad213f45f04369830e07a424d8707157e34c4339867920fa0c5438382290d5a21441d38e6d0c3e0da467f874f0e262fec25d85d1221d33fe114831506d221441d387ed0be62fec2e885c70fba172425d90dd19fd187e0828107007e4444260861f1edd0da64b3899b145e280c51a8a110ea2365c1b4485185d22142698c49b0d5a27944f689ef0ea219cc33c907d0b261fbc3f683a70be639b406f8cb713ce041408388dd1ede13048884c1780ca41f42e88bf0957f061c383822903d21ab455f8c1d10a241ec1d683af1286241c4bb89dd13b6274c72d875107163be45fd85931e2a177c3f684d71a4e211c7458aff107e37f2428c7ef1b7a214255fc1e9183a061c38382290d5a242c4a3897b13e627944f689ef13a21d4419e87ed1cb231e43f78c0718ea164c55f85df0bba212c533889314ba2c0e167878e957f39643a88d790fb61f5c1c98723084a211c7458aff10621a4420684828a4316342278c17196d0e2619e89d2830f07a40c38a3d13ea1bb450286ef139e28ec518896b125e267c35682e907160d1c1c48593061a35c485680cf1eca364c3dd88cd21fd0e264e7834713ea0e2c1748a05146225ac497899f19ce278c0ff85931aaa2a641868d71215a29e40ea80c901be06d4090859f1426364c5818ea5119a211a0c3c1e90e621bbc0c383891471121e41c88cb090d0e264f882e90716272c02a8c2e841705846cf418783d21cc478c86ed0dde1e0c35685b10416148455f8187131e256c51789c707162fec02a83470fde1fc45778f2e830f0c542d88187127e25cc4e689bf13820e2c5fd82e91b2e0da43a7871504ae31a41b787eb1be6056462c886503050da622787ef158a1a5c1d783b10cb63b620c3ce450e9e1d6c3ae871504ae01543f882e9068e34c46348aad06d20dc44b3899b140628441c48187089e16346f88a6899df07345824c6987160ba41b44abf8b622afc3a7871504ae31a4517838b19dd31a655f8d110eb631a449f8973139a26ec1c583ad1c4e33c2634cd11183a01541b4838b213d14864a3897b13ca27b44de89e7089e16346cb8c69062a41643a7875d0e26130c83a80b91ef620e442488cb10c2148418a80ef134e02b462590cb11b941666cb858d089e32dc3f787ed0d2e062c0fe8b2698d3365c227834712f6251c4858c1d13a229ec63a86c10766214c33ac65b1d49082e2d8855d0cea259c4cd8a2f13e62734501820b068e427c7b289b70b32011c3f787f115de1d7442c8c0120b119d633a8c6913da0e2c1748f65204b3c544d84c698cea31a43038f65216a39143a787130986021c8128583020e) (q (ReplayFast.packedGroup 6 0x1de40098015002e3ad462488ee9b6320445a3480da25627ba19fc33f015a1bdc55580ad0dd6288437b89fd085e282c74d8d9f13610cfe05686eb101a0cfc514865313ea1bdc5558d931a290cfe19f80ad0dd6289c32986f713e62aac2918a10867f02b437b8aab0dd61be419f89eb138a0ba41c58dd3135e367e6cf8ddc882b194c68a433f815a1bdc55586ad0b620cfc485897b13ce251c4f28d9708290cfe05686f715561be46d88c1d1bba453c4e089d5067e26aa6eec8210dee1be4673835f036a16ac093864f178e06748644db18df2367c33c89c11b6226aa6e6c3450fc9367e1a986f70df2339c0da85ab024e04a43d280f70bce036a67fc1c90081300e29b89c0867f0eb419f8e0e8213006c0844aab8b3a295e57d8579010e079248cc28f052a0ffa402c5310bc6336a0f2c5c71f9a173a0a2c0e9067e0c92056c1450f8202b4080880514ae07943bd8ead1ae5201605685d1216228e20f2c0ad028a040460181e51ae60f3440241e582020f2c402414599fe02b408087790ef635cc1e68145101620020a2c101015a33fc3bc877b1ae628946cf8701146628e438e8aab00ca17242e38145027612ec385891900ea0b7463681e4955702b45128d9f155533fe0808f0b19fd36ee075832299ff02b46cf8101100a33fc52b85c903320f2c6b94cff944a2aae5198a390e3a1c462e887d6893f0f2c1e68d72815b02b43e080ad1b3e040437f88090bca127c78587790ef625842e4470789a633fa33cc6530a45126e289850f083a0242081c817168d02b6555849b1b3e040405687070e2219e48a6877b020636ec7568e3e9b771dec75680171f922f2c0098015127a441c6ee88c10066007c45583471df220641868a3f0e46033c06b90fe971b33f438585e71b991c463bc84c10c7b2e3463f85c6815b2aac24d81010d5a08a437a867319ae45343a7877b1e3a24ac4b3899b145e27cc5018e3f0b263f3c31e827308de28444a6844f158a393c6f886970cb6196438881f521be0234056882b105236ec5bc4f1da29a040455586731b3e1bd466b877b20ca3ab61e68f1c8c7b186c57b8ead010e173c2e381970c7a2bea756c583217e3ab2832c0171b1a3cf47e48bcb220e0f7c009801520ca0ba4186893d118200cc00f88ab147e033c06b8ef90cb61964392872314bd335e3bc8cd69f9f31fc7e085c69b9b04ec2e541039b9a125c79e81970206041c01f85cf044a1c440e74c03898219cc3894b8d89822522555cd9f02021fa435685b10dfe45245c6892b12ce266c5178a270ca61ff43a78fcf204e284429b8aab01161a443bc8451180627841028a87175a1dec71f817b17492e360808d9f0dfe4524380914d0ef23f3c5a391530ef645440d78b8d093e0b742e88bbd07fd454e16183cd22a33f245e58017002a24f40098dc711ce0bbc8a7c53716353f3e7e78800980720041618c02a29b45243fe8100a29713044aa4fcf8586186c24b8a911f9e3cf28a4c817020145060c9819d024d3ad600980151d6a239a7c9d0771f262772727c5cf1c9e051449b4eb787963ada89fc2dd07f144864f98a1113c214dc7c95113976e2842888c5c90c9a25860c7816512c1441e1c58fc8a0fb2e5478c4959868207fc1778958a04f162450844b3931e12cc4bf500f802a005c4734baf975e27ea18ec695063a1eea5d7ca21175e2822782c9ed13ce279483a8b6e9cf70f643ff4c0387b638fa30dc61b033a06642e78497180539de0d9864c9c4f0d6c2004d9f82021d8c40a8d9e8c43130c3104d9f8c161ff2664c0f9007d2e1e415900e96830e141cd902695730ba44fa48d18e3e2de405a830f1a92199c2ab414b8e3e2e1a080c10109e228a45a08a37147625ac497899f1c4e1bfc3808e7b13721f4c35685b102961c6c52c815311a113c6278810116821c0437f8ab91c4d2f4e1c38f149573288451187510d5a207c0a5871b14b217ac0058789036643ac1638bd28297207c2f2814b222240c2522c653148917ae52c85eb1571291654989290cd11f7650785238a6e3452278c4f1145a2d0471381010dfe148c52c87dd141e29642f286530a6e0e8c66491208fbb181c2cd8b568a47389c2f284f1145a2d0432981010dfe052c8889141141e14dc83e87dd220e35cc7dc8d9f224113c635684f122262d045158e270a4629640a989b1123e256c4c7871b0fa616c4468c34901aa165c46887b50f6e2912468ca5b0cd207844684841908222d255cca73199113c65a081010dfe389c88985230e3629640a984730d5a39dc3a88ab915263f6473f8787183e078426684f09cef1f4c35685b11326248c4af89b315263f640f0859711a310c4494806111a235e2278c4f11ced148e0a5810116821bfc89f85231c4e44fc5f9cac31e09148e25d852317e545060a5881f2222166c3f38fe71acd44fe2f28e26a27b0d244d34e0384ce380a898c2b9039a089a890cd1513e1444e0808b410e021bfc73d8e268a47148c8974e7b86b6013c2f2881f036a16a45a2849f1cf618243068bc720a63cf27dac26d07010a9e15387f0999305046648fb4854f2bbc15351118a5a2fca887c51f0f0d2c0e4498b02a1bb14643c750d18c0e42ea085c3c50215410e1069042a17b0184468c8d10bc142ee2cd8578a1731c6c85d50b58bc614b4323509f941a3a245085069869e0ef41994d6f8342) (ReplayFast.packedGroup 6 0x24f416b84011602094a5d7c38b05d20d9c8564aab85d22aac3dd46eb9f1e37347c48941175e1bac37b89fa975f3e4c53a87bf175d3e4e2d38533001e3a5e0288e969f1f20945fb81b506be16ac48486f919ce2f1c094812701ee3cf406d82db078a2b8a6e6c38b05d23e3c37c85231b9a26aa7c7c65f07160ba4291893d13563e3c02986451b993e3e2d38b39001e1c6c7c9464586ba19140074b3990421bdc2998b389f131efc5044f619416148c4f6490986be16b44844ba993722ea44f14d258a960c32477c013002e00544774c378f7a27ca617c7311f7129863df89ea900b34944de449f94f210ee346856e815b042c0568a2d1ec210ec51989f10ca628943e08a39141e127c51d8fed0716265c49382e912c63c0c61787d9131a39643918d26893f27c41c5849e8877194c5128c3714761cc441389f10f8228e41c5865b0cb20ba4507853712c6265c4938f89136a2c1450088050b0e23346cb8a6100ca172421d812b0d06074418880cf105a37cc0b64a618ba231fc2aa8d7904e6298266bc2dd03d62e2224fc8170fb21c6c66b849f10013e2606a8e9b149e0c427bbc5a9035a192a7b9c50109e61e327b0c10b0fba27c2792c0d70aa92a4e39081e115252b8629c8ae0986716246194eab9cb63aaa290c6bd0a413c662c98c269e1716648054be38daa2f8a761c5391fed39f63b9880f0ffa182c30a87ff03422c043558bbb05761c647dc84df1f89234639088d095c3009473e490595c22412619c02918651916413864492b31afc4ac4e6d829239b2456c03b115937c62c38df080ab1fa402a4ddd9bba2fda168c0a105a11276233849c9d6b0efc86b4ead832e420a035c01700d53a8e4138fa09d3f208c7bb4e9183fe3f4a536c26f14d9029e35880a68403196c1004e85802e3ad231cc6391f112e363068b8c9a631ad46984e4f904e3e7a6b3c81f1acd0dde40e8376838f196c0e34e4d85d2433a6f4d09b00c9375e1a7905294e3167c5384bdb868e2f6a67bc21f19ed1d2e40e874a9b67182c7854db18f8a375a2bac5110ae934be30890569977063c74845478532151a5c4c35b1b6508063aa82010d252d563a98a4a95bb0f6c7e44a978e623c62085c7bd0f7e042a3f2c54317111c462d5833f86c21f420e5d0f10395042e056810b144e0cfc2ce882517ee1f444db835306ba035433cc9e1139a44e454b433f8216289c51780ad1422209474f867914061acc19f90fe8cf3209451386530b4e1f441a99120867f161c3f2410b815a0cfc085859d0cf220943e8833706a60d7485846798b3a15f47b08ce282170cfc05688250cf2288451189eb0e222b746d88d2f0216449a56ec9fb14461ae472791108e2320942d38b550fa228a41ae83668cf3209419f80ad0cf227b478e89e70ffa2d543a78f8e8cf302b45fb833f0cf2282c38889b114ea27f42178adc97ef20942d5835f0fa11c4641280ad0b4e2d543e88a3106a60d747b94679904a0cfc056871106a61f442d38db11e8a19e2388c825067e02b45fb8f450e221f441af8fcf222232ec3fe83e90a12454a388c8250b563f3c744871d1bd232ec3fe91530a1e1c442e34bf7904a0cfc05685a70fa20d748a68b55904a169c3e8835f06ba014465d8b551d5a0f2c79283e90952149c00b8b52955741dc7448d92867f20845fb833706a63ddc1ae835f1556307419f89eb1d0a26ba19fcc1d1c9a0cfc4de89a70022279219fd14f067e2702726c9c7136200444fe4bf7815a2fdc4f588210fa2169c4f2842f0b3a279c2d589a70b0a2b72008c34500212fde05688210fa216742d585a700a619145fb8a211362282c79989fc97ef0e2c1748bf7135e374c4e24bf787160ba42c2865317ee148c6e6cdcd13811916171825304aa07247eb81f108060a5c3224de99b26281450989b91d46278a5fbc9a90fca26aa58bcc1b0b911f96329842f0d662c5c72686690e9e3e620e5c1cb0e2d186e5db89a689c713ac27187b2867f0e2c3f240ad815a1ef419f80ad1976203c3fe82c30c363ab45fb433f867e186c51889ed015a37a451086f306cd37a630d8a2f13da0cfc86c8a2a9893033c7614b6586720d144d241259e7a004c092461b815a1efc0568b651892186c24b85a11ec215e230dc61b015931268898b65067e02b46248e9f015a393c0568c1d1bd21c7432986fd147e3e4e5f489c09bd3194c7c989ee98932d9405686ad1892289c5018de9142131265b280ad1892393a6f4cb170e9e37a2624c33f16ca3124056511396ca36c40564f8f9eea27925b2c0ad22261bf419f86ad15563f345b290ff1a5f34bc78e4b659f1e1a6c29a467996ca19e4506514da2a23c72889c33f229944465b28a29222643aa5b2c6531d121c745b28a0482173f342e4869b0a6a4444049810aa2a33dcc51489cf13c60ce44a8514da292423c78e912786ce449c5145149a22e28da895ca350ea228f2889ca230ea228a2880c82507f543fe51a8a27140628f45088751162d437e88989b6a19313ac3a650bf94262edc4dc50b19ee628f44fa8a2912a2273a842ca2722722a4a832d0eb1451295e00a90848f9f136429a461b94ae1f3c40087fd0c363b7416183dea01f10bc5024fcf941a41dc8804fcd8976178c2e34f1d901a27d274fc8111d3d393e40888010ffa0f2c1e687791c1f004c8074c49902220043fe83cb079a)))) (q (q (ReplayFast.packedGroup 6 0xa5c3d64ebd871628ba75cc3fd22121002736c6cf13f9380e36789fa85371b14512423f85ba0fe411f829a94a3294400b4dfd842a1fe21ecc3d91fdd376e47983349b3f1ddc71a4357842e0d5c8174ce387be106c2894b5d8eee1c62590c7731775171673e810a8327064c30685c48e232d7400a45c58216171436f882303262a34388801519c51c463b682db16a2326c31b90588b8b064c30685c48887139c22145c58326042c3de86070c121c4437386d90dca17146738b751e7a433c38284f08e23182463385130e2218245904a8d8a22145435045c592221ddc13687190b8a2a347da4b2199c61ddc13687191642130c0214ce38c1a449400980408a470adc15986a2857b0ae415e86a28327042c291819294eb288c4d989c9002227fa4aec46919c51f1e5fb88250b4e12ac55580508c7b29d45cb452389821dd431e41938216064c3b0906b0833099c39b87148327042c20c85230dca257483587c70f923f440c9801522760a5c488495da08e1c42291c419021641ac6cf90470a460a5c89d44198216376c37286d90dce1ef4852906b0a6a01bc20c8e0301b625743bb901d1bfa433a701ca831c06004c2a3891092bb25742618954883341ac0378093083243cc0468e6d032603743e385ab0c9d376e3de810b214a41ac6ed8e73878243ca6edcc671bb6148c020873d0986005c3bb89549bbb1a7c3d64d9f8782319e2898b0115221a8a565c1751f6a39b2020c04100861a9a528c46514a129b600b80151f9d123e04b8095091e171a4a6c2e713b11e6650289cf1372004451445239bb6411c4888017002a010c291471199821ddc00a4523a07a43d2289c6a71b1a1a821f4c775167d0f7e287850b0d41098e35185130d4d042e085860b1d71042e3e282630a46181c085426387d2181c2ce8ce30afa11bc41282631ce63cf41df849a84c7181c2be846f1f36021c2f18c7f1fd6098c1bd83bd077e3d841ef81b50c6b1414327446f828e067456543e98f7e1ef4412871107d217cc304860d08de169c31a905700d6412c74b87cb1d6a3fac2f18651036a42c2237c7bf08de0efc707893d17963bbc6e3446f8f7e1ef423786451f1e1e64867446f9e8a415c841909f175e3af44a643e9904a1efc3de846f0b4e2aac74f849b07820efc035852707d2191c3e885d1210a31fa237c7111b3e339c2378ddd18ce41ac39b849b185a0f04804449ba14a3712237c7bf0f7a11bc24d83c114d9367e3df87bd0c8a367c1e0849b88de126a6cfc35d159605048528feb00ea0b748804711904a0ef41a98b11065a426c38886090c1a4472388c353077a20943888d9f036a16a485a8feb07f9426e15c82b3070610040da88f29b3f0d4c1de88250f7e2b2c3888c8b17ee06d42d58d9f213604a2388cacb11e60cba37cc8210df21c42852c0730bc60e3a842c6ad2172421274bc8250b4e2aac5fb8e96a09714b431b8feb214a412c03a50b1a1622ebc75e9111929a26da842c7d7210a28ba87fca1313c6026c4dc50f38c1a411a804c8ed127a23bc6e38dbd01d2162c06a833b2011435e64b87449bbb377430684f08c8b208437c86450e22014a86aca271406273400889b6a19f23b46de8e0f002223ba859c29703e142c650989e31d7a26e2856c7311859429616a9058a13f20945fb835f036a16ac5e3909b8e06092420044f186be06d4278508b84ce33f438b50839462284c6c9908b16de2812829c825036a16ac3254dfd86be06d42d5812299e714dc4ea446f8bc63fac23783c1077e01ac1d3914b0e9e1fbc829446f98fe380c638846e975f2ebc5054a6d950601948968f451bfa31c438d8c6c930b0b9c4c2494d936226cc74489ae89372a0c2e3869b071e11bc00a8a6d19e60a54852446fa25a130c03285e3088625544a6849b08dd414e5188a13140a3dd45144f45945e289c7a29052a0af278c5d389daa0a743fc51750478832051c6ed8c0501191066049809508313ae675c810aa0170f0c4004ff783be35427f6c0d506213f4e48d8957131629a27e7c043007e160a7d0c9e105ce27844db8f9f86762f5a7cccd8d1ded391607f83591c890b6616c821304a539167228d329f27041c79e4f8980c222d42194f618af215f40438f6083d307a42c141eb83d61a0a7b0cc1b0b9d3a5614a81f2951b0a645464e4596020cc2546c74d21922a324d0c71b13412e865ba8f3d1742371a428c45110a1373641d8b790096076c11e4841809a2104219441989861062633c4c11c8a41f25d7d09f14112e9e86a89e08fbb03b487944f18b562f1a056c0ad0be6148c51689f10c1a18243058d73147613c43ee8653144a20345958a32901b209c16d87310ece1eaa379c355208d148e05685230de627b43298a608de7182c304860d0be61ef44068a2f07162e9c51587d90e3a1bca5d3cbcb141620942f98f8f05b626c475e89db06a60f1431c8400901b194c4068ba70f7e28244a089fa974f20942d3863506ce2aae1ae8c66901b194c6e045238a463d82379c7bf1441148e056860b0c12183429189f50f7a3f2483a89e70de627942278587147e30741a983c5174e0cba379c9f30c6a1efc40645238f7a148a375c5a71d29148e17480ad0a4628fc50846359f1e1bdc7c945238c1a182430585f30dd62aac31a852314121bcc8594635904a2fdc5d7835d0fa218d42d380530a46) (q (ReplayFast.packedGroup 6 0x5400b8013008600f45ba849b17720de224dc2e3104e14cc37d824f094e1ecc340849a86f32f2c00b80150026007c3a88017002a004c59587ef0be617dc1d388d9005a371c52a837898a70b8c37d8c60893713a4220437989362372052c017002a004c74287d9014a24e444c9106814b3a143ec8017002a004c4738c73003e2fbc0b18537119a01ac6b98017002a004c47386c9118222ac019801f1d0a301c3ec80a51aed0cce00b8015002600f45ba8253049e0cdc1a7835b03a2371c1bc88ec824b2c84814406b866601ac59087bf1796005400980171d96007c4738125092236f40ef8aed07a9049600b801500262f2c0929087127a040c68f853f1d9600f479e8b7511de1c0c2278b4500da23b46298dc6824b209400a80170026010c01e8bf70fa20d743df8e39219d01ae00a8013002e3b2c03587bd00821efc896406b86661f2c7658017002a004c01e87bd0f7e01ac09286e50dce433a199c7c90b4e16ac79e8b75212a0ccc8045095802e005400990290082421c49e8015002e004c765801f1796042c8398d1ea013421c00b8015002600f45ba90090f7e0d740f850878b3a3cda199c35307920cca79bc015210d3b2e00a80170026010c01e8ecb1d3223ba765c015002e004c84a86df0216347c3df88e71e6e14e42178c731d95425600a801700261efc473842f18e6425468f85390f7a3b2c71f5095802a005c0098043167a042a74cc5a71d3131ce2c28015002e004c01e8c73127a162c4768125212a31cc49e858b06be23b2852c1df03fe08d274cc6f71d3131ce00b8585002600546395095802a004c00b858518e642546b950738bee2caa827c06f04ce22fa825cb770fd9356e2278c1e95eb166c57a4a8781d62a1c34b86950eaa356a07cc1770be100fe07e80f90e2200fa818c577033e144a80dc5a1201f11843728fbf8af22a34289819f0afd034e069855495c32b843f64da9963e36a407e901a9f7b1ee41a4830c84c718a423382170dba098c8798fbf0082316c7de8f92892320942d38aaa8303261c081899e816714e47a387d70aa60a140af84d516f2018445a88e5201e02cc17f84910f7502ce00380b30301403e29c855309aa10bc3954faf800e02c47618e0709f313e42584f498be601926c9cd9302063ada791caf3214e0c9a713cad9140d37767a1855719ff280c2178a2696a3148c5a84b818c262e02226c1ff089a1d4c34b40a9842602a238fc9ef13d6307c4f640898e3e02225f3c74118a12d7e4f18a3103fe29e2378c6e50de241ca3cecd3b06620cbc309860f160114be17380ba89233b3439544579d1a1caa16fc6e706ad0a2641c88bd0a6e2eac2b58be7000e115a0f8c25304a20b740f8423f961e18a41e38a9081eb013c1ad8de905c6413c5c48b75035603d414b8289052a08fc8a08b3d0d3e124416f40f5809e0b8c1ad904f1712084429781ab16be37a403a81f101ea33fc22d8435094e1e747138403033a05cc08f479d8f3a343a07ac35b01b203d2297c07100e614bc0f884390e8a37742534f0786b6013c89382528203040c0804eb78a7214dc5034de9842a0b5c1294db3812e024c16b825316020fe2643c4e91f9503d607a81ab190d304662f82171bfd26561a482ed13292b7e28485150c9d2b2629c8a1e956f15f407e8a6c92cb0d74305c8250fa117163de8a3c853f06e414f827b04123d2416743eb9252155a1d4c5d5176d0dd677c89e885eb3c1c186417f82fe05f41914199a01e28a2081c5c502061de43058f228207040c40b860b182206643fe88010ef635cc1eb80ac8207182c40b8adf102e040c3058ac90c163d8478d8a56825f1cdc4b287aa8207205c3058c111b66066408183750ffa20046e791531e361d3c1d38de90a6e16247e48013002a2f2c6e388c1115600cc35b82ef0f76196432d8e5b0fca3cc442b83a9105601fc097825905e90dd630583751d6e20020ccc60b15ee0fac536819d03322bec55b85cf0b36021a6d9c60b214a412a1bac60b1b6617948a7880106ea3ebc0098f6f1f9a1c2c8184faf8bca3eba1bac5eb06ea1f9a640c5271901295e00b8a56a2ab3c243c384d509ae4282081c60b0205454e78d893ca2a30b2c4274c4f9732313c3c34f318e463cc28a7c60b1b660b0c40043eb87d62bda713c1ab1c4d42e63b88e7a9fbf106c2354eab883e156a536c01314d92a663e98fde8fcb396c54c8eaa87530bbc63c88510fca42e44158205075203ac194408b8eaa022a8a6c1ff0475449e5c481c9044d448620d81e4a23b0cf44ea5113867a2772884c84716f220c485c80eb1c45440609b836e8117081404550f3842e1fe247ec03b006e23f44a750b9909e20ac0758924a16b00ec01b90b18172253a817c6cf0da226fa6d1cce9146640bc5114ce999d2368c4e54e03853628cc51186c913fd0a6e701829b1401427e500842f1449380e3618e029b932dd46e4509b8dce367a3eec5370f76196c71687dd175905be1fd84011fd60a640b783a49ddf3bbc4fe86c91441421608b896ea10736b44b9504b87863712817c6cb139137865138de1139903ce50889b713c20d240794cdf86b6337a7f7ca35071627ba75ecebd13d933d620d8cf49f1f01442534f6187961dec4014f4580ca171c2e484bb02762e5447d41e9888a11f40f44eef8d621af44fd4e6d8d6e39b216fc2df04aa) (ReplayFast.packedGroup 6 0x2f2a00fc31d0fda17cc03680411c7e0054009801703a62f2c5dd8761003e39645ba831d0fde3cf4016837107661fb40c683a7118200cc5f585ff11b2292c6e288c11156131c4c68a66805b01ac0168dbd002e005400988dd00aa005c009801503a62f2c02182f30fdd01060168dbd00d6005c00a8013063a010446e80550fdd01060098017002a00b43e0806b03a62f2c18e8f3d0fde1fb41d385f3071e0104384849706da24f460b8beb1a3d0e3e0e98bcb002a005c00980430ec243d2193c30f0616057c1428f38863b005400b801303a62f2c02182f38e9e43d213bc047090d074e00a801700260bcc46e806b1ae600b46de83471e7a2dd40e9906d06e1074e0358d73005a36f435f8013002e00540e98937068e3cf45ba83a704ee0b9c7e142f380d635cc0168dbd0d7e004c00b801503a624dc1a382e904ef1f0447386531fed074e13b902903a60a9a178c3411c21074e24f8015002e004c639806b1ae600b46de86bf04ee40a446088ab0066074c3f787f115de1d7433f834103fe42bc19383330f6e0bcc1788d4d063a062c2038d371072154c46d831b8baa180a0e9c015002e004c79e8b7506e209dc814806b1ae631cc2b887ed0eba005400b8013118222ac0e98bad06361f720e9c06b1ae609dc8148c73005a36f435f857116461fb43ae8017002a004c4608033076a292c0ff83411656295c3a78365093e22ec42f88ab127a0e3c34a8f4b081e1ee46ce853b064a1154078804717c608ec0e982d0881f01ac6b9802d1b7a1afc13b9029002a005c0098f4b03fe1a543f6875d1646010c46088ab00663cf43dd8d4d0892103c47788b70af623621c7c8ab00661ed43db865b0cb210641928831015e3d0c2aa88d90ba2181c1c74571893e005400b801318e601ac6b9802d1b7a1afc13b9029118222ac01987eb031a39442b8867f068207fc5458259089a1edc32c8839064a20c446d80af1e86180a33fc017002a004c79e8b7506e115c6639806b1ae600b46de86bf04ee40a4728849f1162005400b8013115600cc79e8b751a6207f41d9869312721ed432c8705106223b41a380cf1af22efc2ab85dd008e10ca24fc015002e004c0358d73005a36f435f82772052230445580331e7a2dd41a3898d054e0d9424f85710fda063433f81fd07660a843498939046a1ed438281db11da211c340c5dd17b119fe4528853076e17ae0ff844c8ae309dc8148015002e004c153849f118200cc79e8b750eb61d7442983b506e30dc449c42a780d635cc4c6802d1b7a0d1c00b80150026230401988dd220e01546f682a70fdd127e13b9029002e005400988c100661fbc3f88aef0eba17cc429860100d91136591875b09fa1a5a204c7b705d60bb441884b510a61d743494371877a0cd2199c7b90f6a1afc54587eb215d09de00b8015002609dc473865300d635cc0168dbd0d7e0d1c40c8ff684ef005c00a80131de2040c68f85d504ee005400b80130206347c639806b1ae600b46de86bf1e8e3d0c0af85d50fae0a1445588c10a72154c26a884b11c62de45b18863108e22c432f8365174233ac20484330e5611342584277802e004c00a8eb284b307fc1a086bf0d261edc19283210312196434b8e510a4203a40758d371056233c5df402f89ae00bc5bc41258a7e17dc45b8c0d0ad501b6536893c807b0dc462e827704b100b600b802d00da049449e402d805a295c171803d1c1e1bbc199403d80da24f43038d1f007a23bc639849f0b3e3c84476449f80da3cdc49e402d80da24f400b8015002600b44988ad714d9049600a80131f9d00b60168125179500b6036893d002e0054009802d1a5e3f3a016c06d127a00f4477806b1ae61d443678229002e005400988c111562cac3f785f3074e450c016859f1b8e23b41a18c79093e38fc7448f3105ce32bc5eb8e591e7d127e00b8013002a01ac6b983b306861b3c46088ab0f820b9c5eb80d51e2a239c0f0889f0ca6307c0b187071d1500f600a80170026010c01e8f3d16ea166c2c085f31a5e2a945e583791656007a1bcc5330df612aa036c06b1ae631cc00b80150026230401e88ab00663cf45ba80a52052040c0368d1f1b8e14fc1bc801f10320cf43dd8b211796196432d849f09360744477857111da03a467089950ade388c2fc8d368ae316a45a2449f814a40a400b8015002620640818d1f0a7e1eec24f865311cd127e052902906f23cf45ba806d1b8e00540098017003e20640818d1f0a7e1eec0358d73067a31cc29f8017002a004c460803d115600cc5ba8659093623bc37a825106b623b4074849e89372a7c35b853f16de113c5e485f9150d0de61bc86e31796005c00a80130dde239c32980a52052040c68f853f10321eea1bcc2e3014a40a40818d1f0a7e3cf45ba806d1b8e205c0358d73002a005c0098043007a094c127835b11da03a41bc88ef17921aa45e543798a66129c3d9867f216502960358d7318e6005c00a8013007a2dd424d88ef014a2f2c1bc86bd089e0b8c2f58253069e0d6c6e388ed01d22e8c63187eb0ae117ae24d88ef00d602945e58c730202018c68f40a5893623bc3f4855d00d631cc00a80170026010c79e8b750d4e2eec56986ad0dc61b743a78dc7003e239c7818a5511ba029449b839b0a6e10bc2a985d1103e1f9c38d87870a3217ac3f0862719b5029662b80a48937))) (q (ReplayFast.packedGroup 6 0x3d444ff8f99141a161c4be810b143228d42ea85390f7e2e7c5114f999c3a25f40858a191ea227fc5158f991f3e3de45064f9f808228da7ccc9dd12fa042c50c853914560b9c3df8b1b14453e362f98d3a9ea325f47a8897d14563e344ee82e70f7e288c32980ba9f1b3e341af881107920cb440087ff189614546c64f8d92fa16b43df84911ef228341af87bd146a288c5158825036a3e3478e83bd1bda0cb420083971ff93e3629f84149ef30d7c3cec0ff0f393d667a38a189ea3042c50c4e7d81be351a4bec8251cfa28dc4be8a0d1ea20d643df8db920ee288c4ff8587085e1ef451a82df0aa6175450c8193222d3d464ee835f0f7e288c6dc89ff17ee1b9c4e48ce70672121679380c90909382e2d5835f17ee06d437286e71c163c6c6738dc7178d25f680d896d13ba31244e4833912f931263738bf692fb1efc51187bd146a25b44ee82e713fe25f41c98fef1d1e264c4af8923032610bc50c85d50a722b9c2ac87bb0e4e31224bece8f1326257c491830b0fb21f6c18681d909ae358c0b0897c9c8b1b9472a8b0692db0d642d28d3b148e39144b68f509c8b169452384691a760684722432ba0420f1c3538adb0656404a7a8d0370aee316a7a5c9dd0dfb342c51546f18dfa28dc37889ce9e7f34ac0f84c6f98de2c1a1ebc4670d410afe1eb8012844b0afc1124f3d934e27944de801113d53cde04a81af0c263f42790d11113713bc63118fa8887b26b44eb843d13853b4631f8e0e9d9717b45614eb3833e3fe2742c539142939de29c89c29ceb26ec4d2801113a52a264eb890d942a270c0e289ac805b2a2448690b9005938fe17489bc9c73031c046490d921a36c47684e258ffe06843fe4e17879a0ffa708ce17142933e616082b30f5531be2d086e508c2389460fc5151741145e4bd8947010905c67e8807102e23e32275c1b5104e100a265c7ad07ee1ea207bc4eb0a8e307a034c3371a220d2419e8069104e205c4e78367137a132c4d181b51bda0e5c7f5839918963fec19680f70a2e053463f869b065a3e6400945178706073415c822318de004c80e8465096e1494590851709d233e26f6c3f90c2a0a1c1bd46159ffa0cb2034c9a3036a01a4265840107fa0a447fe832d09970f241de89cf06ce26f2034c9a3036a132c7078dc91bda004c295861501fe2704034807300de0b842f884030802040c2a383a7139e39546fb40699c1e273463f89c31c2201a41fe4e11874e0f247a689ce9c1f38446284615934606d426585d1139a18541fe83bd17f626f230ac9a3036a37246f680130a56132c2a38615074e0f241f089cf1caa41e230ac177134606d430a84009bdb268c26581b5078e03ec6f683fd080205dc30ac2911c71132e0da8dc91c1e132c00983c701f60ff420082910c2a16a4673811f02e638e67fd83a48c2b06d46c79000899727340da890312e614ac328864d0b3e17cc30486151382300c4e189cf0baa16ec2dc87db0fae3d3417984cb030a3502707c1b51b9237b4009852b0c9a143428a8e0f0af61d243894e1187423e92707c7330fce0f8434e4ded836a0f1c2bd85ed0a623e2c3264dc985b641426e3cdb1168d37160da85a90ca1070632d87bb03821a52604cedd1d523024009448d891a419a6d8c6151b6136f61fe8403056a0b926d8c617002534e62888d31833e004a697c355208134ae00e8d2a835306a45184d1f8eca1d9c00948d19f82386a05ac59701aa0d2439080b50aae2abc3dc88d0816b03541a480b50cce265418981631d5d338632986570411109e416842714cd337677c89f499b71c542878716994b1dd466e44df8e2a1c6426f84c4993706840094c87869e2c42639c3cf1ce92a4e3578a928c4b18940094c618ef2004a60fc37d051a05ac03a4c1785ce3e7a541c06515060232606c26f07012ffe4138e7697c7196469c41d3879a0f2c0e942c58026086c7f9877705892f2e3098f509777119c7df4ba18afe40c42bc458f9b62283c4da858f140106460c8864896eb165c4d94b21a03a1c4c48884b700252b9636d8adb951a144a548d03f136a1654500493192622852543c0970eea3d62477c4df1f8a23ba536c19f178d295e3ba8777002524f67e382bb12730f040094247848e100a49bc07505ba3b62498c6c31431023e40f81af1f460ff2046c08d011d024643581a6811f0244047801291df1c2c35048ed8ec21cd43d684d90e2506a641381a891bb2b9c50f41a985c606a239bc7350a621ea20d4c6e30ec21eac64d87b10a56310400981a90e6e1d8438c88dd167906a637187610f6214ac3d58b951882004c39b8c9b0d4606a4108809304e2239e7f583c107fd23767e08fc491b706d446d48d182c6234246dc5a919bd236665286aa919f0d7c2d287d09183175450f476d8eda1dac00948ab8c9a192c29985ae903319742c146a986a230f4197467f8bee28722bdc81f15860ff22b8cadb098218642e3816b0eea333c4a4907d14b2432224fc7ed1475125e50a86c71385121e51386c71399112640b8e0a881f0a1c172438f803a01cc64343798b222ffa1b8c5a9009e0de2131d0f304c6085c3148a91033a0cc218ec037007229e44a142f38fda0ab43f8406d8dbe1b9c1b3404386b62b92020c5390bee3de2019c9e317d62752016c3db0025005e21789a88027007c8148015002e004c02181d31b92) (q (ReplayFast.packedGroup 6 0x157485389f1134e242c4bd894700561f3c4f5402b8a6e162406986eb14ce2eb42ff86010e521f5c3ec8281005603342a88da50cdd00ae1a185890a6e155c0158429034e21ac437884f1a9a388a069c5df01a51f3e4f889a7068615748538315121625ec4a387c113e63074375907f175a0e441c986010bfe299c78742ad8f9e3f240d781a321b6106c15647cf8a160ab62e385d117b10a9e0ca89f119760ab44f9897b128e2c9c4c682a6855b06544f881890c022eb2153c3a705420ab40ca82f30bee27a42f9829d0f8606544f889f30dd62744485897b0f9e27bc72c8061119622ac38d82a70ba21f6c5db83851cc6269a153cfcd0fd2172434d8621054e436c47d819718b61e02455c7890f1a1b3c28f47cf93a2197c0ca89f113e61bac2ae890b12f61e0c30d806111ca1f3c2e885c9152e0a9c4b08c4b11551f3e375872b0fad1bae2ee90a109aa1f5a30dc273152e0194153445f921625ec28b8d3710fe081c62643db93a242e46d888010ffa0f6c3b78fc8832b1ef44f987bf13a2186c2e885d513d2042c16f819506a620940618f3d0b4e36da061c825021616ac8298db9036a182467381290ca21f3c061419593a21ef44f985d513d2042c16f85d110421b7c0ca83590b561f420cac6df10421efc0288f3d1d32169c29986eb08be191c5a881951f91186e30d87bd13e6157483a87bf13d629f45f789ee94fb27ac4848a7d13c939c62f985772095396e36e872d847e2df2059c0b31e8509fe214842f1b76242c4bd89470e5a0a1413f830b1ece37326b1c3470d963584336872d050a358a6e3c3010f7536ee17680cf061d35463da87b91aa102d61a381df17ae2f643db80b51db5340640488b299d336c44004cdd93e60b9c3de89f1068e08a43e08ce91ee227ac485897b128e337465e830f182e057c0678d0114b635846bb86571d9a3abc13e8dcc9a0327cc11487c11ee21ef44f8834705ce27ac65e890b12f60c9a66ec7c11ee2299262ac87f0411109e6d2866b0cd207642134b8d8b363efa23ac47508f6154a3eec5890fb9126e2c6849a8ceb1edc33a4ac785ce36ea018c31500611abe2c98ac688df0bbc710408b8d5e022a0a4c7730e2504f60cf846e811b04f4046414382860232082c1050119036606c808c81b70524046401b8036036a0a6c01b0299054600d8150803300640a64b5d935a3d1c4db4acb8b2e39a2563c5391ce1133629c85d3099a154a541c817116523467ff8ce691673aa46e348818bf21dee0768bac8ef32b9c503470f86ce27a2385cb9f136519ce0d9888088e30074238406b9022373c3fe88010ef20f340354521901e20043ff84958ef636c221bd0610fad0e363a88a8a8437100c74883fc827f28f489587ee815b367c1f4406598fe2342006c13f0f7e040c03287390e62003467e81530e36086c01c838d015a28444898a131306283c50589e70d6e1d443f68b991e62396c69387ee815b1c6c398873919fa054c081800d00ca04fc10d8039071a16c405685370b122cc421b89f5147a06045188f311cb61f9435b8a6711a623242908b990c0a062c2b78b6109291486716894108a61256347910e886f2cc42c4853700722ba421b89ed145e263c6d08f311cb633346938c54886f162429b8ae9166200e435b8751157a2cac73f91550f0e1e240c682a9109e214c4638b7910fa147c1668521089e0704103438d9246264c51a8a37145627bc5068d970fb20e343eb8f950bba10dc5bc421b8e721cc4006871b043628d47f787d8886f349c62a884e827f1cf463f8cfd223e181c00a85c9098604fc046421b8436019439c8a2f001a1c6c75e87d884371efc0818739001a33f40a9871b0436242c4bd89f113e627d435b87510fda1f6479887890d2e1fbc13e8e5f1d15086e3df81030e361cc439c85b11df228f44b3899b147244ac35b87870fda2e6434b87ef1b420ec442c884f0b123c2422788b2802b1efc032873d18fe003467e87390e621c6c88f86070d363f0438785c9002a059410d86070b920074081826b1836167c7cd85790c92146424a8ead06b6423c849914919ba0d9c4de89ed0ea20bda135c57d0b06166c236421b843219f40e7406580ca09ac260870b086e005410d86730d4510de135873d1f8109ae03280190e7a31fc006911f04d610dc38c8b13150602543048f6e950700747f8443780ca1dd45c6801484d709ac5ae40c7818e0052032c73d18fe10dc0468065224a130c5ae8673057910de08187bf0e7a31fc0068cfd027e172434d85cd0be6181c306870b002619cc2898f81088a10dc69f8d00886f284c4ea8cf113cd031e7f98b5c801b1efc00685f319fa0504081873d0c0e31fc3068609002609b42e684c30e163ed43a38c731d0e0e1458084371476284c4f18a83011a16cc0634a83a10207445324437801a33f40a0873d18fe17342f984368b9f3ed400944378e1e2bac1c1400d99fa050439e8437001a303221bccfd02822b1c39e8a83086e02342a38aca886f2a0c26085cf02d6052403a8437011932ee29b858915d129de0da85a90c910fa61f48012818b0ef478b88f507363ad41fd83fd198e103c1438075162225e4062808d19761cfc53b86209a47348c68747f3876632c43f94e91856a4012360c34104b23a4436080ed0f6a1edc33a85411962214a65ac391196a1f625cfc5ab0f7a) (ReplayFast.packedGroup 6 0x26244e88d9708e626f417d845f054e2ed42d489a685f705c44f8890b128e06940da89a701aa2b2c08c8429170d0a9e1a7881f1bae0a9c7e48f8b078e193c296857a854f149c56f864f18a617cc59589ee814b00ac4f9817113e200544f380cd13da1f044f5865320ea262440f89d10b121eec40289f5227a0d1c17d85a9189606d44de85571bae107c64080a48057263423980cd13da00544028a7d13ce209c83a89f50fa600ac0b889f10b121fc43f6856b054e1a2c5b4402b819a27b400a89e7100a27d43e9847314fa2a9c413907502e227c46cb8533121625ec4a385f30bee18044f48517109e292c4548b05134e00ac5ec86eb076e17445bc87ef17fe09cc3a79062954f1d743f783b3104e0a9a53ec9f513ce05c44f8890b12f6251c4f786b70ea2365c59586011cb226347988b84900b00544f38473020627a440283d915062742402c01513ce040c4f4853f019a27b432f865313121c1c4f982ad13de0f6e7ae86530f762bb417e87d8855b204c1ed4015802a0ab418a859b019a27b452989f5100a1f0460e89f314fa31d456e8827154d2b764c6831513da242c4bd894713de43a43a88c071cb23cc43f78a670fc62974226878f03fe2112553c015055a20140b889f10b3614cc553857d160a193c06f89a7034a308a553c60f0c2620347e44a7d82e227c435b86bf13de26f4413853305c61ecc38d87450fae06cc2e88d8e901f06d44138042900b005418a859b019a27b44f58653183a20144f98d67017627a2402c0cd13da294c4f5859b1e3a209c29988051a3e06bc55340158b3605c44f88015066e203c89e401593a2166c06689ed02e227c44bd894714c2269c00a89eb0ca61ac453e89f31ace207c4f480d50b2e14e45ec87bb0ba2175c1768a4507d61c6c78f831294fb274400a8a7c900b14cc4138c53100a1ea253ec17104331f4c3e140158b3629844d380cd13da05c44f887c113e6165c06a8f4313d2434457d844508ba116408381051f9208647f98015221a203438a81d113de1d3c5eb86b7184929861a8879c94a7166c30885790afa205c7aa48e5960e118460f8a52819b0334337c46117190ab60b8833d13e1033622489f5055a279c0b889f1121625ec4a38c570cde1f044f985891976263437587e313de0334319466f93ce05c44f8858913d611244fa82ad062a279c0b889f1121625ec4a388e513de1b0c53e87d319ba307483a89bd067a2da44b086551b3e0fa40d78a61156619942ab8e9b019219bc4d346658cca3b8a559cf0d0aa635e47584a6182e227c4361897b128e09cc39081e100ca19c418789e90aa217dc57048e5889227d415689e70c662394066c9f30a66209c3c18171121625ec4a380cd160a371430685d1016627a2472c17118ca1d847274449902e112447243d98a7e05c44f8890b12f6251c4f587c113e616242ea8b690aaa428406b840d1e8e1f5c05983910e463e22156c2ad13e61f040b889f113ce16244e88ab318960d441f483c522510ab64e887d313ce0ab41ec89f514c214cc4138633054e06bc3f885f30c9d29860b889f113a2279c1ea89bd07b227d465d8473121625ec4a389ef1e621b444c68e5900c22de4465851f1a52213c3008bad0c8706243f843d9902e0f62319c533104e2d443b68b3e855b279c2c285a920ea27441ea89bd14c227cc0b889f1134e2acc06a85550baa27a408189f51d36107c2e8805115ba0e9c15386330c86172425388f318b6431c1564add8fde1fc43a785f31f021a8c3508fe90b92087422d90da9567279c83a89d107aa26f45308a7d82e21f0a530c9a702e227c44bd89470f8244f44f5860b8d9603542aa8e9b09a624121eac21716fa0d3c6ff417182e229820cac3530c1505c60ca89ef02e21ef45f789f2832b06541ea86df1046003c3e887bf1ee20d7c1a989a7182e27420cac5a70b56269c4f280d502e2227c53041718ba20f540ca86df0db21b9c3728ce702e23cf4061c5ab104a414c0da835f1c16049c32880c3033e141c313417187aa065437286df0ba2167441287bd13e617544f4860712ba191c0b8853509b242420cac5d1032a279c2ce87bd13e617544f48afb0f9b181c2ce88252232192a0cac195156616ac53e89a700a615741ea89d1183a0cec07487bf0f9a3cf463d8f3e956706545fb88250fa21efc1ae8f3c832b0f542d387bd13e617544f485bb13ce2fdc24889a70f7e06547b88c1694fb0c540ca45bb88c232521eac7bf1566274453e83d513da16ec3de89f31e7a191478e45bb86a61ef404c85ba9567042c4f489eb062a27b429c86531cf129f608583d514fa27b2407c79d13a10f5608589e913da27ac55983d50baa2b744d3880f191a26f447c890913dd2b765db8adc956727944f58ab30b0e2b7670e89e69567042c4f487bd13e6175462189e494fb27a44f5865313ea29f44f286b30082279c2d287bd13e63c740078f71152929f64848f1d186d1a363db868d064925860ec8d511d1923ee0da8351080123966d88b091e363f221ecc3d91b622c2456e88008f9f3d944d347079a022742362c7071a2d0bd606b82f48a83150462741dd8d8a1c840ee8d768b773c744f945b98a7216ec2dc8faf026a0204258472985c614cc37d8bde8cdf0d6c6b640cd93e627c44d383430aba429c4bd8947175a18042ff802b14960ecc5598f228057)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b2c2ab80cf02921f4c0f08b670ce2194c390828513da27bc6b18a65005507965bc8ecd1b8e19b20a4c05f09ae133c2138d611e5d012621786c90b261ed43368b7303be07840ec8d4910762de426b84d10ab6122c06a8048814b27cc0b1817113e200544f28593121625ec4a387c305f602944e88c1d067a35e43ed87d707221c6c20481e5119a154c3dd884716f2212c210885f1062218c47184570386196c190832513da0624078813504ca27d4081814913d212bc761426599761f8a0f2c9f302e21f0c17d80a513a227c400a89e50b261f5c38d8409134e1f6c1c88d790a7214ec83a89e9088e1c8c4f786070b3e2bec2bc80fd03ca106c1328cc8888f269c0b1890b12f6251c4238831036e181c2cf8afb0af24484664440982c605c44f8801513ca164c4bd894701aa305c2ad8f430aaa074420f842b13d21a0c67d8408814b0bec0b887c313e6058c4f8801513ca164c485897b128e35e43eb871b014a269c89e80d50aaa156c7a187b90a76107c21589e917ae07446e5845e814b02944f383d98b3e2982052c17113e200544f2859313e60bec1a88c4b0fae1c6c3ed83911af2058c485897b128e14dc5c98b97119a0bfc210884716f228fc418886316c6196c4f6844913ea32ec2588ceb13d2333c05291291f910bee0b887c313e6058c4f8801513ca164c485897b128e17442ea85dd13d2040c4fa82fb01920354067854b134e0f644f38499062a145c3ec8391108e13fc0da835110be339c223811f1062037c0db8bad1e922afa28bc499062a05c43e185d113e617544f482fb01aa269c1ec89e70a96033c08189f50bba058c4f8801513ca164c485897b128e1c6c28b884710be111c41881b70d36188455f860a888f111c6fd8f7b01dd182e38d860b18963f22305cfb90de60cd4863910a8a2f1c6c08189f504e61c944f7861b0d3618843b38065185e1c5486582b9157e0cd224cc1710f8617444f985d513d20bec06a89a707b2279c08189f50bba058c4f8890b12f6251c4e88c1d067a32ec63a8ef3149632d453343d9802a447c3038f650b3e172457d8f9b0af2065c24e850b1f924454006877721950bee4f985d513d2040c4fa85dd0ba205c43e1816313e20054485897b128e0bec4e88c1d07b20cf41c8883714ce21c477f830f18ea3bcc52584ef1976279c88f86070b92126460d8fbb036a167c038864b0c92209c29a4499802a26440e8817113e227942c98afb0b3e269c5a689bd07b6003434142fb85f627cc2ea89e9020627d42ee85d102e21f0c32f816313e200544f28593121625ec4a387d90722211c5bc883710e23bfc27f89bd17b62d346a489a70aae1264210868510620bb442687ba89ff00544f2817113e20d3c1ed872d13da13fc196832f12f2084c06f8b61001a1a6c31089e71f3a3f2227fc69b014912664f689f30baa27a408189f502e227c400a89e50b2625ec4a38f6513ce3c1465d8bc90c02037c427875d0d510bee4f985d513d205c43e189f1002a27942c9871b0faa0bec29e82ed0aae0c44186841f03a20d1c22fc683081326f41edc6dd02010bee38d89f30baa27a42e886210faa17740b1801513ca242c4bd894705f610842a483d907b61024423883105d61eec0df831088131c6c1398725050601944f783131a3e099419b8715157e3f1c19743db82c605c44f8890b12f6251c4d3913d20fe3d9c01743d982e227c44e88c1d21c90bee0b889f1002a27942c98aaf0aae269c3dc90751eca0c3419e89d082c7058c4f587c1131a27ca0b1c17113e200544f28593085e058c06b833d05ce3b1c2ad416382e200544f2842f01ae27c42c989d10aae156c29c907502c627a47de87ce855b16344f342a7867a0b9c63a427f86a213aa10cc761019b2ac40978b12816b1b8c7d640a5878a0f1c7e4402b937a40cc4e84015814a005401589ed0dc227bc37489bd0db627ac356817113e2242c4bd89471ee20d1c3e18d510fa602d466e89a71b222742052c015005627b437089ef0dd226f436d89eb0d5a05c44f8890b12f6251c4f390750b123dc41a38cbd016a24143e189a701921f4c66e89d106a2312c2d481b5125a048c0228499203a35a2015c015014a26f437d89ef0dea27ac0b88685020227a406689f514a600ac4f389f30a7e0f6a066c0150df627bc37a81710d0a04044f490730e3e1d444f384450fda17cc85d40a5802a1ab40b889f1068e033437689eb17d2194c1148f710cda1354342810113d2029418a82ad13ea37e4490890b12f6251c10c83270f720bac17684291062102446185fd0fe212c445b421982e2005406686ed04310336052801502e227c41148685020227a423987010f8227cc2ea853917b2269c2d48a61150629f2052c0150d5a05c44f883470d0a04044f4847313a230740ff8a7b14f2062405289ef19ba23e41ec8add13ce294c4fa40a582e227c41a386ad13a2307453d81ff14f2062411489470f061bb44f58f710ca63f6c82d8c4d124208d427f82d0805705c400a8685020227a429c87c113d6194c4c48706802b20144fa801513ce03344f6817113e2242c4bd8947005627cc3e089eb20ea194c35885891b2e1eec05282a70c162fa40ef866d085210c420489050c02035c595827e854f05c44f880cd13da20144fa802b13e61f044f5801513ce029405390750ca616243dd82ed05d6) (q (ReplayFast.packedGroup 6 0xba42d68aec960f376463442a587160ba41b58e4d054a3762576c3570f752b7630888171ec22b72570c8170ee6188256dcadb102e188478d8c6095bb205c76e8f1b00252b6e40b8dce955f205c19b834700d22abc6d883cb05ae10040da8ea921d92abe19e881702062d1c7a389d6954f0fec82f816e949b194c504452392c6249c52640ab8f521eac35186a10a5614cc29180ab044129864098a6092a31cc466947858dde0b8c1a782548b5b16d42a281bb1c9915d676687ba8a173a3c3928a2286af0a0c80c878484c309841ab838b00d63d1c50f42618f7e0d5c1c581030522042c373896504c22544514426182060a4484d86e704c240cc3b08b3d13c6142c4c290291372386c7a285ad098615d24a8d0d9146d22a65b289bb0676268a385c07f026d153638d80cd8ec2033438a4357904a1534085866307160ba44a887bf154e43643858bf70fa216142d3859d06ae23fc49d8017136626a44d586450a6e2e5c4d188cd0aae1eec2ef86cd1ac2033c762435792a22094174838b0e161f442ce85a70b0a1efc06a88a91ba62abc1ab864513b92abe6018d8b137d1c2e36f86e70e16374c4e44aa78a9a042c4a8806d104a1efc1c582e917ee1f444d785a711523fb46e9805313b207445d989c492a30e2c174833706ba0d7c186895101aa35d24a8c38b05d20c344a88d428a9b15346f58aa717ee1efc36f8a1521b22862553c38b05d226b44548dd313ae0b7c4e1454d8a9a37ac6f2454d871615347a38a168a9b0e2c1748e890ca61eec75b85391432153473b8a7d8b3a003a2a6c1df0d6a15341884887910e377a530cf1b1a3e18866e7862092fb1b8c76a48e3868e0cf41a4897312ee25bc17183c911f5198e5fd85d5130e198c4cb810b11c6032406a896f1a8a16ac4be897312a20cdc19c89771e4e438c0ca497d8df243644be48e3821601ec03c807700b6015c02c838b05d20c3418888e312de1efc7e981df189225ca471c10b068a22a44b982df12ed198e2ea898707160ba478a896f0cc614dc2a58983061a3d94421c33d12ed198e421897305d20e2c2ea8f1512de3be438d87c5130e1eec47180cf061a0c4419e81d10cc625dc4c58f6507b6260c34185891ab1238e17487bb1df201e403b805711c6219c443813718523932471c2e90f7625cc49988f700b20e2c43b878517860cf44bb88e31062196c746888891c7195432c88899316396c4c747858cc61e12421c5d503023be43e2807900ee015c1c582e9068e01541868c6902da033c2a581370f7621a44448c288817102c6be480385b6209c0da84eb0802151c81542618ba2040c3de8843147907ae16f810a827b332457d400d820600344dc89e305ce07ac2e887c10f7e28f451d8c7f1e2a0e141c589f50fae2f5c401871b03a2333c1308012801b040c3e08a3d0ba231fc4718397027a00346678a539222004a06ec0dd00362afc19741eb801a040c3df8a3b069226e48448a5b07b631fc52981ea94b70a444e783471475294e20f85d102063d948508a1292f31b5c080492d952e42b40098803878233148234661868e35e436581df1d1e1f5c6a888030cc124863718100827b04f40d58147078233140d149058cae39aa0ebc87903c5052e0a581d690071ee41758eaf0aa509f60ef86d1068e3ce4401827d1d9a373247cd12922460cba0adc15b02be0462471cbfb13e90a5614a817300e910de744871d086d0ea63858a190752283246ec52d087212b2421c19317f605c2148c8dd146e210c3df86df05222fdc3cc484394620a444e787bf1452066442148dd9b82171438e88dd1df205c246ec71d03262372378c0fd170118ce0d788e685230a4437b87bd0de228f2148c5a717ee065414844a18dca169c29989090f7e1f1c028863308b612b45a990d2852326e44f189cf0f7e0714514417797ee0d7c0da840107fa417c148807502ee05cc3288f270942339a1e8c37b07a20f3c00944418b4e12b425584170f7e1102073c0e701c62932408ca1117de28223fec8110ffe3dfc3fe48b7a25628ba454c38b1309217e3b087148353197c68386b1035120161c88e531d2518561e48351036a23ec1fe82910c290a8e40b8bb084f71e1c3c8827b05462112401c72114b5200658f85a308c2383436d80fd0af2145481e47e38bb6211a31ac6110af218d47e847558eaa2d523e7c5d513ad1e7e16190b68a4341147128e7b002501ae29083cb1b6201aa3b3c42f137d1cb606a89ac8e3f03fc5ee8b1f19cd1c1e1b38170857f0afc40040b38baa02ca380c5d10c9118963098d8085571a5415586908c47188c31246a9904e0b8c352c5331f4d1a6e2ed8cb28d1714fc3dd46219b621ff230dc1af104e1e7c29888e689ff185c27f450b8a22142c2e3460b97220f5c08286a5043e20622e0c8150b81145e30e8619002513fe1e69016893315fc2bc80fd15b500fe2338469007d117e3b687ac88af16a46c744498c022fe2223c3c5078e004a213c2e100e910266d88802829b05340cb8018829b44540cb814c85f711a42bc4285835e385a132d05d193e36c20f2cb790112058e0f08670814b2c8c3ad8f28805737fc196401582e227c4485897b128e00544f2859302c602943e089eb0d9210bc02485531596155c067814903ca251c4bd890b002a27940b889f10b26058c05287c113d61b2421780490aa6) (ReplayFast.packedGroup 6 0x1ab4050809d068e08ec0fa8b771cfd0d3636d897f0db21ab422289970b260b3e04e80a309110a464a48a8684f31fbc3f6818d04ea09e4525898717d6260a13cc95317d6253a13ac5ff0bf6281a105ce5f059d06a60d486c3146d07663c48c4f22a106ee0d786411a3e41e20b6c07d13e904de13683bf06f504ce08a817d023104b616e8074817b02f42488290817b1efc14880bd0dce04b41488d930b3a2592096ca05025a26e42ca81991cd104b61488c49017b28a45028a310266284c2ce80bd025904ce0cc829102661be474d89b8826728c45028a29025b28dc54785c4817b003c148407f8b3616ea03ec26115b6010c51d807d07160ba452d830d04f2273c6aa90cd004e0a943318ef904161f6a03ecadb054a010c51b82e300fa098451d82790cc60ba441380bd066e0d2484489b90a16111c1d382d918d205b449081bb04ea287c099807e817b2b6c021838b05d20c3405e8adb054a010c51b812d14521bbc1c5827903a20ba41868137140a032441382e300fa08a40138663036a0d6c40782d9049a0e9c5808c69033a06ec13a812303c616142cf88791b262334425412d95b6010c1c5827903a209841528a3705d20c3409680b1104e0b8c03e866303c2076403f8ced13720d6c40782d9049a0e9c22381f50642278a09bc2e30df62e2405e412d87160ba41868adb054a010c51b836b074e203c05ec0d5137101fe114896b004e1ab449086ef0df61b8c50f8a29140a28c44148be31716297a03ecadb054a010c51b826114760e2c17487db02b2329c1b5834921120e9c28589b880870a94021801f04f2009c331838b1df21f6c14184d700fe02f463481bb1c623be41c587db09ae09e414180270cc6211c130896305d20d5c2d6807d0f7502f613c80271df20e2c3ed84d70506198c00f804300fe20dc44b8261021e0ba41d6805506ae0d343c9407f84c20a94519838b0fa60ba41b2815302b2329c1b58337104e06d41d38eb88087007c1c582e90fb604b40218159194e1c2c1b58069074e0b8c1ed857480fb09e477c828307161f6c26b8663004e212c445883710d20ba46ef80bd026e01fc0c28b06808709e40138ef907161f6c26b82830cc620dc4348b79025a007c1748827036a1c2c1ab87df0f7601a402183a718d205b40dd80bd0b6a04dc03e8d48825b3be41c587db09ae007c13c8027054a198c174895f00060f5450c898d0fbe0d5c18387bb21ce3d9483b401f854a09841c582e9003e28cc080cf151365007e130838b05d21f8c70082610fc626d409681010fa60d944e5801f13be0cec3f2401f904e0d3c00f47e58fc6098467689b48fc704b4080838b0fa60d943ed870b0fc6329c3ef47e3904e0cdc876801f00d11f7e174866304f2009c1c587db1df2135c1ab87939a4a1eea385c2791df20a0c1c587db09ae009c15286630f2504b613c8027054a198c1c5812d1df21f6c26b82830e161e4e8668347194e35ea385c261215624ec4d183d5124226b21eac2791df20a0c1c587db09ae009c33185ad0fc504b63568279004e0984331838b05d2258c4da83d51436390c4e586ef0df61b8c5128a01145a07840ec8be30ca61eec5c58545025a221a1eac97912421f7c5124101904e14ac1ea870b04c2025413c8027054a198c1c58ef90fb61c6c26b82830202286c2ed8d7b1a3e077c3d782e313951c2e1308ef902020e2c3e982e91e2a2d72080c71b199e04021eac52b104e3be438d87650f510ec608f81230b52339a16cc1b5075e13aa00fc2e3088e100455381af0d52007c02982d8875f14ac66987b119aa151c3c9427985d20e2c1888025054a198c77c87db09ae05841d7865f1af60ba41c583110fb6058477c8bc315b6098413c8df506de061405885d51fda04dc4338895076228ec1d683d487630ba41c58df51fda0e9c13983af07622f0c56d87d3068e01a437785750e1626e45ae8a97101a019400f470b874e142a2bac34700d2203c876450b85c60f6e41388fa87ab01541a643af85d20e2c18887db0a960ba43dd8ef907160c443ed816109ae0ec40128bc3054a2b6c130866307aa28944ab8a291af60d1c86282791bea01a4819836f144202c432d8659106620d4434888b1e8e0eba1eac38b0fb6058477c84d7004a198c1748e8f1d1a20dc42588691116377c2ea870a87630ba41c58311004a0a94331895f1df21f6c26b81610762288c2858b790a96033c2ba43b1854a0e2c5e1826114660d244d9833d13ba0ba41888adb0fb6257c1b29149146e032401283371eb206d453883db0a96033c50687bb1ada27fc1ea8a2b20e2196c32c8b4f017220b43008d20854b198c13083b1124e2b6c3c187e510ae218c4c68a3b1bd60e2c3ed8ef905d2000c15283110a96033c38587bb075e0daa1d8cdeb07610a960138ef90e3a0e2c3ed84d71cb2198c174883710960d5c434887911161eec0f182a5017a2bb21d8c3b1004e3be438e838b0fb6135c72c866305d226343f2884b10c6215c43c82a50e160c341a381e3000a2bb60dd91048e1726341c587db1df20ba42a580cf0f7604dc0c2870a87630e2c56d87db1df2135c72c866305d22f0c1888337068e00940b08069106e212c42388691116152c06787bb0e160e9c1d7896b2112317c5868a30875f0ebc1d88c2922011c2e634816d0e1630a22d6c38b0fb6176c77c84d70cc6))) (q (ReplayFast.packedGroup 6 0x8fc167850b06d6264a1e9c6bd089e0b3a07dc1b5069e16a437a88db009e332c66b80fb11ba01d40b981751b66004c2938d0d14ed0f260fc811780ee01e402c807b00ae016c054802d12e60d3c1318ccd022e0f24016897303de027404f832f1faa037c84243c980ee01e402c807b00ae016c054802d12e60d3c1318ccd07a6045e054802d12e60e9c1e48447133e2af44c986ef05c6209c4a840a98152045c0fc83d3805a25cc7ea83d4822f02a402c805b00ee01e403d80571fa60e9c1de83c9088e25ec4cf8117199a194c55e89930a5634541e9860f0c12260c29f898687a7161482e83d4822f111c01689730142028c10b903313260dac73f87910e9e1c6c46c40a980b2016c03b807900f6015c7e980a9133e07bc0168973013a027c1e983bd088e25ec03e899b103e1a3c4c78ad301be045c4b780ff036a260c6a389870bca1824247864d157e14242828b908d1f0ef44bd807d1336207c1d3802d12e60d3c55e899305c61a3c3a48af915863362347c02d12e61aa412143d383de1a3c1e989928d1f00b44b9809d013e142c2e2ce2b12dd16de1a780c507362cea054c02d12e6205c0548db12016302c4bd85b580fa266a2d6cfd3091b0274051842f0d92122a1eac59712dd0f4e1b583d31cfd07be42181ef069225ba184c6ef163907be0f7802d12e606d4184899306d639fc3a783d3133e205c1e48dd708110f4e3a7802d12e602740518751131e085c3558b0f088a1ba4244897e86d700b44b986c30d6e2222184c3370f8a00b44b9807b00f201dc02d805700b20b8c413880f09d6238c1d383bd088e0e144cf897b05b20ba437786e312423f4c66689870ca634541b585b70fe10a5e01689730d5a1b74259424392fe1b242da41f98b12260a0f7c1ef0b2625fa0f7c8430b12260c01689730b2e25bc0278bdc83931d443c7402d891a265c1a381c9091a265c4c1802d12de164406a8296839301dc03c805900f6015c02d81c9199a07e43a780a1013a12344cb86bf07a607bc4cd823b03fe25dc0fa8229210601f4398897b077a33043a3871320720cd4082826d097e004a016c07700f2016403d805700b6072466680a1013a12344cb86bf03de266c11d81ff12ee0d4401689831ed201f44bd402d805a12344cb83d300ee01e402c807b00ae016c0e48ccd0d7e090c3f885f30aba0c22121c07700f2016403d805700b6072466680a1013a12344cb86bf005a08ec0fc868f03fe25dc0fa83a70fd6413469f898283f301dc03c805900f6015c02d81c9199a12344cb86bf005a0f4c3f685f3048615740fc896f0613209c5828589096507e603b807900b201ec02b805b0392333424689970d7e00b41e981ef1336090c42887ed0142027411d81f91b0e1e0c499809f11ee164414b8117015e15a4415869111c2194c39583090fb1090e016807700f2016403d805700b60724666848d132e1afc3f783a70142027411d81ff12ee07d44c1904d12de165c03b807900b201ec02b805b03923334050809d091a265c35f823b03fe25dc0fa809f0486045a1e9c02d00ee01e402c807b00ae016c0e48ccd091a265c35f8e3d132507be24685c5132d00b61e9899b03de264c4cf880700ee01e402c807b00ae016c0e48ccd091a265c35f8229005a1f04688908287a707bc4c9899f00ee01e402c807b00ae016c0e48ccd091a265c35f80a1013a0d1c03e83d5047625ec4bb81f507a60cd440a8eb3201507be4cf807700f2016403d805700b60724666848d132e1afc05080a30b5a266c0f7807d03ea07fc4bd897707a61e3c3c883350e9e1c6c38a87131ec609b42868d308b8b01dc03c805900f6015c02d81c9199a1afc6c381df1afd16b64cf807700f2016403d805700b60724666848d132e1afc05080a310161e3c1ea874f1e9e25da246c48d0f7a266a265c0d5105d12362468bed1325123603b807900b201ec02b805b0392333411487bf1fa61ad4246897f121225bc1a29082891b01dc03c805900f6015c02d81c91b7e33321eac07700f2016403d805700b6072466680a1013a0ce48a6434d923207b214bc09d013e0d2c08c423381d2045a0f9c37b04da31c47ee80db028e294400984e9199d07262d6899b014201ec03c807700b6015c05180590392264c0f98aa91fa507ce0e48993069a1efc4cb86d103de07d41ea86a283df028404e834717a107260e4834d0ec208cc0f981ef13161cc43418fb7167a0af43898a49039a136c2468fc50f5a24b41708270846f331c0a641f383920d3403d807900ee016c02b805903e61d843988683167a292424684ca8467016402d807700f201ec02b866303e73f4c0f7c1ef03ea077c050809d046608dc1a383450d9a265c4b7890912fd07be1a68ab0839308a403d807900ee016c02b8059128a17147e981ef03e6072414b86c710be264a363c5ad13360d3405080a30e3a1b1c351874f0f15171611489450b8a264c331c73110bd17160e885c50f7e265a2e2c3470da2361a2d6cd7f0b5a16ee3de89968b5b0d1c2d689930d8e197c6d645ad869a2074097c7610e661c5438987ab0f5204bc158850309b2004c56180750fce05ac5408218869b01ec03c807700b6015c02c86ad069a3f4c2d68c39132d16d62178e1e8b5b1ab436f86e50f7a264c4bf899b0e3a0f6e2178d6087ab1d3c73f434d869a1b5c4c986d9132e) (q (ReplayFast.packedGroup 6 0xb7c3de80bd00ca064c708807b07521c743bc85f71c4e275c64189ac80f719fc50840658be60d7402d86e70f7e2fdc0298f3f0422209402c87bd017a426c032807b0eea0f7c148407b80a63cfc1088013035e02743a786a100f611ac20d8948813b02a482f809c815314d432680f9013b30f41fe40659e7e08447e6809d0eea004c0d7806505ba100c7eb8254813b1a848a58fdf12a9016e3738c6f0f7e426c02d84690026191404e40a184c205c204ec1af0c2616744128fd080f707c4138869f0e3223bc38a407987ee01de129825504223f5a02dc6e70d421dd42ce8ba080b31b9c3b987fc80af188c3fd40238042008c725804c805b0084011803514d100860108997014200b40858986805b02744cd85d5005a06045db8982805b02744cd807700f2016403d805700b602846668021132e00b44b9896f0392267c37c80a913250726010806b132d06060108997030201ac4cf41818042265c03b807900b201ec02b805b014233340168973013a266c2ce87bf001e3f4c744899281533a246a240a1813a266c01089970142261c0c9826112f502860508983013a266c01689730042265c37385d5176e2fdc4b740a18042265c2ce809d133602842e885d5130e2bec0c987cc814300844cb802d12e61b9c054866f12de02844bf40a980422fdc4cb40a18042265c03d807900ee016c02b80590f7e3b3c7e9409d8b76008602c805b00ee01e403d8057013a3f4c05086c313261ac44c786c912fe00b44b9802113360b8c413828518a61aa44cf874f0eda1c6c0d782968043016402d807700f201ec02b809d1fa60284364897f0d86264c29986ad1036008402c805b00ee01e403d8057013a3f4c05086c313261ac43b0898e814701c42f68a590fcd0286050899303de016402d807700f201ec02b809d1fa607240fa80a912ee028c666905b0e9e06044bd899d15e6267c1d3877c830307bc0e481f5015225dc1e4805900b601dc03c807b00ae02747e981c903ea028c666905b0e9e02a46608ef7044d028e0508993039207d4054897703de028c4bd899d15e6267c1d3881515a9028e01689730dc60b8c47687610392085420c8075104e06cc3d888e70485028602c805b00ee01e403d8057013a3f4c05080a30d8e1e443a7871b0e3a266c0c0898f03f207bc0548977039207d44cf899d12f60e6c3a78713095e08cc16787eb06fa04ac0f989870a7216fa167c1ef015225dc0e481f520dd08ce0e481f5015225dc0f783c883f307240fa80a912ee07bc0fc83a715e60f0c4bd41f990121ffa0c0c05900b601dc03c807b00ae02747e986c70e9e07240548685013d02760e480a900f601e403b805b00ae01640c0899303f2027466686b71cfe1d3c04fd1310e2902760e481f5015225dc0f7802d12e6085410882e7013a25fc19280df013e16142c689830cba15f204fc181132602744bf86cf005a25cc73f874f0dba3214167409d83de027404f85b5015225dc016897305ce07240fa81ef064a037c46d41f98302264c0e481f5015225dc0f7802d12e60284051871b05ce0fa44c7848d0d9e25fc0fc878d064a1d3c06f8e0d130608cc46d896e83f306044c9848d0d9e25fc1f4898f0b2e25bc40081f8891b1c6c0c089930142028c3c843e98e3606044c980a101461adc3c843c9874e41ba14bc7d916e21fba0c0c02d12e61bbc0e481f5015225dc0f7809d013e0b8c4138b1d030226744bd8feb1db216d20c0c02d12e6209c171899f03020a143e0897f1336164c7a18f47070a3b6406a896e839307241e4897f005a25cc04e80a30b2612344c586dd2076111424486cf07d1090e295801283930f244bf859300ee01e402c807b00ae016c66681c91326123c12183a70965090e05489770392264c121899f0c5a25ec1778297130618441e4897f0d7a028c04e81ef0912111461d8322848707244c9802d12e601ec03c807700b6015c02c882709660e9c3f7874f1daa1cc41218fd2896707bc04e802d12e6027c40785c4891f01dc03c805900f6015c02d8ccd0392264c1e4897f005a25cc37785ac83930f244bf82971306072456e899e852f0f244bf858d0aba00b44b9809d00f601e403b805b00ae028c02c82971fa61b242598489088a1a9c371899316ee1b1a14bc3c912fe16342ae809d01460a5c314848f091118a60168973088a113c81d898e891f1af4367898f07d32ac44c9424384860f2624789930c521d3c363898b07d200b44b983c9131e1ba43b9899f154a1a9c4c184450d1d1b1e3618e7e8d1f1f044cd8d3f0bee010c4c38e7312f50fa6314802d12e60f244c786e90eee0fa2314c02d12e60f244c786e90d450a1637d8533188a36c462986a905c61dbc00981af050a151c32642c98e9e0b221e4c0a101460f244bd848f13261adc3c7874f0ea2267c1e18f2a8b6b25bc2cb8e2a891f00b44b983d312de165c4b781ef013a027c71543d385c60f4a1e4c5b5014201ec03c807700b6015c051805907921f047e986b1091e264c3c7874f0ea218844cf448f879200b439489728793207440589930792267a1eac74915850f4e1ad8d988793028405183c88393028405186bd03910f263a886b70f1d0dae0468074846702a44bb81ef013a027c119411786b636ba054c3c903de027404f85c50792045c4c180a9005a25cc07d897f07a6263c31486dd088a) (ReplayFast.packedGroup 6 0xcc23b9d0ed06151dbe68889cb0672277a1a0c7b70682096427b8cb106391d5650b8b6f13f11cbe1e488688e5729345054719880207c41c144c989922882385c33f04c50766167826280633fac1fd4021806200840ec45238042148a1abc02106ad1bce0108d7a8cc300c4010866082970084018814a84fb0084018827c809300c40108048829300c40108148816700c401080b281cf00c401080e684f7008413d41e580420792373c03100423aea36cc02100622aca363c03100421d52360c03100422c9a044c02101111ace01080311b950966018802104b1126e010803109350496010803102490a26018802105111a7e01880211d5d0fae010803107d500be010802e864f008419342778062008413b468f80421f7233fc0310042442233ac03100422e9232ec021108918b6010872e8c5300846e64611804242f22f4c02100622912168c03105a11716010803110b116ee0188ecc8b6f00c40108d5c8a8b00c42a245b5804235022d6c031004224a22cec021006230ca280c03114b913de0188674896b008461f44b3804234da247c0211d1512360188d9c891300c46a4446b8042370a22bc0311b49109601880211be5106e018802119f5105601080311a4d103e018802108490fa60188834879300c44194377806220b21aec03110610cfe018882a865300c40108a4a863b00c40108852859f0084018884e857300c40108838856300c40108848810b00c40108084852f008441b42938042212a030c02100c10a460108846850b0084533426380422de2130c03109ed095601084b4848700c441442398062008457841ad835a20842d581270fa21e6c0cf864e844316a47c741f9804200c42c6844f0d8102b637480ac835717cc309860f0fe2004c1368a62807706d42d1803b1b1d02de0d580fd024500f6010803105de295467883ad1a5a3bcc63a85011a36021405b888b007907ce0fd8205138d07c6158840e83df162450641cd8baa286207cc9c10da2283205ac01d1f95015e20182931b79010e40b86110c9500ee299905d100600e63078613002500de0da8456806300e44b1803103f100d61a78262806302d44ad8031127e07340e4894b006a255c1ad8263006d00d601c89630b2600d401d80f8806f250c18e8039067a258a018c0311276010c02b4031806200e44b186d512961b444af80b512b600dc01d8da92161073601c90b512c50606625876d200d010e01c834712c500c601c8963216a00e44b1834703e2250c11c805712763dac4a3803112d6010c0e640578072258c01a80370b2e399a018c057127e06044a7803912c602d44ad834700620c7202bc181129e00e44b180b512b600d401d86111cca252c2c980570d5a1b746d5895680af06044a780b512b61844732894b0072258c02b893b069207ba02bc59f00ae1dfc71a41ef8072258c2c981f283931ba423085a30931060601c81ee81f31b246d540398072253c05a895b01f2252c37288fd0b162fdc49d40f9807203e44a74039816a256c00f893f016a256c80d894b0f7e255c366803912760d1411c4039816a256c4128039006e25b42d2894305ce060449f833906490606373833e816b072405a8181129e090c11089570d661ad44a5893f0b422aaa121c1c9196e194c6f342218f7e07264b180b50302253c0e4896b0442090a0f8c03903e108863b18220848707244b5895f0d6e06044a780b5007200dc01d86950d2e1edc3a78c090ffe250c119c3a70651088676e81d30ffd07260e48943067a00e40e4894303e300dc53c41c9839206044a781f90c1e38220e4c1f1039224fa0f8c181129e07e407f859f1c1218942f9801315d61bca0e4c1c903f206044a781f1066e111c69941c983f206044a78585039208847c680b50fda1d3c3a8895f0a661bb474e42218b26252a0e4c039007607220f8c6bf016a00e401a803b047607c458a8697058e257c4ab874f0e621eac3d786ed1296146424441f99276165c1a481f3806a00dc73340b5816a205c4b540b5816a258c0f8882712bd07c601c803b0d6e3d0205ac7bf12ae01ac4b58823016a257a0e6c7c112cd06060c089530a7e00dc01d81cd12c615cc2fb806b017906060c081ef92c6073601b803b01710726626895683031a1408540b59d1202d207cc55d0b0e23f205ac7bd12cd02a62c489d4813b16242c989f680cb09bc1338143027212e403a405b9532019440e8733013a1f9c2f287330ec21c4c40e809d0fce13743de805b016a272c38a8a0115323f143558011039a0ae44da8221189635cc25f8503157e37dc7fd8b12813b016c3b087330e2602d467387bd13961c545008a99103a0e6c56183a107462c4c25c84b709b21ebc35582db07e20fd4008846b04e2004c4da893501fa047a032c81d0e6601943f385e50f7a1ccc40e80650fce352c29c809d05ce0ba44ef89f1206a30b41de816b18e216dc0a68f52813b2c6c51640658f7a0e6c4f88ac300ca352c29c8415145901962f4837680b72074370812e803f124400f405983563e4466f401f8f7e19143738bf700b20b7c02d87bd017a01940b8801f20f64302032c06506ba016c37387bf17ee20943e8858505be1ef40c9809d142233fc74d89b6813b0ea404e8a070baa204204ec09d0baa2edc5f789ae813b389c5d5406586ba016c37387bf17ee014c79f81f500b2)))) (q (q (ReplayFast.packedGroup 6 0x7c0ee80990baa005c1b085ab00222fec3ed8171070a20945fb81b51d6a1ffc76c82370782092427880130c1e2b7c2bc808709f5005e3df801100da077404c85390baa005c4d787f716d9005e03681dd0132005c57387bf0e3a077404c85d50a720044050842f0c8a27fa050c645021627fa00bc0a100da077404c85d50a72004400b8558814301b40ee809915ce004406a87bf00da1c7432289b280db1efc008806d019a026429c85d5131a3a3c573871d0e4e29d441081eb115239d4173819311fe268c13181df061e033c2dd80a083272f5c0ef8667137e042e2ca8552819b01b40c98171021601ac05e90d91df2445c38d88210dbe0332036c7bf135e035400887f70fa6209403680991d0a3772036c06b017a042c0c9817100da3be42a68366846f2fec3ed8171070a064c11b41eb813217545fd8f4703d605c2050c98d0142262473a40a192361fdc37984d50aa500463df8011014106ae0b88367017900460c981ab00220b7c04c85d507521f5c38e8a09176e26ba16fc7d300d606ac0088193013202f45fb8b9f0dca2ebc83984c880231bdc29980111d3e1f1c2888e968357169c0d589090a66208437b8fb315563a7c02886131d42110400984e9167106ae24885a7201e169c7d981930132175441282df177a0ce41af81ab183630341be838104ce24f20d5c06b017a06ac2be4339904a169c03587d11d6a0ce45c0801286733ad484c801312d22d2216fc353077a08dc197832d073205346028c7304450afe2588cea832b311c7788623057d030e3e68432816303544d4407f8162055409a407b90ca0ca2008c4910941003e06180110dee1efc51389090b4e26dc06a800f032a19e2008c0c3092201ac03d80c300fe004429c87bf144e0b7c4f082e706722c6c5174339a036030a16fc07b0186406c061806b0f7e289c89c8a35139a01ec03f80110a7216844958a2f0ca63a346f08a93197a10a40d688251ef20b7c1a289b685bf01ac00885391a2a0c4c4f981eb870a08da03dc07b032601ac84781dd803e042a03dc0c3092201ac51e8011142228d43df8a27139a121c0ee89b70b1601ec51788b7087a27841a98e7d0ef101ee061806b03ba26dc50890a90b1628f403d856b088a1b9463e806b147a01ec3f641dd80d628d451e8011142207748398a2e83bb030c3728bf6838b050c1be40c3838a07ac1ac87bf144e0b7c673913903ba030c2d280ff1a66291c69d833122823df2061c0c3140601ac51e8a1100f6161c4a08e2d145e11145e041dd8f7e289c50189cd0d9a07140f5806b0186004429c8cff125628d419c896d1422161c65e866d0846077432b81ad0aad0ce60f5806b1406030c00885ab038a0d6451e8a2f00820ce216fc1c503d60d6403580c30022280c51e82df145e01042d583398f3a28420f5c06b0186004429c87bf19fe280c4db85951cd1030e19c81c506a6042c3df87c90186181c31285710af2111c67b832c8187042c19c86df104a07141a987bf03d6339c0c990d5036a030c6258177024e178c80e914b088d0ce63df81c503d62fdc86a41c5892e071400f89cc838b27840e2833906be1efc513822919ce1214501449793c201ac08580110a721efc5138d0b145d07164f089b7140616543df8cff038a035400f806b02162a7400841c58f7e289c0e289cc887b28bc45b8bce87d3147c03088ca80ff01fc085428f867e21d20d6c0cf01ae1c2a0cbc3e918a9059609081651c71063e03e8014826f063c0cb8126815709441478252813301ac008c6f90f7e004424b86b5143100460558a1900221fec50b4011802205c43e280ab1a9628741c586f913861efc50a81df1432194c0d689d706a6026454a89f881571e0c00880bd0df21c3a008c0ab070a1efc50a87bd143a00446358a18802302ac1cc8feb104a0e1437c89c30f7e285409b843d07e2004439b8ce50dbe06b416d82231fc6275a0d6c1df05ce0ce418540118df2026467389f913861efc50a8d1f035a004221ec7350a62209437c89c30f7e28540ef90791a3e06bc5fe840106be10f209bcfeb0e6a0f041df83e11a3e18ca055c6f913861efc50a87fd1006275c055871b17d2285c36f8bf7121902ae3f1813701551f8e3fe88211a3e1d841e081af142e0ffc163880681571be43fe8803104218cc1638807142e1b7c3f180aa900f1be44e1880313ae0ce43fe86b50f7e429450a4633a0f214ac29886330025200e3fe8821046d1ff641287fd046f0d4c58883bd046e40d23fec7fd074e1ffc37c87bf15111ffe41281b51d4d1ff63de8a1d0df2270c3df8a1503be02f450c871d092e3a2450b87fd1c8a35dc4fc47fd8f7a287437c87bf142a02f450c89d7104a3a2450b8a07013626b45fb81b506be1b941fe8ce7078213c23fdc6f913861efc50a84a10dbe27e45fb8011802226b235ac6f913861efc50a86cd0d6a27e42508a168fcb1d5c19447e390461be43df86df119e2a2237cc7bd0fc601ac05e8a1d0f7e28547448a190df229f450346f98df212444fc46f980d602f450e87bf142a3a2450c86f91e6626b23f1c01f142d081e18e887d040d1f7e6e480128fbb22ec18e401d812a024c236801d044d1f3603088b48f6306847be47ad842234aa3c9cb370eda3e04009478d8ea2397c3c4478b8af211a47e8477f83b60e44532477d9362164450547799dd6) (q (ReplayFast.packedGroup 6 0x13aa17ec7db060a3c320caca1f1026065216fc7c1126108b61e4887080a7177c0e8822d0e5a26b4004855710f6286420f83eb00a628543ec89f90e361bb4341422d821e177c2ee89170fb20b7c141855703ba0c04067885d039a28fc3598411045a38b216fc5df0bba154418682eb05da1f6414181dd04c6217419f84071a1208b62b7818b01dd071e04c8a1b131a245c5038eb720061bac5c9829105fe1eec20581bd8cb60d72048ca1705ce0b7c65a80991436287c1738ef3054e263448b82fd0406024419481dd1af2103a048c2fd0122245c04c8a1b143e071c4e182e71de60a9c4c6875b014a2bfc57787b5045a0e9c0de89ad101e2864798831f8cba1e3a048c20303ea245c04c8a1b143e071c4e182a705ce263435b86bd0d121a1c50c89f90fde1eec1e9831f09121cb44d6809102250bf648b80991436287c0e389c305ce3bcc153898d14f2096c3ad844d20b61adc35e8a15143227e441382e30e621a9212dc2cf06520ac413181dd10c21bac3eb8d7909aa309c07841c785ce3bcc153898d00fa1afc3bf81ff089a0ca444181dd04b635e40e3840e85bf026450d8a1f05ce3bcc1538a17131a245c2c9859705be270c35f877f03fe1134167883b111a098c0258f3111d10b7e04c8a1b143e1f4c15382e71de6162437383a70b2e26b40da859313f2161450b898d122e08a41ad88db101e332c06f8a19019229e479884371cb20c3c10181aa857b39944fc42bb84b21d4c1a042a39462040c50b427b852e1bcc44e87d70729093e0768323031a2eb2124cae9046f1bac0ec422d863e1fc457782cf04c61bac2e241bd85ce035460b8555022a08b40de400d846e00346c98248801b003436d8e0d08c21a9c1608517162e160a124c5b113c626e450980e9017a28ec87690ff0142278c4dc80bd147603a42cb8ba9124a063433a42378f822b2405e8a3b1372165c06a8a3d11821552112c6db08c2041c082843519c610720f5c1e70dba3e120c8c19f0321030e1368012800f270c08189ce8003001c00080c283bb175448b85dd050907362ef85dd122e1eec1ab87d8837b177c2ee8557061e0c3433281bf072206ae79a82908013026450d859701aa155c1a485550bbe177403e89e9122e3964142886d00122f5c60b81b10f6e1f3c2108429080e27e450a81ab00463c020d5c3bd0132286c3e986d10356418436d80991436165c33782a3140e287c48e8cbb1a7a0ca20d5c6910ea22a0c46040098132286c2cb80d50aaa177c48b85dd1cb20a4443b8557083e1f4c0e881ab001210842148407081610340f189f9142a0bf417386d10fb21f3c38d8a830d06287c36d8c1520c106ae06a85970aaa177c2ee83491cb20a444588877050a21b413181ab061a21ec0de833e8357165c06a83490aaa177c2ee855705fa1eec33281bf035610ca0d8c34901aa2f5c4ca831305d60cfc1c8826280a7035404c8a1b0692164c00f85550aae10842ef88cd122e06c402987b7037e0c341c88285052221b443b81ab83c62d34099ce051e15014e2ef809914360d2448b87bb037a0bf4176833f005e1f6200fc9170132286c06a81b1142a0d243dc853b0a7a32bc18780531432007c21581330d661bbc4e1413383a2107c7af405381aa026450d83490f720c3c0e88fbd072232bc29e853b0f6a245c0d88a150b261b3c798801f0d660a14148841f0a92270c1ae87d703721c6c34186dd142e1a54349847902661b1a00fc09914360d2406a8593122e155c2ad87b91d6e14ec29e8fbd0ba217742ef830f070a1f541c886b30522270c1ae81b9003e073436785dd0bbe245c142888f1386098c3e9807d13d2026450d827b0a362b7450f820b0f121d443ac9061059e226415389d6803f035404c8a1b06920c3c0e8891703622854239810f00a6209c3c282e30dde275c58e824f064206ac1d3852b07fe007c0d78d8c8363164c2178557113e177c02441ab85c6035403e89e90132286c2c98827035606c450a842f1576155c3ea8fbc83630b8c41386ef0f661d140d98bff11ce416466a80128357035444f8a150dde2c620c9c9ad0e5a14cc298873317e617444fc889f1aad010e2cf81b5008505de1a58d6a827b26b44f4834308de0eb41778ec10dcd04de1e583cd00260f842a385c081bb1aa440785ae81430b9c711406d86b606c2035c2e31db1007e41386ef05c6435c76a401787be3f7a008c0110f7e005c00f8ce700d601b441085ab17ee06d41af8127014203748a0819f08021e9c82e40dd86be06d441087df09e102862d581b506be049c7938821012a14ac278905d0ca21434288844302ea107449a8abe80db01ac4108011003e339c00b87bf0de201b4050835f1e4e0374085c0130a56183c61840dd836a03fc16d84eb08023a540b982250576073c066c01b1991028600b8011003e339c2d58b4280db005c03586df17ed01ae00b85ab00da01ac37880cd002602843e58bbb057a1ddc5ad813d09bd0336307895c81431f4c0088017003e01b40358ce70b5620940da8f371e4e1e2c0938c8b0c1e15dc00990ef01421e7c58086aa814320942d5838302ed01ae05080170022007c67385ab00d606ac2788825036a0d7c8a081370e31028603680170022007c673806b017a0d643838fe3077a1ffc793821d07320372036c017003e1efc008870317ed007e0ee809915ce) (ReplayFast.packedGroup 6 0x287c09689e90e1e0ba409e80a300e201cc2f6873f117e1f9c12b8b13070a2d643d089d6827b0cdc1a7835b027a275a096c0991436077450e881f025a1e0c03d839b1dee413c1be8c510fce064c52c85f3007206cc6638a0707fe2eb44b4834f06b6389a0eecadb143e263472c812d00f60a944f48cc103ba1c6c389871504da096c02987db070a03be1be806584da099c0328013096e12fc1b54053922e1c8c13188d310b62154142809914360bf42e887d5050e020c60382f30be6180c29b85890012014c4d6830b1b7629dc175833f01de37ec4fc4287865213bc3ab8aef002609e41db8bcb130a167c4d6425b84da099c04c8a1b02f60a9c00989d7096e12fc1b588f083bb1f643eb81550ea21d5c3ac8a170bba0e1404c8a1b0f06245c13182cf054e275c44c837b138607c47ab89ad0e5a00245ed848882ab026450d89170fda1fbc2ee828502aa23240418e5f115505560c68263050a0b3c44785011ee60bdc105412d825a287456d8a1f0132286c15289e904b639643c1807b02aa1f643eb838507260ad414386d10d9e24c44e189f91c1a226450381dd1d6e275c78185890892301c19442b59f6244d2143c519025a287456d807b054a27a412d81550f220b1c3ec838519821e0c0388287012e149c281850513f225546878f57135a007e00f8008850f2a14647801284b7026450d8a1f05fa146450b87510d6e1e1c38d87130e2a140c26c826704da3fac03a80130272024481a89d682ab1c6c48887130e2a140c26c826700263fac5428074825b207c310815513ae0b9c04c8a1b00f6287c09689ad04b60a1c1c28f14850f207c1f383ff0366190403a87410fcd096e3c18519103e096c3e0828684b73ec4561412d8f0614640aa825b00f60d6c096425b8132207c03d870f07361f04143914482ab207c28c878300f605542908a1f0e1e0e6c3e083e7050e0ffc0d9836d00e9055603d834f025b3ec4051c81f158615ec1fd81b3025901ee04c8a1b00f60cdc17e833d068e0d2450e89d7138626b440f83c5088e06d40518a1904b6055428c85270a4a27e45618bf30d9e100c38d8c9884b7207c2f78c510bda0e8449b4155836a0d0432640a3903e0b8c295907907aa01aa03dc07b143a028c0aa8a190a560f8419141558146146404c8a1b0702287c03d8a1d074e1e0c55e82a513d21fbc3f88aef077a0f843ac89d70a4e140c29282e718ea2e8c4fc895506420c7437385690d9e163432f85650f76120c0e1840b1099028e12d838100f6287c05181551431096e04c8a1b0702287c03d8a1d074e245c4138a19054a27a472c87ef0fe20ef43ac89d705ce31d45d186e70aca1584655824882ab026450d8a1d074e0a944f487ef15de0ef43ac89d705ce31d45d186e715b206d412d40a38132286c1c08a1f00f6287415a83a720f21c6c3eb85d106ea1fbc3f883bd0be6275c32682e718ea2e8c65881b515b21b9a03dc2b500f6028c50c873320f1028e03d8381143e0e9c0aa8abd142e207c05187830fe217cc0c98c51209e25244f4870f1f8a1aac599821713ad064e40f87e70c9a060e0d98a5882ab207c1d38ac307c617b41e4407b8702287c15a83a70132286c1d4844713ae0b9c1f089e903260e14561853114320c3462e8c751b422bbc5d1815500f6060a0c9c81f07ce0f340c98a1887cf17b427287e683270b9c40f853313f21ccc72787e70ba20f9c50b8a7b138601ac0c943e78132286c2c986d70dc628544e181df1b090f363c18abd0a6a0f3450b43e1877e24e21e6c2e7064207d435184930d550ea640f8099143614ac29385030a0a14944fc8ac30f8228544a48713085e01d438d8fd90366285c12284028703205c31042b587de18841e687c1143e026450d8381075228641e68519056a0b1c1d38917143a2af450b896921e6275c1f086cf13f2149c00983c106450f861738e5919561e446038aef18ea1c8c0ec43a9856a0ea21e6c3810a320f8415a83ef050e0ea629587a70f46004c72783c106462872143ca15058e026450d8a1912621e4438d871d143a1f9c38a828718a10e061f682b507de0b1c1d380991436245c1c08a190752285449883cd143a1c741ba87890f220ef41e184f513ae287c5f78e59054e0b9c6558ef3099e07621e6c3cd0c42287a1e6c96905ba31441e4cad10c990ea66a9838114320ea41e183c887530e0450c83ed056a0fbc1d38a1f12d20ea41e083c9854a27a21d4cabd142e43cc4eb801309de096e17380991436245c60387f10be6193c2c28e59131a2e8c63a825a87030e0415a8db1143e17cc57543839d4634621c0c2e313860fb41f383ef0132286c48b864f0c9a161476885d1143a0e0403e87d7131a27a438d8661077a1ea450a89d70dae02421c0c3c306450d863b08a1685df06cc5ca417f82fe069a09ec9e90132286c09e82ef1de50d7e2968dc486b319ac1a9c3030fb10d062f98db1143e1fb43f883a7101e28643a88b7d142d0bf604c8a1b069226b419e89d7066e0bf47b48322867300e470442fd866e026450d834713860cf44eb8349135a281c19c8a190b12245c03e8be11cb23cc417e89e9050a0ef462f8a170d6e0d043ec8aaf0e3a287c50a8b2b0ea209e407d8fe11dd10d0e15486968683026450d86b7036a0e143ea83fd1eae205c1638ec9143d0ce628583bd064701f44f4430185c6))) (q (ReplayFast.packedGroup 6 0x413c62840918ea23c0c2278ac50d2e196c103407b8b322d2a029c2b90ebd00260298a1f00f6357c00440538012125403d401f8a861eea004c00915b6287a004c0a7143201ec3a78917027a287409687250e46007c65982850fde01ec3a780a7027a287450c812d0e3a2854191818300121c94391801f01223fac04c8a170eea06c44eb83b30eee004c0bd83290fda09d42cf80528133029c50c8099143601ec3a789170d6e2af43f687db031a0e4c1428263111e05344eb83b30a020b3c3c7844d03fe082a0a6c0a71432026450d818d0d6e06d403d874f122e0c541a88f691bda16d450380fb05523f8434b4091803e055409e8a1d025a00240da807b014e286417e874f0646060c39187250fd2245c038898d0fb61fbc1428385038e065426e90f100a602444eb8351206a37b4645814d1ffd014e3a78775002606c44eb83b300a5071e0538a190fb601ec0c1874f0b0a167c6bc81c704f2285c603877513ae06c61a888f8832b026450d807b014e286409e8a1d025a1d3c0aa8009036a245c3928723131a0a1432485190a1214b426c89f921e21b3c009878f1cbe014e7968278803f055409e8a1d025a00240da8099143601ec0538a190e9e1c7450a832303060d9439187250fd2245c2ef82850fde1fb40c68195003e3fac1fc82c7056e014c28c85090a6a1e3c3c088010da209e44e18c0718be275a00fc071003d065604c8a1b014e286403d874f027a1fb450e87ef122e04b439287230bbe0a143ea800905fa1fa41ad83511386275c36882e707660244186850104f2123c2a7855109060af200fc0a714321c8c39289170bbe098c3ea807b05fa1d3c19181830fde1fb40c6801f061a152c17e830d019e032418581b500f6245c3dd81cd03aa0cfc11484050cb20ec450b814d203a30147c8401f80f61d3c3f78917014e28643928723050a228c19183650fd20b9c4eb83b7053a014c28484d911f244ba004c0991436029c50c871d0e461c9448b89ad0e5a165c004801f131a14ec7de80610faa22d4219855a83070e9c1f08abd0eea285a09ec1550132286c40f813d036a26b40c187e7070a0e6c84b89e88307026450d813d036a26b41a481a50ba218fc39685970aaa3adc6f78112827b207c0aa80a700f604f4387839b0fce31441b690c30a1e0f8209ec81f00f61d3c09e8c5107420b7461a413d903e05540538a190132286c03d874f0fce2fcc326839b0a3214b44fc86cf027a1e3c3f782c71f05055638d812d143a060c38d812d143a207c0538a190132286c03d874f17ce193428c82df0f0d04b60538a1900f61d3c3eb8e590fb20e4c0aa40a780f6029c3ca8195143a04b42e881b117fe2e520d8c07b0be606c450f87711b6106c659a807a832b1e543cb88270e922be456185ef03660ffc32682c303421454009412d97e2029e09685d1014e27e43548195014e27e4299807b0e9e2cb42d482650be61fb450f41958132286c4e183470a6626b4028872d17b2165c2ad87b91d6e107c5eb859b095a077c3768a14825b09fc50b8287014e27e429988271b8a04b450e86a9138601f44f48195135a1cb40d84195814e27e4299882700f61d3c2cd819515ae191a0d8c0991436165c1a3807b0e9e245c5038eb710a23c3448a85dd0bbe038c35981b084ff029c4fc8533104e01ec3a7827e850f029c4fc8533104e1aa44e1807b0e9e026450d86bf142e09fe3b4876d143e06bc56b864c825b029c4fc86a9138614cc413812d0fce37141c2839b135a39044f4412d814e27e435489c30a66209c2e88c5107420b843d986ad0dda1b8450a8a170ca6077c04c8a1b068e01ec3a78d5117b22a2c4d6827f13ad029e09680a684f7209c6618bf2814f026450d8a1500f61d3c13d8a1f0fda0d843f7818d0d92194c7ba80a7014a171213dc76300f5096e171830884ab0b9c779412d8cbe209c3c1807b0e9e245c3e087631a3e287450f81af0fda17cc03e89e90782186c32685d10fb60e141c9839104f60ff41ff84c705c23e5c03a407b80f604b450c825b143a0954143873100fa03bc4f442a58a661bb43d4428784b6287403d8a1500fa27a412a828701df0dec63880ef0e250a1e03d812d14320a1c15289f904aa209c38d8b9503660ffc17183db13850a961438255025a286412d8a1d05fa209c03d853318a6270c0ef807d13d20a9415a83ff058e08d41a0871b0cd635843eb83698f6e19921a0cc710f520dec3708a1703fe275c81a82ef80ca1c4a15ac12d143214cc41381b3035e2e540098df700ea12dc63b42a5904e0b6c33b82ef20f10a1e0968a190132286c36486cb13f2314c4e1425584b628740968a1904aa14c47f5832284ab0e1412a871b04b61f6450e4255870a04b450c825b143a0bf4413807b0f521ebc35682e307ea0b6c4e18409143e1f6c2e8864d0ca21f642f980390b0a281c12a83691429095604c8a1b0fe21ab448b86ed0dae27e450b875518b23924591844f0f6a150c0c482550d29096e6ab807b025a28641438827054a0ad412d86370f460ffa15ac2a5025a28644138382854b04b450c88270132286c1c2839b158627a429887490f5e0b8c71789c2850f209c1438ac30bda14c43a4864d07ea1eba143c82703ba096c57c87a3192d096e29888271c9e2fcc3d3914683bb209c75187e717fe2be2096c1dd143a207c3c1807b0c42) (q (ReplayFast.packedGroup 6 0x3c0c06784570849049e0938a6d0c950b0601c859f0f1509462c283fb0072192a125cc6b13c1089e79d8cde819b24d4066421b89761c4a106c6b71d91006e184801b21d906461e986fb05c60b04783876b01e9055e03e89d081571bec17180970a52117c783405997de104a00dc3e7009e0c2419b81b50b520dc400d8129043614b4051805913c6205c27983fd05ba05cc7f583a480b30c2400d852706e2086c1f3804f0b522d140da83370fd2016405581c901fa276c00982d7049502ae3f4805906120dc41f383370436006c29680a30b52013c0da8129168a02ac5dc90570dea0fb412881e7018102ae1f3804f0b5211041848b4501be055a02cc3e7066e0c241b8821b003614b40518527009e16a45a281b50156004c07e819100b211c4113419187ce013c2d48b450612006c2938337036a0dc410d852d014602ac00980fd0252032410686e9032212a2106c3e7009e16a45a283090036149c19b81b506e2086c29680a30156004c07e81290192415c33d8191815233cc6ac40ab809e024c10a820d178e415c0c88cc8803743b41b8821b07ce013c2d48b45036a0cdc249840f0156006c04982d7042a08345e3840113b6332440f8ba7032311641f6401b809e16a45a281b50036067c01c8bc6803716a402781b50252006c53b817512ea01662d481b5009e0724108845b00b22f1a055c5a9009e06d40948b45082e276c37481c9015612b45e38253032205d427384f50ad5124e87683cb1b623eaa20bc5a9009e06d4094824b05ba094c5d386f511ba12ac12884ad00ea079c20b80d884a7207c62886508497094c20086f5103e2e9a10dc5a9066e0f9c02781b502522d140ce8bc70392276c249824b153612ac252801b081e1bd43078039174e2c0416b881f20aa086a125c3e7066e14b4293801303a60b5c2078b010437094c12586f5052a2e9c40f821a803716a40278a77095612940ba86f500362d4a249c3e7009e16a419b81b5168a06745e381c913b6116422e85771992004c58081d305ae410c207825303ce124c6108ba686e343b41f38575165a0dc43d883d28b8f20741718db50e922be4561806c8b87050400445c1867a0a222dcc6bb0d6e0d822d8c34700d116be2eb85528b57130c1aa45a78a720d522d2c5d11e22130a2cad1290b2916862c18335043e00e22cacf93065d163e06d84f08b1701cc03784f48ae31b5c3c9456b8982132403a4515904e1f9c628862f0c563a8c1708515088e0ffa12dc82704b515a60a384df09e1158629584dd0c99156633b80128287050c0d1454f8a662fd22a6c6ef104e0b8c0d78b1d11cd152e19d82b6828b07fc0a24543828e0df2270c81d156912de27084b70025053e0cd814e8a4740bc4e486d513fd14865088d3f05dd145e2ea853912e1143e29f8b4e87970f9c40b83cb05ae13ce19b8edf21d910f61a4843d00fa26da015c21d005513362798f09099a1712268c78909a21e3a285c26f00251426300864318b10b4e26e827589760d520a4c7b504e9017602e81488417082c16944a1877a1282123c981048d125e6fe84968a0701bc84544fb8b62189a27ac5b10be100662d8801882a316c40a844c58b6213120a7c5b1029d00262e6800889e3172400440db81b6002225ec4bd001113a62e18008827704ec0044141828200220a3c1470011138630e800889bf183400444dd8c120022267c607001113262f380088987179400444c18bc6002225dc4c1001112de30c80088967130c00444a38976002213ac7b704e90526269814888f717542dc402f965200ba0f4c47b03d10fce551862884ab0cf412a407987e601e2250c3511bd90b6641382d883031b840c0407180e219ca069c59701a503ce07982ee8697115488141778daa05da03dc34b00f506b601281ac84431b546b241118442128a073c11101cd127e40b8614892f43cc6914495804e1aca248c81f1c1d03d637480f4891f00a434f43c5878a3e1a0d8c44703610d5e0138356890f207c394438f89b60e3a242c6f519ad08fe36e823e84df166c7d9406584de019223ccacf068111563be82b481f303e415e40a981520c220d4c1a90179110e5ba82fc8883447415e443da27a05c221bd02705dd0e261c482de882743141434187830e05c2207d0890179101e89982b487f7290c184406980d20d821f7cb3106810fb621a867a86ab171c00443318b960022109d06b001103fe7048039042603fc1aa833087d71adc34940dd999229ba007c00f01b90f9e007876e87c7003c6d143db801e148a1eac00f093d0f360078e028753003c2c74383801e2a421bac00f213d0a6e007829a86d7003c2704363801e428a122c00f04890156007805486c3003c4e54341801e249a191c00f06c50c2600789de85fb003c51942ef801e28e216fc00f14010af60078a0e8573003c2d742b7801e26d215ac00f14590a7e00786fe850f003c512427f801e1c2213cc00f1481005e00b86a084eb195432b867e84cb003c3e1424785de1c5211ec189047108ae409864c802308ac14f400f8f7a004400741038206002210dc2470435081e209835c82e305c44f840bd817a28ea00fc4b305da007a0e6c6d10479071e3da8ee6832b14f42f4418385da0d720aac2f308920ca20a6c217194a111c5be413d874e0f845978ca4825b1a4c34b865908a9029e1d98b0a8133) (ReplayFast.packedGroup 6 0x784105423384520c7443e8329057a0d0422b8ce10e7e03ac11980a284af08ac0378241079a0b7c17e834108261c6c28e8a5902a635dc0f08284839f0bf438d82ef18ae301c1a982fd1e060f3438d867105de0b7c38d842d1d1e0b3c1a081cf04c5058e17782fd068209442ec85db0bee14fc7a68c571e06362418c82cf1a8e15cc131847702c509463eb82ee84830cdc1f3806f04a2013c0da88170b52090456e806d2192049a128c3e7009e08ac03783370b5201b4128836a80db06d440f8a59001601b43f08b5705ae00e409342518392013c0da85a911b62f1c8a0819f04a2151c89f90c884a31ba4325864900f214b489f874c81b30504606817901b212cc00441eb98a2207c129807109ca01d2037c01b067a01ba060c04f1996337c0f580c108b60fb2094c543002503362d1804f04a2095c0948013019a05cc6d9427b9df205c2037c73905de006c19d82b700de1c6c1f38337036a09ec00982d700fa1f640b88385077e0fe213dc73905de1c6c636806f0e720bbc13d871b053301f40b88ae70a8509ee1f0827180fa05c212bc0fd04a3168c66f424b89ca14d2120c2dd05323b62115c33d003501be00d833d00dd04de02786f50a4e16a46658d0d193901be67e871b00de04da022d0731a9e132426e84bb008904de3e082ef15ce074a077c6dd08d2126205fc3a300d90116198814102e1006e184813713c20f9c022801b13ba0b8c876833709d6096c7f5815680370c2487681b500360e243678045066e02fc4f183cb0f8227846d8881700fa27441e183fd0802102416380ef0e9e437205fc0bf00360c2402290ed07ce1fbc3f8874f0ea217cc4ed86dd045611042fb8017129215ac1aa422b8dba167c1eb87f904223a9209bc7c1008902fe02287c1061227841d390ed07ce0cdc0da80bf00fa274409b83fd227e0fe440b82d7081e1fb4179874f0eae1b040bd80130a2e074e2b582d2830b13741aa413793c20e147f587d90e363d1c08184a317ca103a05fc18d061243b40da89e1074e241c19b807d1cb2274405f89e30772040c40b88a30d360ff414284c71fd502fe4f08e5900fa06341f38229017e397c10583b710b6223205fc7eb0fd2278403e89d1031a17cc18490ed036a0e9c00d83890d9e0cdc3c4878f0e36146c360829d055202fc1fc83851fd61f6c2e88f47009102fe28c89e100fa274418490ed036a006c1c486cf008a0f9c07780bf13b61a5c222844f0882167c2bc40bf8dba02fa077c38507ee2e6c3ed40bf98e202fc009877501dd02fe0e280770066150a03bc59f1775011600d8389061243b419b84130d92011409b911300ee103c0da81d3074e0ff41fc881f058e278438e8e8f017e1fac3c440bf93c21c7418486c9120e1e4428e824b05e60c1418182f9072616d43358263030a06243da80bf0b75074e18490ed036a04dc8898077081e011400d838908261b241f381d3103e3b6416382dd18a21f9c38d87910a320f220e9c077081e1fc42f98309026e444c20989e10e3a01dc82b840f008a43b40e9817b0c02110477c859f093a27442bc857d199211a41f08c7083a70c2409b911300ee103c00d838908262784747890707ce08a43f7875915de0b3c44683290e3a1b2410587910a3a0a140e7c3930fb101de0e789e110160c2409b9113008a104c87683e7066e06d45708ed907fa0b741e18c51183a01da0e7c309026e444c022841321da0cdc3e981b5102e0ff41e1824b0716274209bc30921da0cdc022830107cd01262518354808b0c2420990ed07ce0e14022804913ba1b8c4ed86530aea06d409b840f029627847708827036a2bac2f987a50c9a167c2958cf307c239e20a5c82715860e8c1cd8af91d9614c484e902b193609ea09bd0ed036a0f2c6d881d30a5604dc1154049808a006c3c1829f070a104c0248ac307420e6c7658ae1183a2744207814b00360e241fd8cf31b16241418383108297207c18490ed036a006c1f3859f04a63cdc3258525002617cc16b8aeb09e501262098385049501161c2830908260114024911304960e6c60e8ecb00ef276c329814b0882207c03b414b8f7615746794077861243b40da859f0086192c76b840e80930c2487683e70092171c2988ac280930f9c171830921da27842ba81b5104e0ebc1f08156808b0c2487681b506120f9c19b804505ae08541268fd700ee012427940778126025c633404987ce0b5c049809707ca0b12022c3850612104c022881f104e27846359112808b01dc022801b07120c2420986c907ce01242ba82e3075e0e9c00984ff0342103c0a581cf0c9a1464217848a839f151c72a87aa8297164c184404980360c2487680490b0a0fec24c8f37204501261849113070a104c125801b0612104c03b90ed07ce2b0c1d0839b15c2012416082710882073c27982410295073e20783a707ba3d340d08159894616aa0a5c01b00161c5c46b86a680930e6c4e88c1d00360e2418486c922260e1448383e7036e084418881d1060e07840e7825706de10bc6c5814b02b2012203bc3e7066e37a403c8077058e0b8c1fa82508623006c1c483090d92241c211831101ae033c6bb833f0111094620983850612444c125839b13a23074561801b07121b248768ecb04a20b042208cf306e2193428c84d909ca2f543c7437180360e2448385f31b62103c6c587bb0fe2))))) (q (q (q (ReplayFast.packedGroup 6 0x29cc1be812b011a40442df4191813a27644ea89d3120e33cc044c42f1b1643dc6ea8089032109c61f4878e82eb130c128904f02e909463bb8775049b004c0a384f0845714e42188e6e844f288470986ab042e09fa0e7c4dd073e05042e7419d8c021dea0c8c45716e503d652c80f4830b413c0ba84df09ba004c13683cf0e8d060e267817482f3115c1814175898616ac25184b31fce01d42c781411819058e22b87ba82a3133c2d5414b819e0dda065c0cb01c2044a09bc2eb030504a64428124824f038c092410d9fea2814509844b0bea3282066ca371e9a283204fc15102f101be25e8184803b06342b6401180220c8200dc911025100261158009066e0f9c0e78301036a006c081880f02960bbc06688270982417c2b083e0803708ac00d8171001201bc0e783e7066e0c04407837302c5006e115801d057a006c0048a61081e01662fb8cf0803b01641f3800905c608ac03781cf066e016c177809f0602007483c8531019b3fac138401d8b3e203c18082e31a3e1d943cf8613078202dc2c08c3120be0a5400e879b049902ae2598712813f1b8c171880f1f5a0b643b6879f0c263bd203cc14b101d01661f3800900de073c0558191013e0f4a004c22b039e0f9c19b8009044e016405e80438206013c0da85a9102e332c0218127178e05d427a86170a5a3eaa021c5a9036a332c0218175029d0166115822705de073c1f38009009e01bc19b80790be601642e880cd0baa0e240da85a911b63ab427840cd80b2174403c85f30456089c3f481cf07ce00241b581c9057a17dc46d810d09e10166115822705de0bf402c8227001208ac03781cf07ce0cdc06082ef05fa0cdc15a8bfb02e21bd4242804f036a16a446e838900ea41cc09b80cd057901e611582fd0012073c1f3807903920a6a03cc22b044e0bbc17e87e9039e0f9c004804f066e06d42d488db178e06740cf82510ba23ddc18b841306d61c74374807905310c5e00481cf0456089c17782fd00de006c1f3833701820ad42ea8d4f0679094600481cf07ce0cdc115822705de0bf4128871d050e030414dcb2b056909461158251044f073c1f3800900de031a0b1ccdb07c1053e2d1804f044d031e40f83071d9637142968ac2801301bc0e783e702c60a6c18b830715860e6c00487c1071e10fa004c40f04560f9c0e7806f060e0e6c0b88009018e167c15e85f7036a207c7658ac300360eb419b87c106ea053c3268fb10e9e1fd20a7c59f0b0a14e40da881f060e3b2c561839b074618c40a784ed0a1a12e427d81a1033e10041e585671c710f2e49a90f90f59031e0e7806f036a207c1f383071d962b0c1cd83a107460cdc325825309b214948788fcb002624d40cf812280130f9c0e7806f060e0e6c1d08ac31d96086c2518fcb00120d540cd80c686ff099c86183e109d20dfa094c3e102510e0625d83e0862f08ac15a829b081e058c00d8317073605c46a782fc862f0f9c0e7806f060e058a14dc22b02c60bf4037822b05be073c1f387c1060e2b84209829b1d960ad4329804307023d6c15e416382c60c5c03783cb0786205c67443cb84da29aa18fc3c31d050c5e115827b84e20bba0b1c22b05de0bf400d806f039e0f9c20783170e9e1d4415a831f03ce104c0b1859f058209c42cf891105f5058e16f82ef05fa1c7415e8163063209ea1e4c59f05f5079e36e81e6863f1ab41e681e78e26264434181e71b3e01dc00b4317881e08ac03781cf00360f9c19b8317063e0f343f782ef0baa0eb419ec38902e10c7e18b822b05de0bf419e8e59081e073c11582ef068201bc00d83e7066e301c52a81710bba0c7c1d285df05090c7e2ee834104520c7c2ed8388867b103c11582ef05fa006c209871d0f0e0bbc38e82df0682147419e87d907260a141d2cc070fda14043f7433d9cb20bba18bc22b05de0b7c17e833d00b208ac20782fd00de073c1f38337062e1ae41d243178456103c1e4801b039e01bc1f38337074a0f2c18b87ee879714e423a8696874b0ad436e83a4879308ac1778bfb02e2073c03783e7066e0e2219ec22b00360bbc20781cf05be0bf403783e7066e0cf435686b9074a0f32108c1e7042209321d2c2b505de2fec0b8838907920e943f643c983ce08447f240778b3e00e403b43a58be617dc15e859f00ef01dc752433d97f605c411487d70e3a0a1c1c48c070fda17f42fd833c85bb0b741cb8cac871306d41a983e106e20e5c89f4371836a15ac1b784a31fd6036403a436fa1e2004c26f835486a712ec28181d2867b1f5c392808516050cee04186028663051c0d143199222260438984bb0966128c1f0801306233fac0e243038eb21f9210dc775043503d61818712818306d42d480c0815703d404a80aa860f207c76c87e705ba3142182c71308320c0e251807485f700e455b4247828e347c12342f99f62094a163c81f09861f9a162ccbb18ae0ca2120c137019901be11581cf00de2e540e7833707ce01bc17180bf09d60bbc1cc8270817f0b8c57c881d017d073e00d90ed0a9501be0e7806f04820a7c13242c18c1e0bea14fc1b50b3e07ae3a081ea84af3bb41198bab1a8e17cc5e28354846703b407583da839f08ac56d840f00360af417e8c071e06315c1158adb081e0f9c114801b00de104c12082bd039e0f3417382fd0e360cdc1678329111a095c119866b0f22) (q (ReplayFast.packedGroup 6 0x16413c8009158201744ea872b1416052c0458d4f0d8a1d4454989e715160e6c163871b14b208340a9865c80bb016413c8009158201fc02e814b20e6276a03fc6531976276c60380b905360b1202ec7d31a2a1b1400a839b058e1c6c52c86690cd6054c0f0822680b3288c4ee90770df9001e40f805900fe28dc5098d93024e001c19b8a5b0692085c1618b7d13720f1c22381b514ae407c288850511ae19344a48c50800f27d451486c3000e35c4115805d139e077c6dd8148824f0ef41b68c51024d052649789f5157235540ac87ba824f207c47a80c502920d44479405d945224bc1a7889905862b4c4fa8ab90332037c13087ba800f1b0c497881f0fa6130c093808913ea2ae402e8d71000e077c65e8d551b76184413190a10b76058c335407f80b2207c03f8161066e031415f8179141217dc2d88aeb16f905e600a85390b6234545be8ad3074e037c3f88f4d0fde38542fe891302f10afe19b8a0d0bee16c410b8b7d078e38ec80f416180fe14e402c816114122ba40d441618a72207c0b086c31fea009474681a904560f3c15f836713ce23d40628351079623cc0a442bf869e22641618ad3002a27dc06f8d15085e098670a822d8b7607920d4c3150bee11247a682f3074e1b045be836682c314e450683d3124608ac1e78d4701be2b4c4e481df1b7605244f78d151aaa05662dd826282932b4c40f839b077a0db43f390c705ca035e64b8a5880ff130c02c8127011200541b3805d869e085c5698b7d078a407c2238d3904e9016602c85d10986314429c827300ba284c5148f0d2142035c0678e8d091d017602c84c30a7231442f78ecb0ba201744ee89d91d7e05644e9405d84e6296402e8a090bee3d3467883a706da27aa02ec00900ba28345db8d7913660c1c1f18f0d2142035c4b0848e80bb11e40a540598012016402e8161125e278c5098d93145206a41168881079e08ac17387bb12c219540a481e10e420c2c1878dbb0ce20e1c2a8835d00fe219c46185f5057d08b60d4892f08e61f4c09389f51ae20224056800703be32f46aa8c170c220a4436c81f7107e36520b1c71b0cce2e743f3416180ba016423980090d0a05644ec8a09129a06740b08127194632ec5b48c070fba38a20b0c9d913d641941d683670e9e1ba46684159801211e40ac8ff50a72052c4ea803308923d34651874f0eb21b042228b7b06cd052e29c8ff5180e0b9c153814b0f7505660048479024e307400a8da1025233cc4ea8cbb147e11240a5c3290277115c06781c71b7504a66d08c75075a33c452a8d2d0dce0c0c075856502c502e6173819d0d8628fc60389610caa0c7445d835d1c5203ac05c405d80b2002440f8a371446277483b8a0d05ce04a402e83e3015a04e41f688db033e3dda09cc39b07821f9c1be813914b101762fb82e7124611cc40f805d002a1eec1cd83cf0456195444083ef0fce0524130871b03c20da433841299446049c4f7805d07c602b4044c4df02b213c45f9813b14b1017649184731a2a34b423780df01d626cc22b88db107a223c4e4804b03be35546cd4059879a01644978a3713c6284c6c98a29033228141738b970aae3a6c0b080cf00ba07942dd87ba80b30f3411683550112307400a812913b201645044129801211e40948cf313aa274c0198d150892052c181412999e229545998c750be60c0c46b85a707ed0226004810d08f20d940448c0707f228244fd82c51e9a0fbc3578128811333cc4ea80331e9a11243ac808887f3301c1738c75065214e41fbc7bb08ae0fbc4fb80cf1b150fbe0758d4686ab00240938c1d002a36841aa8cf313aa274c51f84491e060ca44ec814b88f200244b08d8b0caa052a1aaccf1166617cc46b8354845b00241e689231446277483b8a0d13fe0b9c2178eed172e155c74d8161019e017411685f7110214bc22b87f3065108b649187d3024e18444f781e1070e0c2a08ac04700f604540d380e304590fb651b89dd13de283471089b287d3136c2624029805235e439740f186ee217419480f1014106f65f181bd0f750f9e3958d1480ff35e429c855308523a3439780298a72155403f8e06804f23ac2e14025805200940138ee487cb0fbc48943db83c206b214dc29b1b150f4e746822b07950f3e29c85d71e490f2e2e88c510b4a154c139842903590e7e40d84c3099e05442788aa1010e0c042c1859f183501064e9804113a90e7678483e8852b14b421c829486e726f407f89a685b30b644d84301899e15e2144c28906e60c021c7caf51b4e0dce3bb8038867b133c57e4317899e15f2180c289205a2bd216cc0ff138d0a262308e19051106462cd86ad11ca09e20c1c1830e820642161c6e918210a6e06784568387070c104427189a209c214cc4d509ae2e5a14ac4a309d90a2601c8e6484a319540d642278c2216720e7c5f31c75064626181510306133c278827509660e7413381470026036c1bd82c3219505d652c8a7318e20df41bd8139011a1c34136801308ca1a841228c5f04fd049e261812702e9061629c8aca82eb413c0ba80f509be073a095c14100e9049e3bb877504a2137c0094089813a1d3c3a887570fd60c0c1678865110a064409389eb13ce242c4f290750111049e1d38185025627ec4fb822b0512049c5d5412b8a723304357812b0e2612bc46b85bf044e01fc6c5412b94b2) (ReplayFast.packedGroup 6 0x42606e848702760b8c0a48109073d052e0cc81851371052639982e3103a0d3c1e2813d1a3e004c2958166827b06bc1e3840082131ccc1c1881d018204f468f81670e2614c429584c5010e2fcc084863b0afd04f604a808d183a02ea060c0090f6a1edc06080d5061a169478f413b8236037209cc3e107fd04a629c8bd90bae174c60b8985050206aa08dc81d0ec21ccc4be40dd8f82037408d8159103e06d414f859f060e3cdc56183a114ae0be208dc00301ba056403f83750a720adc1c18e6881bb000c14380dd01fe0f1415b812901aa02e416f8d8b0a72130c044805d002502e62cd80b881bb000c14382b50ca60c24297807080072b6c00140c78856156a061c3491ccd028e2e88eaa813f0dfc25d85028133037c0fa8704807b12dc01e4093823a1b0201ec2750499000e3e0803d0006165c2c489b914260f6401e80030b12284c2cb89b90b2628140da8a290b0a207c4f1804f04de0bec0498ecb18a21f8416a8fb907fd024e13782fb012606d404c881f06be192c5618bf3099e296402b85391312194c5188461163e295c681811b013e037201ec7c1007901b62c989fe807b00f4001806d01460f641c1826f018501b62c283c5025206d41ec809d018e1f8403641298b0a0d8c1c180b98c4a142a051c003103e0d8c1a880c5017101b61a7881f0c9619442968507088e028a01ec03d0006161403680710252165c29c80c1036a02e404cc81f011a183c56f80990c9504a6036803d00e2000c2c2881f0b2e14e406081b506b604a487485f316ae15e43278a59029e021c282912e825306d41cd808d060e09bc0f540c1936226bc68589a480db00f413c800300da02a40f785890e56282c1c689c0807b000c2c2803d01820b04061c08d017103060018585013a0d8c0da808b01730d9c00a408b811a1dd4293904f04a500f60018585001201b42ae82c100fe023400a85970b2614e40458905007a26940e489d2811b207c1f0836d1e2e3144061406d8b0a02741b1804f809e031c1ad806c811726bc0e489fa80071f04001405982fa11ac3694027863a0ca41ae82850ba635e2012c35b0181001e15481768007207c003808d000628a40128a31004e0f6402c89b901aa16945a080d70fce27d455c871b1ae2065458d4027800628a40128a310ca6001c038852f13c500960018007004a0f640a682890f310096001800700fe023400483cf145208ac4f182e70a7228dc4978e8d0f760f2c012802703320da433786e91af205244e740278296155a012c003000e01fc0468009079e28a411589e305ce28dc497881f0fa60d941cd81390fce1c6c01289cf03be36ec60b830b1aee09f2012c07f0a7202b414f81991cd226e2001c007004a000c48d8a2314421d443f7802707b202e44d78539079e37e406a8bd91596169426980d713d60ba45e98414804f288c5108b2b0ea202343f7818d123600244a689d900e23fd45f18c071a9e31e41e783291136009c1bb4003804a001c04580b90a7202e41158e8d0796035c00a82e91a2a000c32982d901aa071c1a48bd681af207c1cd83bd018a3c5c3f3834f03e2035a05cc4c30306022402e80b90029030e09c80c28117023440f8009158201c429c822b1e963fd44b083cf079604a432989db180e0a9c1948ccd08ae07846dd4071903e130c0a884cf00ba13c425184b3178a306c1354025800e207c03f80250a7201c41ec814d051226bc13f836701aa0cac4f585a5011501c6511807f0d0a00244a689d91fea1eec60382a7063a21f409389eb073604f41bd836d04da314401c8e6500e1049e00181c3133901c640f839b027204f43f38a590e7e06cc09d4025800e01fc046881f004a0534144827f065614e4115807108d2165419b896106ce0f2c00a808b873605d43f340718c1640b42d0402580fe1a14046855d103e0024012808b0a7208ac4b083cf079604a43db865500e200546d083670006049c0a989d302b31ba43374153885e362c0a5c1e5019e16ea093c99d024e065a038c81f073604e43f38a5714b21cfc0d980711cca369c01c82b320b101c640f839b0fce29640d9873f027201fc29c800900e2167c09d813d13a63c4c4d2413b94ae0e6c6388ef70af6405412241298f763074176839b0fce1c6c33585ad0cd1049e69680e1007902360c883cc811701fc29c89dd05ce00244b0822b0796022c5d1832101be07d41c789ff085e155c06480d5136606d42cf88d10241022e4ee881f074e0eb44f7839b06f604e41be87e718e209b452c8039093a023203fc4c302a2133c02e84a31cca14d4561819280b3296c1a489b9036a375c19c40278fa6033c6dd830d05020e52003c81f000e009c6c98a29146201fc02c8ab9163501fe329898913c5009e003881f004e016403f8015011628245109073024d022e0038027103e016400a807f025209e46d08ac101160d9c68a8349078a194c39589b11976112462583290026115c02e80cf0bee362c2e041298a72049e261808900ba02e61b383c50025022e1f382791b422b047818449065204ec68a407f903e009c02c8a2320ee28ac3298d1513dd017626182d280b30e6c1de88f5018a3c5c6388351069e09b41118dda804f016402e8a0914421d4483990eb0986009a02ec05904f20024560805d0f7233cc29c8129098641d4013c39b058e29640a0802680bb))) (q (ReplayFast.packedGroup 6 0x14cc398808f0a9e06bc26f82e10ad6193202ac0410e6207c42ae818f02a205240978f95040a339c09c82f100aa05843738bdd1802132c0ac42058e62209c37782e31daa023c3a781af0fde0e9c0bb834f080107c641384cf1542153c170856a83d73fac03a825f07a1023e398808e815b1b5c3b086630e620c64389894507be1a0c52483e8815711244c680a716d22014124407180e2301438a8713060a02ac13684bb073202b20f2c2150eee0efc1368efc83c301f40af41df990e0f147c940038006162a021c0030085077600184f4838f000c29041c3800610f20ddc00311bd06ae00188b68333000c790413f800604fa0cbc0031f41065600190a882df000c0b7419380064302079c00301e506460018bae830b000c86f4183800610da0bcc00306d505de001907a82eb000c87041678006423a0b1c0031255058600189e082bf000c1774159800626da0a9c003146905460018a2e8297000c51e41498006280a09dc003142104e600189cc825f000c4f9411b800609ea073c82701cd04267b589b881eb000c17388b313c1039e83c86330a62360a031c58d00c5023e4138d1f0f521eac295808e8127024c7a640e3800634a44958f6b13c20b9c63a8a65159a0ca40af8285064e397206ec7230bb21f5a06bc5f706f103162b480c18436294a05fc07d13dd014e29f85f717d62ba422482f300a502b60e28012802f06cc00b408f85b6004a046c5390379022e3f7818d0b26020c72f82a90f1e0fac34b844f063622b2044c0831cbe09c203fc53719760e74694805680f3209c0da8dc9067101c60a08b95048d01762ee842b1e3100be1a48593131a23345ec8acb0f76108417582ed026e0cfc1488391005e1f6202dc5930a6e23345b0844f131a0d2456580e308420cfc0738263100a0aaa02bc4490491013e23c80b28083000c132402b899e399200bc3990271002e0a38569051615aa001c7c1103e0104027800306c2017419b8009068a0adc0da80170016015a00bcc4b07b2016c40f80c500060a1c02087e717e60e841af827f011e00ac52b80171f9501760278003050e022c056830900ba14dc15e807f00e10176001805d011a05c417484c30112004c14e8adb017a0bf458d82b500fe0af44c486570caa01e469685ff046502b602e84c30112004c40f8447015a0d4447d82b3065902b602e8003011a05c4174804106c2077c5eb82b68117013c0018539015a05c4046808b18a21f841338cda81170e6c00182870082207c06b87e7061229643a082e7163606cc6de82b5064602fc2d4808a817f02343ba881f07361f9c52c81b300821d046de827f048a2a342828192815b013c0018adb017a01041b34079875a1fd469687590eae08ca02dc7e11d96207c02081b506a2100c1fe81f119b6111a027c81f0082298439980f500b6030406e811b009e271471f8539015a17447658c51017e2f6417089a303760ffc7dc83dd00f235bc4e08b2d0ece4282056c0f50a72030400a8733103e1f9c5f98385098e258468a8bc3061a19541ed404f903e298402d80dd0182005407a8733009e28a429c80ad0ba23b2c62880bf17b209cc17089d9135e06ec1ff8fb907ba01e46b78a09165a428478689fb085610840d681f7133902b65308a29103e030400a805b01ea1ccc3f38bf3015a0e1426381088237016c02086ad025e3b4a084c5850a720ba448d8d15079e2f0c6aa830d1ba60a440ea80cf135e0d742cf84111946282206ec0410b61013e060804f002902fe62882e11d96207c39981bb07fe02fc28a83c70c76347c0ee40c18e6604ea027c05b01ea1ccc530881f00820d94174804f0b0a02b47658c5105c206ec20183ff1f7202fc84e83dd06460f246b78b2d013902fe40f85150c9e14ac22340ad8e66207c3f38bf30a623a0432381af0c720fd434e801280f306d440f859f079200e42958adf03b9013e0ef85390d96258468a822b1aaa094418740418f8203740278041015a121c02d8a6100f2052a056c0f5009d01e640e80788083037405687e9009e207405f87330236010450589db0b1203d429780790181010606e804f02361ccc05680bf090e3bbc56080f50082042409dc08d09c214ac3b28ea2821314e40048c1d002a1eec4ce872b040a17dc34740f58e66130c163874b01120e8c68f80f481bb052402740ad80b6013a03cc1b500f201aa027c7c1017e000c15e8537009e0ad4056834f050e194c40f80c51a2a05c2056c0bf00060a1c0278309056a194c1738a3f0579023e00182b5057a0bf416f8d5b15b602f2027c04f069e0b0c001804f011e0b7c10b834f15c202f405f82bd0b0e2d646258447203e01742228ca2811f000c05f80dc809f02b404785a9009d023e1e680ad06b606d440f8003050e0dd404784c300ba022400982d7080610040058fb8811f000c05f82bd0a6e0c2417387bb017e000c15e8ae1017a17dc16f85870a6e0d6c0da83090012207c17e86570caa023c1cd83fd060e0e9c39f87e10fea1d6412b408f817e000c15e80bd05be161c29b835b036a0c2440f834105fa05c41d685af02123b641fe830705ae427412587e1011e0f72084cac3158e131c11640ad800602fc08482b70612002457080bd017e0af40568095011a11bc0b841098006037615e82b706ea3a6a05fc7c101ba04240da80bf06b6167c2488e8117e5) (q (ReplayFast.packedGroup 6 0x16c405f89c90d7e02d44ee81ff0efe029c153844d063a0b4441f823b009611cc03640b59ed607ba056c003008207bc001844306b606d403680978dea09040a7409585260a4443c81e3132a0d72047c20318f20c9407286c6811b0e443ec82830ee501c623e878e80d717546bc808c80d3102c2584055850a19741d2878e8063113c1a1400f825623c2001c0550006003c004903300d20d1415b8041001e1b5c001800920661d8433180ad15621cc44a28b130d0625240c08990801f01ac001800f056e0d141b08003066e209c00482e3027a057c68f807d02e20ef4018873501cd003e007806b057a010404782df0b0e0d040af878300fa02cc0388170811f000c004833700821bb45968f8b011d01ae00183490b6201ac4d880030b62002419b81bb012900c61de8030812b000c1a485b100d600244d786530d620d240ac8337104e16c4171813d03860d641de871b1a3e039a035c82705c6000c004880f00d606d422383af0dde010203cc3e50165003e02a800300120cdc03c82b7068a003c1b040558006002419b85b1001f06ec020400b88b21174223904880072984005800f0006052c2ea8055217d000e00780030d0a002c3c1808700ab01540018041044e02b2043c36300a6016629c82bd02762f344d5405580820854001403f855a2792007c0030082003c10d854d015900de0838c5b0285005e06a8557149e2f5a007c8270dae2cdc3b680130ae2144c63387111c1a0f5c3518b5105b6310467c853119ce1d140b78ae30646167c01f81648007005c15a80bd0006002c020800f057a17dc01b894105bd00de0af85d5057a00dc5db82b6806f209c59681b5044e088c0cd83c10dda1cc4602834d0d0610e421a8310801f005c0af800300160104007803700a30adc1c18f6c806f1cc4616810b078200da014c1db0625005e001800b00821e0c00b8a31125e00a4509853f00aa05ec2a689cf0d7e01645028ce7089e16340fc89e3153e2f2406f8051023e26e202cc53f029614cc37685d50b1242845ec841f137204440e78b2c80ab284c29f892f029628c41118a051792037c2ea8f0d217e03240da82270762273c1a881f913c5014613b804703fa395c34b4029802e052c001800b00520f0401b803b985626e2014c0170082002c001800f140a052c41385d50a72164c5ec89b91ed606d4113810b079e23346bc855313c6273c33b842105ce0e1424a830a802f002c3c18029002e091c04e803b00a2018c48780b280a3244c059403b923e02ca00bc0290006002c020865f002e05ec2a683c1006e00ec0ac8163029204e406a853917b22b2c2eb842117b6014426540378c2606bc413859f01fa30c432581a30a6205ac0ee40178052000c00580410cbe00dc0b181490a72164c1e7801702b203545658421045604e4265804717b6030c0be8051834e048c09b886e802f042c04b8016806f00a4001800b006e00ee1c18dd10f0602ca00bcd1f104e004c1f082db002e1d140734037904e167c0da810b05b619dc82c83851dc23a02014c82700060d9400580410a661bb4028816302a2003c09d81830bee1cc404786a9054a05ec09c874f0d7e39847288851088a00a408885d1083e00dc0ba400f801e00ea028c0410006002c11183c1008215340d786ed104e3d1c57383850e360ffc1708c71038a07b421a868280771bb4413805500b20254028803b010e3fac1f884e2812b01542cd86ed0a66209c25588dd08ba077400982db002d021e4138b2d036a19dc01c405980aa166c413825b05c6314c0ee81b315be005a001c11b000607c2007c1af104e14cc122400380b206bc413817b012a002c020865f045a0ba403e816302a214e4007814900c6164c05d813b0cb6184c1e78731024605642cf80fd0c9616040018087016a11b2091c0d515962f5c186842b05020a14149886d10f2069c26581e2801f01f441381af0a6609140c1813b02a2058c00785d117262edc39880c902b21aa415285a9165a04e43a7819f04b2048c1a88160801f209c0d78533048a04ec37680371b1e19340ac81a10e623a6c007841f00a2129c3418cf5039508b60d788270f0604bc485822d0a6609144f3858901650916309859b0c9d016602c811a84571bbc0474059801608ac02c81f1048a091e0a8813b00c60522122c07d046727b44f3806313c901660f8822b00160104119816302a204bc0a485390b260f3c04786ef19ce04e4178816117ba056406a8acb008e01ec2158059018508ce115800b0f0601f4116c90b030e02ca115c04104471bb404740558b3614cc4138d8f0c8e06cc01c874505b6153a005c04100aa088c11583c1001508ae41386d70eda08ac0d9822c8457209c36b876d045608b63a287a90f5614c4213422b904e13241cc85610ab1089e413825b1fd601aa111c055043708540204219854e09543734215904e1b5c10c8662841b10e421a8feb11e2187c0a0913701b50516173814482e717442b4405b8382016a02ac05500e2010208fc3bd104e06d41a887051b92047c1fe822302e624d2038c73106a60f840388d1f0ad20816260809f0ad5015602a81f182da052a02ac055023506ee41386ef05c604f4047405580aa07c404e8041031e05440a4813b032a04bc0dd86bd1be235c44a08eed0c0204bc0b18f95040a0ca409c8d55050907c602088270dda) (ReplayFast.packedGroup 6 0x16c4e78a13125e01ac4f18b5f05ce09640768239215d01ae081805b125e01245098065139e000472c86b7031e010432f83bd1b26263479880bf0b12098c0308291116a01ac7288851026e0d740d68d7922360c3421987d512822d840c5802080d71d3c3638ef702f61d1c009826703a5016e03280010092063c1b280410cbe1d4455e808f062a0b9c556806b04b2016a047c36507ca1adc4c68e59017e1d443f6818d114602ec1db82a921f60222035ce590d6e240c4e0898d1e62214403840658206000472c8049031e010432f822900ca284c497806b13c632ac7988b690cb201c2035c103000201040c7804900ca24bc50982291cb21adc32f83bd1e621624035885117c201c6149829110f204dc51f865b035a078c187406b82061d3c77b80ad0156174485f40658452396435b8751157a013417380a719562ab47988054809b1d443f6818d0452396435b83650cbe0f9405f888f1146235405d820b076e17fc2c4808b17c209c2024c001009a019402489db031e0c7c51882e701ba3fd46548e59180e0a9c6664065831e0c7c02680490aba0d9400086b701ba396434d806500d6273c5af892f13c607fc14282e70642228c45c8189077608e40418c91177e1a5c038812c80d71a6c72c80dd0ea23fd43f685fd00d60b9c0538aad03b101ae48389bb050a228c02e40658d36396406e831f0082197c1148065125e278c14882e717c6023c4dc8097140a164c035408f85ce0a1435b808f01290196114869b1cb21adc06e83650cbe1d4455e8ff50fda17f403289070d820a1404488d50115019672c80b4809b01242ae818f0002000c08180cb123e276c518804d138e1dfc6038cab054e1b9c1d38f31017e333418183a509de0bdc38d912f09463fac1bd806506f903961cb837f18e2163a026c0490196276c17381031462247c2ae8001045203944d890250b2e03541c9839104320ed41d98f31017e20f443683031dfe015408c86cf009903960c780d9815a0102065c4cf031e040c024836500021adc72c80d901ca24bc4e789e316be07fc17390af1956037c0c482391516394434b8659088a3cc405f858104c621b42c2859f067e05fc06589b881cb15741b2805b957a1adc3a887ed031a3964798898d01460b9c1d98aad0b8a17ac02d40d98002396435b818f02060124020865f0452036449789e305ce32ac05689b9182e3cc405f8293011e075a06cc2291cb215741b28751157a1fb4798898d014602d61738aad00b5028e48380bf017501260c780011ed601244d88c2b1ed626c45418a31123e165c06a80a3131a02fc4e3886d1dfe132c08989fd01be0cf2024c18f1ed60104541831506ca197c0008e59016a012434d80dd0076018e35b8751157a37e43f685fd0d82080415483eb0f6e1964556826310b6017404a89a2809300040c780b51cb23dac5418063125e273c4dc80d51e6226345ed826309122f642e8803d899e13c40a0803d00920b4c0f540638d6e3dac1de83150aba0d943a88abd0fda018c05d8dd1017f3964798898d050902ee0c688a311aa0cec1db4063899e018c1c140b59cb23dac1de804120920f140ef84050072118c798898d0af216146e88291026e01ac1a940b383fe42bc12c823d14f1024e20380fb08a9017635b8751157a1fb42fe83b700ce07f40448bbf08fa1a5a02dc6b70ea2301c02a404b950627d2000c0031456012c00089c9017e0d9402d89b300ba28340a289dd150628dc6cb80b301261d745f540b38006283451589dd150628dc6cb83bd20ee2edc5da85d1014a02ae2b482d3002502961b2829d1dee1b0472a405d8006016c4d98a2b000216c405f89c90d7e012c49180d501662f6c08184cf146e01744ff80a513ba0b9c0ff8ec1014e29e4226832901c212342db40a5877a018a02ec0d517b62634265805d1dfe21ac4368489050a2014017406395fa42ec13780b9088a116477b826d020a1d3c68283d10d2207441c28e9280b7000c51580010b6202fc020804b124606d402d8a0d20ee02cc0818a37015627742508399072e33f41a9837080b7043c0018a2b000216c44e486bf017e012c491855d0b3e3dac4ee82e703fe1dfc8578cab14f2037c0c480b30206133c51b8581014e113422282b106521a5443082850f6a391c2ee85548003000c515800100120d244d9804101f627fc03e89ef15063dac51b8a0d00c602b2000c2290096000c4918a2b0082197c03e89ef016a26cc06a80b3131a040c51b80010146283483b8bb71b2e1bac74d85d1014a02ec35e844f00b502ee2198841116a04644398efe814b10142288d090ade17cc06f858f041e41a2000c003124602cc0818a37131a26cc020865f13ba0b9c05382a7011a000435e805d014a0762000cc17054e029c173898d01aa02ec591875b09fa00043da853d0a761a64101828f03c500064c680d517b2155c3dd85dd0002090a052c75b014a31e43da86590d02025205dc2b1063a21c441f817f16d5028e1a783bd19de077c25e806f08c6028c20e40b58006012c03e89ef0082248c05980ad86b606d41c4873d19fa15ac1cc80d8812f0d6c0da80968097000c2218003145602b42d880bf06ca272435f8923009628dc0818817093e0f0c4ee8af705ce07fc8578a0d17c629e412c856301d6157c0c48cb103820d7445283ba8097043c0018a2b015a)))) (q (q (ReplayFast.packedGroup 6 0x584074825518f2318c346801e8027052c0a981510d6e004a005c0310452000c000815302a200140ac86b70aba0c7c0d5814b0fda1fbc2f9818d0016058412a8c7902c21fbc0ac87ed031a010432f800302a6058c0cb898502520a042e281e315fe21dc448806a80170c7c0a587ef074e0d9435b8315069e077c1978b5909de037c0fa86c10b2e030c34b800b00ce11f40a44031800205440028159025e0ba4018810315ba04ec2c8853f15061eec0b080f301d210ea018c001000a05641a4800302a605440978b7f0452010432f86b70356052c3f687ef14aa3e540c68177006204ec2c88f0300920b3c44688c700d6133428f40318fde06342f982290d6e002c0a4859900620b3c042886b111a21fc77f806b03d23bea018c16315fe2e6427e848321fa1354316400b8b36002c2bc4005800600040a9815102c600142d8813900620d94021881715060c7c07a8161016604ea021c031000600040a980050b62010409c81510d6e058c0d5814b0fda1fbc2f9818d008604ec2fb8f0304b2004c0b040438b3e3dac0b081ff192629e2018c0030002054c002813902a2058c097816705d2127c0b090af07562b7409d82bb12b10016001800102a605440b180310086040c40b8a83063e03d40b08005009604ea021c0410062000c00081ab0296010c09d87ed0bee02b2021c0010296000c0d580410062043c0a981510d6e058c2ae80ff0012058455e87ed05ce06341d98c79012e05242c980ad17c63fd41e780f1004e033c6dd8281061900c6001800102a605440b1812f05d200c409d80430296040c5418161000a012e0a48be30935010e000812f008200c409d800302a6054402181771579010e114831501f601240a44031836a000c000815302a2167c07f81611a9e052c40b8635000b0d6c0214001800a00240188001150628c2000c031000a00242d88349136203fc505831500020104049807d1e0627b405685f70a7e3d34179805c80931adc2848f95012100c60008005001216c41a480310092012c0268a831372284c29f805b145203ec5028bc901be321a02dc6b70ca61c741ac404d863e0422025c0050012012401883490b620004025804d00b641cc4d5405b862a03ec839869b1cb2244c4fb8e890ea20d9435b87ed0fde37e42fe86c11cbe134413188d30115013600080050b6200c4024804b0ea2000c5f581908097001400483bd03be41243078463097e15e420e85390baa16146094049800a0124004807d00950126018800506920d1c0048049009a016a035d0fd04161e3a02dc5b100fa070c07d8232809b01f41b940498fd2000c02d4031800a0d242d881030062012406c89b8809300140048031069216c40008315000601240208751009a1fba024c3bd02063dac01e81988063040c0b68103000a000435b800900061d44024805b00d62cac30085ff0b620c5403e81c301f61fbc4f280310d8101ae03e89e680b701f478e40498012133c70481c280270e9c1b28315014a1b04009878c807b00f42b584c101ee027a002c18f06ca000402480051416016c29f806b1462205c1e18a8313b60b9c04c89c70efe1eec06e8ca9059232e448f8061117a020414b88a710d20a444e382e70a7e02bc04183bb17460c8407581f7026a081c2df40af923e0a144e386d105ce333404781f30596388c2c680a79c9208d40758494810314fc04085f901da344c2b9858d1c510266002818f00d628c454189db0786205c02d8049000208a41738a0b0a7e247c06e87bb195239641428071070a045c4d88455069603a404d856f1c4612d2038ca6506ae1f62035c05b0092001450585f70fda0014024805b141617dc032c74f0a2d017622486c080b701240028a0b00020a8c02e89db131a016c4e3877f180e3c0c62b86eb1999016e0008041000a01744ed898d05460124505818f00b61fb430085ff180e1bac72c8ccc80b70b9c50580ad136229fc1d3805a80bb0014151818f020601245058365008200040018315077a016c02e89c70da21fb478187ef0c021b04150829d0f12004e38d8353225e004c251814711e101760018041031e001415183bd00b6012450580010fda18043758e59131a08a448f8297050a21c444781a700ba39b436780fb004626c422a8e2a80bb08a415183bd00b6040c10587890e360d4c16e912f0946003a02dc74f1dee1d1c05582670ad50016024818f0082197c00086b71cb2016c06e869b000a2c94148806500ba14fc42881370f7601ac27b8adb006501ae592807080bb0d9402e806a80cb016c0c780490002010432f836500ba01ac34d80dd1cb20a14032800080d72b6c50940058082197c1b2805d0d361adc06e8e59062a2a0c509892f050a098c14888a310ae2d8c00289cf00ca2144728835d04ba01ac1dc80990bea0ca416581fd055d026629f892f0d6e143c0478a9f08a6164434b8573013226e2047c329059609c2035c53f010217e409884b10b7d001634d8e590d6e03740208a83125e0a4c43c8291050a14fc32f822900ca214409b81bd000a078c04a830f137202bc07d8bc9140901963a786c70bf2145a02ec69b0d6e037472c8751157a41cc7fa87ed031a244c142826305260a44451832910c62d8c43c8c070f1a0804154805d0a8a0fac0f187b70cb20c2c18784b10faa33aa02dc0010092063c1b2810300ca) (q (ReplayFast.packedGroup 6 0x248c0f7907719522da40ce88051de6092200ac00300260d9c000802d002900d6001911706ce26f472c86d1121611cc2c48031931a01fa016c351036a2c440d884a11fc63fac10e84c100de2afa00ec2f30d81004e0098001008200140018031146e26e4509807d1cb227d444c800d13c643fc50282e701d232bc0508a130b22364c466801d124a00b406140318026001400080410062396c342836300b214e423c85f7010e2ba405f81548063000402080351cb600c423c803d180e012c03b403d800208a402086dd006a396c018803d0752396423c89d5134a33cc4c68bb700ae174414e80aa807b0ea472c807d08f230740ab89e5134e279c8538ef318ea026c3678f03195e29e4042832903ea224c1428c8904161342018c0010082396c01a822908e60d8c23c8e59017e3cc44c6886d00463bfc71589a5006226aa01ac00100821b74001892303de28344d9807d13de22644ee82e701d20a9c04d8255195e023453c81f519121fb42ff8236802700040028041004a00ec11480030d0a004c51b892f140a278c50986cf05ce1634654807d1cb227d4056853f01ba04343458071050a018413188b9118a218c04083291962388c64880eb0f1204d43ea8e330b79004e00080050082009401d8035002600ce23c800b01ba27541fd853f1cb21a6c0198449050a0c0a009c03500020104012803b045201f423c80ad13ca1b3c009403b842e43cc11f8d2f14ad00d60008685000607bc50680530006010403e80ad13dd001600280090b6205340004005800a00f40278035007601b4005c2e719523964592800a81473994230861315c901b661589a4800b0004020803d00560e0c01a8479099e013c32f855d00fa396400289b9140a278c4fa80d5130a305c1738cab017e3cc41c2886d052205fc04888770226078c06f81b70372160c1908467074e036c1be4005870601f423c80010082000c03b852300da0a9c6038cab017e0014436830306521fb45cc871b0146081406240a3934e02444f2409f808e020c14280978e4614743eb84d30441020e18183291a3a1fb2036c0bf00d901de1c18e5908f208a403b86cf13a626a405882e7195e02fc798886d00463bfc08c4077845202fc4c6806d054e301c002406d931a21b477f88d500fa269406a81130116028c0c58aef0c05004e00989d0807b0004020880100da013c01a803d125e28144f182e701ba32a403e8e5900c20a5c46288690a7217542c985530aaa102c67584f908f500f600180010082200403b836701ba3fd472c869b164a00f4005cc07054e002a01ec69b164a396414b886900c223144e985930a7217547a3803d0aa901de2cf86dd01de020c04b83e100ed02662cf80ef079101de7a3838518e2079403b4093817e024a04bc5d5131a03747fa87db07160e4448582850127301c1538328810707241ad859f13a614e42ea85930aaa1f5c064871b016e295c0f3406d800200d4036807d13ea01744f1406d806a000c000802b0082167c1808467062e332423482fb00da148c592829d01fa037c02783670106024c02e82a714f227944de80bf06060ca43f683a51a3a08bc3c74093860211a44e8913b0cfa0302041c02b030e01742c989d280db0d6c36e82d70421013e01a800313ba28dc041804f185626ca027c003006a277451b808300020104027880100d9020e00182e712460004020855d0056133c03e89ff13de01744d985990202086406a898d070a0e441d383b3076a305c04b8297050a21c419480911dfe2bfc4e481130dba01a406f8583088a024c04140978bba031a049c923052e21c477f81190902156c0b98a56810707442cc865f0906107c205842b0d06025438d81bf0fae152401740698dba125c60c8dfd07ae071480a405d8b3e0c0418b846708d203f466482fb07c209a489d837b03a2266201ac0010082018c02e8035185601a2035c5fd00a901a647f89b900fa3fd429c85d501ba1f6c1c98391003e018414b8383118a21a47a1803d8aa633ac17f8068806b0004020806300ba00d4015807d00d60e0c6e88083131a02fc4368091007a26f2048c0d50266132a045c86d1dfe1fb43f8811303120c0a041c03d13c901ae031803d134d018e01a871e80bb00040208035000645247b589b3185600f61de803c80b704ec3428473038e38a45b440559bc61fc200fce0d1abe007a026c001000614fc0d4404b854e01267818043817e0ca2018cc070589007e23086db171e08942c14013854e0954655800480173fd406e81d8800b396405f8f3106060152000c00102a200140058139003e004c541831f02c207fc0794013803e000400581390006054c0a8800502b2010435b81630356052c3f687ef031a010c0b08031027641cc781801280870d2417381ff0666113453c80e10b6d00c6000814b0006054c0a8800502b20d240d587ef0d6e1fb40c6801f06ca002c09c80410cbe0c540188df90d82397c3c682a9046a134414180630b2e0f3a018c14b03561fbc1d3803c803f0004005813900060544002815902ce2b7409d8a83028a0582005c0030002054c0a8800502b20d2435b803106ca002c09d8591003e040c40b8a830a7e047407a816103261eec11c80e90d1a318a00fc001000a0564005813b0b2200c4001815302a20d2402086b702c606ac0a5813f0fda41cc781818d0026) (ReplayFast.packedGroup 6 0x1639e82dc800300145708000800b0004002800700110016002814b0006054c000800b02720d9c006813b1e06005c0b082a7180e0ca44428183032a0044009801c802304ec5b48f03054e301c18e88bb0d0a05247148b830021007636882e705ea226c00e805f05323c2421583950f22122c1188a64803b1b4417a88a102c60a142f082cd03b6428419381cd08fe1e42008c6d102760b9c17a8f03054e301c18e88bb0652226c16781630d0a11cc02d801d00be0a6426683950f0e1e4453287eb002100761f982cd0509005e001800502a6052c0058139001a04ec781836702ce00040208163062a0ef40c18195009a1124016815902ea061406a84d30ba22f6c00b8149169a10840ae8114802f107c368865f08e61b6c00b87591cbe1fbc3c482a90e3634d411a401786521b0445787f10fde10cc2f9874f080a33042c7400d800600140a9800b0272052c0b1800d02c20b9c1538c07002e3fd429c801d02b2065c2cb8acb03b607541e7840b004d0076001800502a6002c09c814b001a058460382a70da2005c7fa83290a720d9c0b380010082058c0da859f1002052467385930d5e0f3c14282cd03b6038c56681cd046a1464064847f03ea04843a18e710e01005e002800302a6002c09c814b001a058460382a70da20d9c0b38001005601740a4903f02b2065c023898503b6020c0ad889b072900360008003000a002c09c814b02ce010403183bd02b2007c0a48599008e132c06181a501be316c19a821f103200e4233803719ed002e0008041000a052c00181530d0a08a472d816105ce002c09d8183147e067465d8c0706520214442887f024e04bc0068025015a0524009cf4d07de1abc092400d832e03cc0df820880170014000800302a6052c0208e5b02c20b9c0b180a302920a9c603859300163fd41e786af06520a140068159032e0a0478a400d8dba367c04c400b800a000402080a30292164c00181530296396c0b086cf180e0a9c2ae82e70dba1b9c1d3817700ba05640cb8f1503a20e14034874f0fda171457f8b9909fa26842414005800a002400080078b6222640e1803b0081001600280030002010432f80130016001c51b89b9125e284c4e7859100fa27d472c8d93217e30ac05f8e9b01aa263479885d110da24740308091034e22d450281130866003406f84051a120ef462d85f30b1d001e0058013000a005c003836300b214e403c8ae9009a00c2003c017000a004c005800306ce0ea434d8dd1003a043406e8e5900660a1402689ab138227dc023806b000d007650689b3019a14fc2fb811d01ae2ba400e401780020014009800b006a010432f800306c637440148e590046005c01080319e0639641b18dd108e6024c029402f980e010a00bc3630006374402089ab13aa270407c82e7054e301c6558049017e035460b8f310db60ca4045841b002e1c6c5cc4023800600a472c83631ba20d9c00080410cbe0c5401e80230043148c15c802f00622f846e885370dd6015c22482630eb20bcc72f80670fde00842f9851905521c6c11d80c108fe06bc380863c805f268c4df8c03005e3a6c375898d0f6e10345eb81bf0129008e72c83631ba211cc36d820d009e00fc36889a3017e1bac43680231dfe38aa01fc473007e012a027c3931202303a025cf0300961d64044404b877a0c5436083290fde0a143a784c706320a34007403f82f6180459a9006807b0d8c0018dd106ce26ac05f80d5131a21b40458eff0176044c3f7818b060500a61b180031ba20004020865f141a26cc4e49077007a2f6474d80d50dd6034c4ee85d1077a00a402b828500c20bcc43688b50be63bfc08980df18b6024421984050b1d00a61c88028806b000c8468035007d01261d48e591ba226ac4ea89f713820b9c7608c071956027a01fc3a91ba2000c1b39117211a26f44d389e51cb23c0c023803f012e001c142839301a21f6c0ae807a800f0c0c19487ef1cbe001a01fc60100a900562fb80650fd9002e00a80050006002c51b892f142614fc03e80dd1cb21a6c0308297118a21a42c485d51e863d1c8508ceb05fe102c25885f508f5002e00a8013000a012401f803308e63964592800b00a500fe0248003002600540da800500020d4472c803f1622128462583851fd61f6438d8b20807f000c34d8367211a242c01a803f0bee0bcc0384049802a004c0028003141a45242fb804b06a216cc5884015836a004c00080050006005451b892f1426273c368807d13ea00b44f182e71956013c502858d1b26012446680bf049e0ca446a8e23192207ec30280a6809f000c51b8013139e1b4465582e71cb201f44fa8005142624bc23980bf049e01241948cb1011d01260028a130b12364c0018a370026273c368800109de24942a083e101be1c6c06084df06610056009800500060d9c00a804f00da3964592806f054e301c655809d009201c6001908d20ea015a037c0030a462c9472c8367000201044ea83fb13a627444dd8cf3119a112405f898d0606098c3f78021074e1c6c1a980c106e2051c145406d809e0054009800508e639645928053054e301c03680498092000c60382a701f21b9c05f83a706060e9419487ed0f0e13bc2f9871b06e2430c03984b301c901b600180352119014e4ea89bb01521b44018404f802a0014001804b93ba00f61738003141a))) (q (q (ReplayFast.packedGroup 3 0x6cc022900c80231cec251835306dd002e239800100060bf405e800903c205c415e82b50ea205e41a0815f00220d842dc800b00260c244c687ef076a38dc05f8f03011d004e7f5800f04ce187a005c4c100150046002856b00163fac03a800d82823ed4055400b8e760a52004c00100060bf415a8179000e0034005800902be0c247b58050801b000c00082fd056a001c0bc800b00120c240008003017a0bf415a875107aa17cc2cd86250afa15e413780b908b209b4639810507a205a400c400b801600341c08502801b002c1cb8cbe8017133c109400982be02f41a080090bf617f40174009965602f2003c0010235) (ReplayFast.packedGroup 2 0x2db2003c041000a001c0078feb00120d4c00d4009801e3fac39e8cfd0ad60032002c003000202f417e82b500120af48398001000602f400481e102e20ad40bc800b057a0b7c17e844f0d721d440028361001e004c18481ff0d2d003e2608010800b0bf415e8b2b0be602b400282b90ad6004400780750612)) (q (ReplayFast.packedGroup 1 0x57c05e834100120c2460387ed0bf617f4021400981460022005c001017a000c00382fd0682057c03285fd017e0c0a004c15f0baa14e403182b70706) (ReplayFast.packedGroup 0 0x2b6c00080bd02be001c00180150579000e00080070082001400182fd0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2297677 : (runProg 6 (evenMask 217) (s2297677,get4 s2297677 0) p2297677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h42 h58 h59 h61 h64 h96 h112 h117 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u32 := (R u96 Z1587 96)
  have u106 := (R u42 Z2117 42)
  have u48 := (R u112 Z2435 112)
  have u53 := (R u117 Z2700 117)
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2297677 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3260 u123 123) u125 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z911,Z4110,Z911,Z911⟩,(R u96 Z1638 96),Z2401⟩,⟨⟨(R u7 Z296 7),Z3506,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1074 6),Z1815,(R u122 Z2587 122)⟩,⟨⟨Z512,Z3904,Z512,Z512⟩,(R u26 Z1277 26),(R u7 Z1978 7),Z2695⟩,⟨⟨(R u7 Z695 7),Z3992,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1479 u89 89) u125 125),(R Z2221 u123 123),Z2857⟩⟩,⟨⟨⟨Z35,(R u112 Z3307 112),Z35,Z35⟩,⟨Z945,Z4147,Z945,Z945⟩,(R u42 Z1695 42),Z2424⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3606,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1118 7),Z1844,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z575,Z3928,Z575,Z575⟩,(R (R Z1344 u59 59) u155 155),(R Z2035 u48 48),Z2766⟩,⟨⟨(R u71 Z732 71),Z4014,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1522 96),Z2257,Z2896⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3359,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z983,(R Z1744 u106 106),(R u112 Z2476 112)⟩,⟨⟨(R u65 Z396 65),Z3663,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1155 71),(R u117 Z1892 117),Z2657⟩,⟨⟨Z616,Z3946,Z616,Z616⟩,Z1384,(R u57 Z2078 57),(R u117 Z2788 117)⟩,⟨⟨(R u1 Z806 1),Z4038,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1563 96),Z2304,(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3427,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u117 Z1034 117),Z1780,Z2547⟩,⟨⟨Z477,Z3810,Z477,Z477⟩,(R u96 Z1204 96),(R u70 Z1944 70),Z2679⟩,⟨⟨(R u6 Z651 6),Z3972,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1421,Z2177,(R u117 Z2833 117)⟩,⟨⟨(R u26 Z863 26),Z4075,(R u26 Z863 26),(R u26 Z863 26)⟩,(R u96 Z1615 96),(R Z2353 u48 48),(R u122 Z3201 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u112 Z3293 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z921,Z4125,Z921,Z921⟩,(R u1 Z1647 1),(R u112 Z2410 112)⟩,⟨⟨(R u71 Z302 71),Z3522,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1089 70),(R Z1824 u164 164),Z2601⟩,⟨⟨Z521,Z3910,Z521,Z521⟩,(R u26 Z1286 26),(R u71 Z1994 71),Z2699⟩,⟨⟨(R u7 Z703 7),Z3998,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u26 Z1487 26),(R u42 Z2226 42),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3317,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z951,Z4152,Z951,Z951⟩,(R u42 Z1701 42),(R u112 Z2462 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3611,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1127 7),Z1849,(R Z2645 u123 123)⟩,⟨⟨Z579,Z3934,Z579,Z579⟩,(R (R Z1348 u59 59) u155 155),Z2043,Z2771⟩,⟨⟨(R u112 Z769 112),Z4020,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1545,(R u112 Z2267 112),Z2906⟩⟩,⟨⟨⟨Z162,Z3376,Z162,Z162⟩,Z996,Z1749,(R u112 Z2483 112)⟩,⟨⟨Z421,Z3690,Z421,Z421⟩,Z1167,(R u6 Z1912 6),Z2661⟩,⟨⟨Z625,Z3952,Z625,Z625⟩,(R u26 Z1391 26),(R u42 Z2122 42),Z2793⟩,⟨⟨(R u65 Z821 65),Z4044,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1567 96),(R (R Z2325 u105 105) u125 125),(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3446,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1041,Z1789,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z484,Z3825,Z484,Z484⟩,(R u57 (R u26 Z1223 26) 57),(R u70 Z1950 70),Z2683⟩,⟨⟨(R u70 Z667 70),Z3976,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1450 u61 61) u157 157),Z2188,Z2837⟩,⟨⟨Z878,Z4081,Z878,Z878⟩,(R u96 Z1619 96),Z2363,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u96 Z3297 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,Z4130,Z928,Z928⟩,(R u1 Z1656 1),(R u112 Z2414 112)⟩,⟨⟨(R u71 Z310 71),Z3547,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1097 70),Z1830,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z537,Z3916,Z537,Z537⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),(R u71 Z2002 71),(R u117 Z2742 117)⟩,⟨⟨(R u71 Z717 71),Z4004,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u26 Z1499 26),Z2233,(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3321,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z963,Z4157,Z963,Z963⟩,(R u42 Z1710 42),(R u112 Z2466 112)⟩,⟨⟨(R u1 Z373 1),Z3635,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1139 71),(R (R Z1875 u5 5) u53 53),Z2649⟩,⟨⟨Z593,Z3938,Z593,Z593⟩,(R (R Z1372 u89 89) u123 123),(R u112 Z2051 112),(R u117 Z2780 117)⟩,⟨⟨(R u96 Z777 96),Z4026,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1550,Z2276,Z2910⟩⟩,⟨⟨⟨Z188,Z3384,Z188,Z188⟩,Z1001,Z1760,(R u112 Z2487 112)⟩,⟨⟨(R u26 Z433 26),Z3749,(R u26 Z433 26),(R u26 Z433 26)⟩,(R Z1187 u32 32),(R u6 Z1921 6),Z2665⟩,⟨⟨(R Z632 u69 69),Z3960,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u96 Z1407 96),(R u42 Z2135 42),Z2811⟩,⟨⟨Z845,Z4063,Z845,Z845⟩,Z1572,Z2329,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3472,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1051 u69 69),Z1798,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z496,Z3896,Z496,Z496⟩,(R u57 Z1231 57),(R u7 Z1965 7),Z2687⟩,⟨⟨(R u70 Z674 70),Z3980,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1454 u61 61) u157 157),(R (R Z2195 u59 59) u171 171),Z2841⟩,⟨⟨(R Z896 u90 90),Z4087,(R Z896 u90 90),(R Z896 u90 90)⟩,(R u96 Z1624 96),(R Z2380 u106 106),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u96 Z3303 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z4136,Z935,Z935⟩,(R u65 Z1673 65),Z2419⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3598,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1103 70),Z1835,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R Z553 u140 140),Z3922,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1328,Z2011,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u71 Z726 71),Z4010,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1510 96),Z2243,Z2890⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3328,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z975 u148 148),Z4165,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1731,(R u112 Z2471 112)⟩,⟨⟨(R u1 Z382 1),Z3644,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1148 71),(R u117 Z1884 117),Z2653⟩,⟨⟨Z609,Z3942,Z609,Z609⟩,(R u26 Z1377 26),(R u57 (R u42 Z2070 42) 57),(R u117 Z2784 117)⟩,⟨⟨(R u1 Z795 1),Z4031,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1557 u32 32),(R (R Z2297 u61 61) u173 173),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3390,(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R Z1027 u5 5) u53 53),Z1774,(R u57 Z2502 57)⟩,⟨⟨Z448,Z3756,Z448,Z448⟩,Z1196,(R u70 Z1935 70),Z2675⟩,⟨⟨(R u6 Z642 6),Z3966,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1411,(R (R (R u42 Z2142 42) u58 58) u170 170),Z2815⟩,⟨⟨(R u26 Z854 26),Z4070,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1578,Z2337,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3495,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1067 6),Z1803,(R u122 Z2582 122)⟩,⟨⟨Z504,Z3900,Z504,Z504⟩,(R u26 Z1270 26),(R u7 Z1973 7),Z2691⟩,⟨⟨Z682,Z3986,Z682,Z682⟩,Z1468,(R (R Z2217 u105 105) u123 123),(R u117 Z2846 117)⟩,⟨⟨Z902,Z4104,Z902,Z902⟩,(R u96 Z1634 96),Z2395,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3261 u125 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z913,Z4111,Z913,Z913⟩,(R u96 Z1639 96),(R Z2404 u48 48)⟩,⟨⟨(R u7 Z297 7),Z3517,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1076 6),(R Z1820 u164 164),(R Z2590 u113 113)⟩,⟨⟨Z513,Z3905,Z513,Z513⟩,(R u26 Z1280 26),(R u71 Z1988 71),Z2696⟩,⟨⟨(R u7 Z697 7),Z3995,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2222 u105 105) u123 123),Z2859⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u96 Z3308 96),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z947,Z4149,Z947,Z947⟩,Z1696,Z2425⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3608,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1120 7),Z1846,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z576,Z3931,Z576,Z576⟩,(R (R Z1345 u59 59) u155 155),Z2038,Z2767⟩,⟨⟨Z735,Z4015,Z735,Z735⟩,(R u96 Z1523 96),Z2258,Z2901⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3372,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z984,(R Z1745 u106 106),(R u112 Z2478 112)⟩,⟨⟨(R u65 Z399 65),Z3665,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1156 71),(R u117 Z1895 117),Z2658⟩,⟨⟨Z618,Z3949,Z618,Z618⟩,Z1385,(R u57 Z2080 57),Z2790⟩,⟨⟨(R u1 Z808 1),Z4039,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1564 96),Z2311,(R u122 (R (R Z2998 u90 90) u106 106) 122)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3441,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1035,Z1783,Z2548⟩,⟨⟨Z478,Z3816,Z478,Z478⟩,(R u96 Z1207 96),(R u70 Z1946 70),Z2680⟩,⟨⟨(R u6 Z653 6),Z3973,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1425 u90 90),Z2179,(R u117 Z2834 117)⟩,⟨⟨Z868,Z4076,Z868,Z868⟩,(R u96 Z1616 96),(R u112 Z2357 112),(R u122 Z3203 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 Z3294 96),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z924,Z4126,Z924,Z924⟩,(R u1 Z1649 1),(R u112 Z2411 112)⟩,⟨⟨(R u71 Z303 71),Z3524,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1091 70),(R Z1825 u164 164),Z2606⟩,⟨⟨Z522,Z3911,Z522,Z522⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),(R u71 Z1997 71),(R u117 Z2729 117)⟩,⟨⟨(R u7 Z704 7),Z4001,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u26 Z1488 26),(R u42 Z2227 42),(R Z2882 u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3318,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z952,Z4154,Z952,Z952⟩,(R u42 Z1704 42),(R u112 Z2463 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3613,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1129 7),Z1850,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z580,Z3935,Z580,Z580⟩,Z1365,(R u112 Z2045 112),(R Z2776 u53 53)⟩,⟨⟨(R u96 Z771 96),Z4022,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1546,(R u112 Z2268 112),Z2907⟩⟩,⟨⟨⟨Z163,Z3378,Z163,Z163⟩,Z998,Z1751,(R u112 Z2484 112)⟩,⟨⟨(R u26 Z424 26),Z3696,(R u26 Z424 26),(R u26 Z424 26)⟩,Z1170,(R u6 Z1915 6),Z2662⟩,⟨⟨(R Z627 u69 69),Z3955,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1395,(R u42 Z2124 42),Z2794⟩,⟨⟨(R u65 Z824 65),Z4045,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1569 96),(R Z2326 u125 125),(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3469,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u117 Z1043 117),Z1794,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z490,Z3854,Z490,Z490⟩,(R u57 (R u26 Z1225 26) 57),(R u70 Z1951 70),Z2684⟩,⟨⟨(R u70 Z668 70),Z3977,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1451 u61 61) u157 157),(R (R Z2191 u59 59) u171 171),Z2838⟩,⟨⟨Z884,Z4083,Z884,Z884⟩,(R u96 Z1620 96),Z2365,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u112 Z3298 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,Z4131,Z929,Z929⟩,(R u1 Z1659 1),(R u112 Z2415 112)⟩,⟨⟨(R u71 Z311 71),Z3550,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1099 70),Z1831,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R Z550 u140 140),Z3919,(R Z550 u140 140),(R Z550 u140 140)⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),(R u71 Z2003 71),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u71 Z720 71),Z4007,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u26 Z1500 26),(R u42 Z2237 42),Z2887⟩⟩,⟨⟨⟨Z88,Z3323,Z88,Z88⟩,⟨(R Z972 u148 148),Z4162,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1716,(R u112 Z2467 112)⟩,⟨⟨(R u1 Z376 1),Z3637,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1142 71),(R (R Z1876 u5 5) u53 53),Z2650⟩,⟨⟨Z599,Z3939,Z599,Z599⟩,(R Z1373 u123 123),(R u112 Z2054 112),(R u117 Z2781 117)⟩,⟨⟨(R u112 (R u96 Z781 96) 112),Z4028,(R u112 (R u96 Z781 96) 112),(R u112 (R u96 Z781 96) 112)⟩,Z1552,Z2280,Z2911⟩⟩,⟨⟨⟨Z189,Z3385,Z189,Z189⟩,Z1002,Z1763,(R u57 Z2490 57)⟩,⟨⟨(R u42 Z434 42),Z3750,(R u42 Z434 42),(R u42 Z434 42)⟩,(R Z1189 u32 32),(R u6 Z1923 6),Z2666⟩,⟨⟨Z633,Z3961,Z633,Z633⟩,(R u96 Z1408 96),(R (R (R u42 Z2138 42) u58 58) u170 170),Z2812⟩,⟨⟨Z846,Z4065,Z846,Z846⟩,Z1573,(R u42 Z2334 42),Z3158⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3475,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1057,Z1799,(R u122 Z2578 122)⟩,⟨⟨Z500,Z3897,Z500,Z500⟩,(R u57 Z1232 57),(R u7 Z1967 7),Z2688⟩,⟨⟨(R u70 Z676 70),Z3981,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1456,(R (R Z2196 u59 59) u171 171),(R u117 Z2843 117)⟩,⟨⟨(R Z897 u90 90),Z4088,(R Z897 u90 90),(R Z897 u90 90)⟩,(R u96 Z1626 96),Z2382,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u112 Z3304 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z937,Z4137,Z937,Z937⟩,(R u65 Z1679 65),Z2420⟩,⟨⟨Z315,Z3599,Z315,Z315⟩,Z1105,Z1837,Z2627⟩,⟨⟨Z556,Z3925,Z556,Z556⟩,Z1334,Z2017,Z2753⟩,⟨⟨(R u71 Z727 71),Z4011,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1511 96),(R u112 Z2254 112),Z2891⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3351,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z976 u148 148),Z4166,(R Z976 u148 148),(R Z976 u148 148)⟩,(R Z1741 u106 106),(R u112 Z2472 112)⟩,⟨⟨(R u1 Z383 1),Z3645,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1150 71),(R u117 Z1886 117),Z2654⟩,⟨⟨Z610,Z3943,Z610,Z610⟩,(R u26 Z1378 26),(R u57 (R u42 Z2072 42) 57),(R u117 Z2785 117)⟩,⟨⟨(R u1 Z798 1),Z4033,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1558 u32 32),(R (R Z2299 u61 61) u173 173),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3422,(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R Z1028 u5 5) u53 53),Z1775,(R u57 Z2503 57)⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3757,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,(R u96 Z1198 96),(R u70 Z1938 70),Z2676⟩,⟨⟨(R u6 Z647 6),Z3967,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1418 96),(R (R (R u42 Z2143 42) u58 58) u170 170),Z2823⟩,⟨⟨(R u26 Z856 26),Z4071,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1579,Z2339,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3500,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1069 6),Z1804,(R u122 Z2584 122)⟩,⟨⟨Z506,Z3901,Z506,Z506⟩,(R u26 Z1272 26),(R u7 Z1974 7),Z2692⟩,⟨⟨Z686,Z3987,Z686,Z686⟩,(R (R Z1476 u89 89) u125 125),(R Z2218 u105 105),(R u117 Z2847 117)⟩,⟨⟨Z903,Z4106,Z903,Z903⟩,(R u96 Z1635 96),Z2396,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3263 u123 123) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z916,Z4112,Z916,Z916⟩,Z1640,(R Z2406 u48 48)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3519,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1077 6),(R Z1822 u164 164),Z2594⟩,⟨⟨Z516,Z3906,Z516,Z516⟩,(R u26 Z1281 26),(R u71 Z1991 71),Z2697⟩,⟨⟨(R u7 Z700 7),Z3996,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1481,Z2223,Z2863⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u112 (R u96 Z3309 96) 112),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z949,Z4150,Z949,Z949⟩,(R u42 Z1698 42),Z2427⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3609,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1124 7),Z1847,(R Z2643 u113 113)⟩,⟨⟨Z577,Z3932,Z577,Z577⟩,(R (R Z1346 u59 59) u155 155),(R u112 Z2039 112),Z2768⟩,⟨⟨Z739,Z4017,Z739,Z739⟩,(R Z1532 u90 90),Z2259,Z2902⟩⟩,⟨⟨⟨Z141,Z3373,Z141,Z141⟩,Z986,Z1746,(R u112 Z2479 112)⟩,⟨⟨(R u65 Z405 65),Z3670,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1158,(R Z1900 u69 69),Z2659⟩,⟨⟨Z619,Z3950,Z619,Z619⟩,(R u26 Z1389 26),(R u57 Z2081 57),Z2791⟩,⟨⟨(R u1 Z811 1),Z4041,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1565 96),Z2317,Z3052⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3443,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u117 Z1037 117),Z1784,Z2551⟩,⟨⟨Z480,Z3817,Z480,Z480⟩,Z1212,(R u70 Z1947 70),Z2681⟩,⟨⟨(R u70 Z661 70),Z3974,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1428,Z2183,(R u117 Z2835 117)⟩,⟨⟨Z872,Z4078,Z872,Z872⟩,(R u96 Z1617 96),(R u112 Z2358 112),Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3295,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z925,Z4128,Z925,Z925⟩,(R u1 Z1650 1),(R u112 Z2412 112)⟩,⟨⟨(R u71 Z308 71),Z3545,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1093 70),Z1826,Z2610⟩,⟨⟨Z526,Z3912,Z526,Z526⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),(R u71 Z1999 71),(R u117 Z2730 117)⟩,⟨⟨(R u7 Z706 7),Z4002,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1490,Z2231,(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3319,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z954,Z4155,Z954,Z954⟩,Z1705,(R u112 Z2464 112)⟩,⟨⟨Z368,Z3632,Z368,Z368⟩,(R u7 Z1130 7),Z1851,Z2647⟩,⟨⟨Z590,Z3936,Z590,Z590⟩,(R (R Z1370 u89 89) u123 123),(R u112 Z2048 112),(R Z2777 u53 53)⟩,⟨⟨(R u112 Z772 112),Z4023,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1547,Z2269,Z2908⟩⟩,⟨⟨⟨Z164,Z3380,Z164,Z164⟩,Z999,Z1752,(R u112 Z2485 112)⟩,⟨⟨(R u42 Z425 42),Z3743,(R u42 Z425 42),(R u42 Z425 42)⟩,Z1176,(R u6 Z1918 6),Z2663⟩,⟨⟨(R Z628 u69 69),Z3956,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1400 u32 32),(R u42 Z2126 42),Z2805⟩,⟨⟨(R u65 Z830 65),Z4046,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1570 96),(R (R Z2327 u105 105) u125 125),(R u122 Z3094 122)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3470,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u117 Z1045 117),Z1795,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z493,Z3866,Z493,Z493⟩,(R u57 (R u26 Z1226 26) 57),Z1952,Z2685⟩,⟨⟨(R u70 Z670 70),Z3978,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1452 u61 61) u157 157),(R (R Z2193 u59 59) u171 171),Z2839⟩,⟨⟨(R Z892 u90 90),Z4084,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u96 Z1621 96),(R u112 Z2369 112),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u96 Z3299 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z931,Z4133,Z931,Z931⟩,(R Z1661 u161 161),(R u112 Z2416 112)⟩,⟨⟨(R u71 Z312 71),Z3583,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1100 70),Z1832,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R Z551 u140 140),Z3920,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1322,(R u71 Z2004 71),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u71 Z721 71),Z4008,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1505 u32 32),(R u42 Z2238 42),Z2888⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3325,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z973 u148 148),Z4163,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1722,(R u112 Z2468 112)⟩,⟨⟨(R u1 Z377 1),Z3641,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1144 71),Z1879,Z2651⟩,⟨⟨(R Z601 u5 5),Z3940,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1374 u89 89) u123 123),Z2060,(R u117 Z2782 117)⟩,⟨⟨(R u112 (R u96 Z784 96) 112),Z4029,(R u112 (R u96 Z784 96) 112),(R u112 (R u96 Z784 96) 112)⟩,Z1553,Z2283,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z190,Z3386,Z190,Z190⟩,Z1003,Z1768,(R u57 Z2496 57)⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3752,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,(R u96 Z1191 96),(R u6 Z1924 6),Z2667⟩,⟨⟨(R u6 Z638 6),Z3962,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1409,(R (R (R u42 Z2140 42) u58 58) u170 170),Z2813⟩,⟨⟨(R u26 Z847 26),Z4067,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1575,(R u42 Z2335 42),Z3178⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3488,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1063 6),Z1800,Z2579⟩,⟨⟨Z501,Z3898,Z501,Z501⟩,(R u57 Z1234 57),(R u7 Z1968 7),Z2689⟩,⟨⟨(R u70 Z677 70),Z3982,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1457,Z2201,(R u117 Z2844 117)⟩,⟨⟨Z898,Z4089,Z898,Z898⟩,(R u96 Z1627 96),Z2393,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u96 Z3305 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z939,Z4138,Z939,Z939⟩,(R (R Z1687 u105 105) u113 113),Z2421⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3602,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1110,Z1839,Z2630⟩,⟨⟨Z560,Z3926,Z560,Z560⟩,Z1336,Z2023,Z2764⟩,⟨⟨(R u71 Z729 71),Z4012,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1516,(R u112 Z2255 112),Z2893⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3352,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z977 u148 148),Z4167,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1742,(R u112 Z2473 112)⟩,⟨⟨(R u1 Z386 1),Z3651,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1152 71),Z1889,Z2655⟩,⟨⟨Z612,Z3944,Z612,Z612⟩,(R u26 Z1379 26),(R u57 (R u42 Z2074 42) 57),(R u117 Z2786 117)⟩,⟨⟨(R u1 Z800 1),Z4034,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u96 Z1561 96),(R (R Z2301 u61 61) u173 173),(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3424,(R u6 Z260 6),(R u6 Z260 6)⟩,(R (R Z1029 u5 5) u53 53),Z1777,(R Z2511 u53 53)⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3767,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,(R u96 Z1200 96),(R u70 Z1940 70),Z2677⟩,⟨⟨(R u6 Z648 6),Z3968,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u96 Z1419 96),Z2170,Z2824⟩,⟨⟨Z858,Z4073,Z858,Z858⟩,Z1586,(R u42 Z2346 42),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3501,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u6 Z1071 6),Z1806,(R u122 Z2585 122)⟩,⟨⟨Z507,Z3902,Z507,Z507⟩,(R u26 Z1274 26),(R u7 Z1976 7),Z2693⟩,⟨⟨(R u7 Z691 7),Z3988,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2219 u105 105) u123 123),Z2849⟩,⟨⟨Z905,Z4107,Z905,Z905⟩,(R u96 Z1636 96),Z2398,(R (R Z3258 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3292,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z919,Z4123,Z919,Z919⟩,(R u1 Z1644 1),(R u112 Z2409 112)⟩,⟨⟨(R u71 Z301 71),Z3521,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1086 70),(R Z1823 u164 164),Z2598⟩,⟨⟨Z519,Z3909,Z519,Z519⟩,(R u26 Z1283 26),(R u71 Z1993 71),Z2698⟩,⟨⟨(R u7 Z701 7),Z3997,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u26 Z1486 26),(R u42 Z2225 42),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u112 (R u96 Z3310 96) 112),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z950,Z4151,Z950,Z950⟩,Z1699,Z2434⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3610,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1126 7),Z1848,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z578,Z3933,Z578,Z578⟩,(R (R Z1347 u59 59) u155 155),(R u112 Z2042 112),Z2770⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z4018,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,Z1534,(R u112 Z2266 112),Z2904⟩⟩,⟨⟨⟨Z161,Z3375,Z161,Z161⟩,Z990,Z1748,(R u112 Z2482 112)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3689,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1163,Z1905,Z2660⟩,⟨⟨Z622,Z3951,Z622,Z622⟩,(R u26 Z1390 26),(R u57 Z2083 57),Z2792⟩,⟨⟨(R Z814 u145 145),Z4042,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u96 Z1566 96),(R (R Z2323 u105 105) u125 125),(R u122 Z3089 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3445,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u117 Z1039 117),Z1786,Z2560⟩,⟨⟨Z481,Z3823,Z481,Z481⟩,(R u57 (R u26 Z1220 26) 57),(R u70 Z1949 70),Z2682⟩,⟨⟨(R u70 Z664 70),Z3975,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1430,Z2185,(R u117 Z2836 117)⟩,⟨⟨Z875,Z4080,Z875,Z875⟩,(R u96 Z1618 96),(R u112 Z2359 112),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u112 Z3296 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z4129,Z926,Z926⟩,(R u1 Z1653 1),(R u112 Z2413 112)⟩,⟨⟨(R u71 Z309 71),Z3546,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1095 70),Z1828,Z2613⟩,⟨⟨Z527,Z3915,Z527,Z527⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R u71 Z2000 71),(R u117 Z2736 117)⟩,⟨⟨(R u71 Z714 71),Z4003,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1491,Z2232,(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3320,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z957,Z4156,Z957,Z957⟩,(R u42 Z1707 42),(R u112 Z2465 112)⟩,⟨⟨(R u1 Z370 1),Z3633,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1132 u151 151),Z1852,Z2648⟩,⟨⟨Z592,Z3937,Z592,Z592⟩,(R (R Z1371 u89 89) u123 123),Z2049,(R Z2778 u53 53)⟩,⟨⟨(R u112 (R u96 Z775 96) 112),Z4025,(R u112 (R u96 Z775 96) 112),(R u112 (R u96 Z775 96) 112)⟩,Z1549,(R Z2273 u106 106),Z2909⟩⟩,⟨⟨⟨Z187,Z3382,Z187,Z187⟩,Z1000,Z1754,(R u112 Z2486 112)⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3746,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,(R Z1184 u32 32),(R u6 Z1920 6),Z2664⟩,⟨⟨(R Z630 u69 69),Z3959,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u96 Z1406 96),(R u42 Z2130 42),Z2806⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4047,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1571,(R (R Z2328 u105 105) u125 125),Z3095⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3471,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u117 Z1048 117),Z1797,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z495,Z3868,Z495,Z495⟩,(R u57 Z1229 57),Z1958,Z2686⟩,⟨⟨(R u70 Z673 70),Z3979,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1453 u61 61) u157 157),(R (R Z2194 u59 59) u171 171),Z2840⟩,⟨⟨(R Z895 u90 90),Z4086,(R Z895 u90 90),(R Z895 u90 90)⟩,(R u96 Z1622 96),(R u112 Z2371 112),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u112 (R u96 Z3300 96) 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,Z4134,Z933,Z933⟩,(R u65 Z1670 65),(R u112 Z2418 112)⟩,⟨⟨(R u71 Z313 71),Z3585,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1102 70),Z1833,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R Z552 u140 140),Z3921,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1327,Z2005,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u71 Z723 71),Z4009,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1509 96),(R u42 Z2239 42),Z2889⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3327,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z974 u148 148),Z4164,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1725,(R u112 Z2470 112)⟩,⟨⟨(R u1 Z379 1),Z3642,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1146 71),(R u117 Z1881 117),Z2652⟩,⟨⟨(R Z602 u5 5),Z3941,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1375,(R u57 (R u42 Z2067 42) 57),(R u117 Z2783 117)⟩,⟨⟨Z792,Z4030,Z792,Z792⟩,(R Z1555 u32 32),Z2289,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3388,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1004,Z1769,(R u57 Z2497 57)⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3754,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,(R u96 Z1194 96),(R u6 Z1925 6),Z2674⟩,⟨⟨(R u6 Z641 6),Z3965,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1410,(R (R (R u42 Z2141 42) u58 58) u170 170),Z2814⟩,⟨⟨Z849,Z4068,Z849,Z849⟩,Z1576,(R u42 Z2336 42),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3491,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1065 6),Z1801,(R u122 Z2581 122)⟩,⟨⟨Z503,Z3899,Z503,Z503⟩,(R u57 Z1235 57),(R u7 Z1971 7),Z2690⟩,⟨⟨(R u70 Z679 70),Z3985,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1462,Z2214,(R u117 Z2845 117)⟩,⟨⟨Z900,Z4103,Z900,Z900⟩,(R u96 Z1628 96),Z2394,Z3245⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u112 (R u96 Z3306 96) 112),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z942,Z4139,Z942,Z942⟩,Z1693,Z2422⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3603,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1116 7),Z1842,Z2639⟩,⟨⟨Z574,Z3927,Z574,Z574⟩,Z1339,(R Z2033 u48 48),Z2765⟩,⟨⟨(R u71 Z730 71),Z4013,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1517,(R u112 Z2256 112),Z2895⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3353,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z979,(R Z1743 u106 106),(R u112 Z2474 112)⟩,⟨⟨(R Z391 u137 137),Z3661,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u71 Z1153 71),(R u117 Z1890 117),Z2656⟩,⟨⟨Z613,Z3945,Z613,Z613⟩,Z1383,(R u57 Z2076 57),(R u117 Z2787 117)⟩,⟨⟨(R u1 Z802 1),Z4036,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1562 96),(R (R Z2302 u61 61) u173 173),(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3425,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1032,Z1778,Z2541⟩,⟨⟨Z474,Z3769,Z474,Z474⟩,Z1202,(R u70 Z1941 70),Z2678⟩,⟨⟨(R u6 Z650 6),Z3971,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1420 96),Z2174,(R Z2829 u53 53)⟩,⟨⟨(R u26 Z860 26),Z4074,(R u26 Z860 26),(R u26 Z860 26)⟩,(R u96 Z1614 96),(R u42 Z2348 42),(R u122 Z3196 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3505,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1073 6),Z1812,Z2586⟩,⟨⟨Z510,Z3903,Z510,Z510⟩,(R u26 Z1275 26),(R u7 Z1977 7),Z2694⟩,⟨⟨(R u7 Z694 7),Z3991,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1478 u125 125),(R (R Z2220 u105 105) u123 123),Z2850⟩,⟨⟨Z907,Z4109,Z907,Z907⟩,(R u96 Z1637 96),Z2399,(R (R Z3259 u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2297677 ok2297677)
