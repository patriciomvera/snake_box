import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2475950 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260687) (lf 155653) (lf 155653)) (node (lf 99517413531813) (lf 126458199326806) (lf 99517413531813) (lf 99517413531813)) (lf 11732412989545260630046) (lf 69825364451415)) (node (node (lf 647185) (lf 3318163) (lf 647185) (lf 647185)) (lf 102816082665643) (lf 47833655337027) (lf 495453140528414790)) (node (node (lf 84023517438318590189256710) (lf 1572999) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751766697) (lf 1053962173398221003) (lf 7315742797)) (node (node (lf 14832345243) (lf 100066832859176) (lf 14832345243) (lf 14832345243)) (lf 101717107974313) (lf 6174687252) (lf 2072825))) (node (node (node (lf 1089541) (lf 3195173) (lf 1089541) (lf 1089541)) (node (lf 56628540137507) (lf 128658296356966) (lf 56628540137507) (lf 56628540137507)) (lf 140200551866527) (lf 17114587295)) (node (node (lf 1187857) (lf 1187845) (lf 1187857) (lf 1187857)) (lf 3288703013) (lf 127008023060679) (lf 57731273498697)) (node (node (lf 13745439023113) (lf 16912539772) (lf 13745439023113) (lf 13745439023113)) (lf 31339638579221) (lf 15906513101) (lf 139104127639725)) (node (node (lf 12819112095) (lf 117659824472116) (lf 12819112095) (lf 12819112095)) (lf 34638710399019) (lf 122060287959238) (lf 2072797))) (node (node (node (lf 1368199) (lf 3178809) (lf 1368199) (lf 1368199)) (lf 8486285992611741450374) (lf 5033730115) (lf 999920078052524192)) (node (node (lf 5570256915) (lf 13422862408) (lf 5570256915) (lf 5570256915)) (lf 8707709976289488486564) (lf 468414498119122952) (lf 66527500509225)) (node (node (lf 1269787) (lf 13422960712) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 14966989007) (lf 61030076833871)) (node (node (lf 12953329817) (lf 136351656640566) (lf 12953329817) (lf 12953329817)) (lf 1548349) (lf 423388948615282762) (lf 140203706269886))) (node (node (node (lf 368669) (lf 3162439) (lf 368669) (lf 368669)) (lf 128104447402121) (lf 6778560579) (lf 59930162274341)) (node (node (lf 86321931657363) (lf 17046741118) (lf 86321931657363) (lf 86321931657363)) (lf 16040468655) (lf 1663051) (lf 495455339820105802)) (node (node (lf 120409073901723) (lf 17046839422) (lf 120409073901723) (lf 120409073901723)) (lf 101167352037526) (lf 14027432137) (lf 1076488969238724782)) (node (node (lf 1351717) (lf 15302393956) (lf 1351717) (lf 1351717)) (lf 139100906021037) (lf 6241869853) (lf 3260675)))) (node (node (node (node (lf 548899) (lf 3162391) (lf 548899) (lf 548899)) (node (lf 8412490009117514285188) (lf 139652339056726) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691405487) (lf 69825364418639)) (node (node (lf 647215) (lf 3309933) (lf 647215) (lf 647215)) (lf 129205167038635) (lf 56630687899719) (lf 131407277777095)) (node (node (lf 118207768879251) (lf 14362402902) (lf 118207768879251) (lf 118207768879251)) (lf 3691421747) (lf 5436448837) (lf 8389501029)) (node (node (lf 8117414157133615939732) (lf 117659019165736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184567) (lf 1761367) (lf 2072757))) (node (node (node (lf 565253) (lf 3211559) (lf 565253) (lf 565253)) (node (lf 88859811120685952352403462) (lf 136355146301546) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9371810785588751483038) (lf 140202699612367)) (node (node (lf 663569) (lf 10201636888) (lf 663569) (lf 663569)) (lf 7315234853) (lf 127008023109831) (lf 7047274537)) (node (node (lf 252219172996677640) (lf 10201735192) (lf 252219172996677640) (lf 252219172996677640)) (lf 33538930286629) (lf 8707854109071898132676) (lf 1135037413930598572)) (node (node (lf 12819095703) (lf 128654940913716) (lf 12819095703) (lf 12819095703)) (lf 279256166205636650) (lf 122060220711062) (lf 16980484317))) (node (node (node (lf 79790579942186610048679940) (lf 3195197) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 26940786663461) (lf 6644359235) (lf 6778806307)) (node (node (lf 10403111059) (lf 14630821978) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 128107132035271) (lf 136904835915977)) (node (node (lf 50031738740763) (lf 14630920282) (lf 50031738740763) (lf 50031738740763)) (lf 34638307680279) (lf 16040714443) (lf 69826438291535)) (node (node (lf 2885984291) (lf 109963645616186) (lf 2885984291) (lf 2885984291)) (lf 68723570860077) (lf 122610379350219) (lf 17114800321))) (node (node (node (lf 1286289) (lf 3162443) (lf 1286289) (lf 1286289)) (lf 128104984289417) (lf 6778626117) (lf 486445941139210276)) (node (node (lf 702645114753925252) (lf 1187975) (lf 702645114753925252) (lf 702645114753925252)) (lf 12819226791) (lf 113813212455107) (lf 131407546245323)) (node (node (lf 1286173) (lf 102264782405656) (lf 1286173) (lf 1286173)) (lf 31339772813353) (lf 680003) (lf 7449976913)) (node (node (lf 29140078370853) (lf 16913006716) (lf 29140078370853) (lf 29140078370853)) (lf 7084401006900703232156) (lf 8389369885) (lf 3211529)))) (node (node (node (node (lf 1597573) (lf 3162395) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 136354072559706) (lf 1368103) (lf 1368103)) (lf 106115691372703) (lf 14967070935)) (node (node (lf 1695889) (lf 3252619) (lf 1695889) (lf 1695889)) (lf 129205167022243) (lf 98531217785703672605851654) (lf 130857454854342)) (node (node (lf 100615985488019) (lf 15301927012) (lf 100615985488019) (lf 100615985488019)) (lf 3959873587) (lf 7315497029) (lf 8389500973)) (node (node (lf 6375612447) (lf 128654135607336) (lf 6375612447) (lf 6375612447)) (lf 106115288703129) (lf 52232641372183) (lf 2040041))) (node (node (node (lf 1613957) (lf 3195179) (lf 1613957) (lf 1613957)) (node (lf 100617059377319) (lf 139654620758136) (lf 100617059377319) (lf 100617059377319)) (lf 106115691421857) (lf 1827037)) (node (node (lf 1712273) (lf 12080685108) (lf 1712273) (lf 1712273)) (lf 12684992683) (lf 8486466157489704943750) (lf 7047258185)) (node (node (lf 119307280490633) (lf 12080783412) (lf 119307280490633) (lf 119307280490633)) (lf 270246767524986916) (lf 7449747535) (lf 7449960551)) (node (node (lf 1318945) (lf 102266795671606) (lf 1318945) (lf 1318945)) (lf 105016045559979) (lf 14564270233) (lf 8523726910))) (node (node (node (lf 6198790635083801870468) (lf 3211583) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3837174995301750325284) (lf 13624713411) (lf 7181459523)) (node (node (lf 1677893651) (lf 15436128358) (lf 1677893651) (lf 1677893651)) (lf 7449468971) (lf 128107132035269) (lf 136904835670185)) (node (node (lf 10404369013426501156891) (lf 15436226662) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 279253966913945622) (lf 8781650092566125297862) (lf 131407411994831)) (node (node (lf 3422871587) (lf 126456320278586) (lf 3422871587) (lf 3422871587)) (lf 11658617006051033448476) (lf 999920078253801626) (lf 2072769))) (node (node (node (lf 1417349) (lf 3178833) (lf 1417349) (lf 1417349)) (lf 8560118005452542083208) (lf 125907840311491) (lf 15638241445)) (node (node (lf 47830433718291) (lf 11275395112) (lf 47830433718291) (lf 47830433718291)) (lf 1450033) (lf 129206375243971) (lf 130857723322570)) (node (node (lf 4093911069) (lf 119856968712216) (lf 4093911069) (lf 4093911069)) (lf 66524279136281) (lf 5839151123) (lf 60480388137008)) (node (node (lf 88253503491431971867082756) (lf 125357748158536) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1564735) (lf 14832853149) (lf 3195149)))) (node (node (node (node (lf 1335443) (lf 3178785) (lf 1335443) (lf 1335443)) (node (lf 30239724216359) (lf 128658162139236) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309487) (lf 14967038159)) (node (node (lf 1433759) (lf 1105925) (lf 1433759) (lf 1433759)) (lf 1417261) (lf 118210990497987) (lf 130857387475110)) (node (node (lf 6715326495144419672198) (lf 15704580202) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959840787) (lf 14832738507) (lf 139104127639781)) (node (node (lf 4228112407) (lf 100067638165556) (lf 4228112407) (lf 4228112407)) (lf 136901614182553) (lf 51682885550102) (lf 8389492828))) (node (node (node (lf 319495) (lf 3211569) (lf 319495) (lf 319495)) (lf 127005338427555) (lf 12953460897) (lf 14832836817)) (node (node (lf 1812127763) (lf 12483338298) (lf 1812127763) (lf 1812127763)) (lf 15906250925) (lf 44535120453641) (lf 57731139051561)) (node (node (lf 7969822190145161576596) (lf 12483436602) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 270246767524872212) (lf 7449731143) (lf 7449927727)) (node (node (lf 12953329823) (lf 119858981978166) (lf 12953329823) (lf 12953329823)) (lf 104466222637210) (lf 52233044189259) (lf 17114718431))) (node (node (node (lf 368657) (lf 3178821) (lf 368657) (lf 368657)) (lf 97318121824421) (lf 4899512387) (lf 59930162520133)) (node (node (lf 1946361877) (lf 16644087928) (lf 1946361877) (lf 1946361877)) (lf 4058562945784431853606) (lf 8560226109437932765320) (lf 1117020815994978472)) (node (node (lf 120407060603027) (lf 16644186232) (lf 120407060603027) (lf 120407060603027)) (lf 101717107859607) (lf 12396576851988690042896) (lf 140203773452495)) (node (node (lf 11208532131) (lf 139650460008506) (lf 11208532131) (lf 11208532131)) (lf 106115557187741) (lf 122060489179290) (lf 3187075))) (node (node (node (lf 1679533) (lf 3342685) (lf 1679533) (lf 1679533)) (lf 10994520702001000833058) (lf 1026930679425286276) (lf 1892455)) (node (node (lf 47830836371475) (lf 12214919222) (lf 47830836371475) (lf 47830836371475)) (lf 11215841098488869093392) (lf 129207314800843) (lf 130857655943338)) (node (node (lf 6241624093) (lf 136349643374616) (lf 6241624093) (lf 6241624093)) (lf 66524279021593) (lf 6241804309) (lf 811091)) (node (node (lf 99517145063587) (lf 138551887888456) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705583) (lf 16980353181) (lf 3326221))))) (node (node (node (node (node (lf 548869) (lf 3293455) (lf 548869) (lf 548869)) (node (lf 125905692598437) (lf 128657222615126) (lf 125905692598437) (lf 125905692598437)) (lf 11732696719070832541726) (lf 52232909938719)) (node (node (lf 253959) (lf 3342687) (lf 253959) (lf 253959)) (lf 129204361732267) (lf 56629748359235) (lf 495453140528414758)) (node (node (lf 84023517546408279781031942) (lf 13422362631) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 797232803100295312) (lf 1679437) (lf 68726792478821)) (node (node (lf 12684861589) (lf 102265856147496) (lf 12684861589) (lf 12684861589)) (lf 101717107974297) (lf 5503483924) (lf 2040037))) (node (node (node (lf 73733) (lf 3227941) (lf 73733) (lf 73733)) (node (lf 56628540203047) (lf 136354877866086) (lf 56628540203047) (lf 56628540203047)) (lf 140200551833775) (lf 122610245099727)) (node (node (lf 139273) (lf 1089553) (lf 139273) (lf 139273)) (lf 4094042157) (lf 118211393151171) (lf 57731273498665)) (node (node (lf 252219172996694036) (lf 17046683655) (lf 252219172996694036) (lf 252219172996694036)) (lf 33538661834789) (lf 14832738501) (lf 139104127590605)) (node (node (lf 10671579287) (lf 119858847760436) (lf 10671579287) (lf 10671579287)) (lf 34638710399003) (lf 122060287959190) (lf 2072765))) (node (node (node (lf 1630343) (lf 3211577) (lf 1630343) (lf 1630343)) (lf 8486322024707362447494) (lf 5570601027) (lf 6913040483)) (node (node (lf 3025491222364862709779) (lf 14362001413) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1433647) (lf 468418346611163144) (lf 136904835916005)) (node (node (lf 32437539397651) (lf 14362001425) (lf 32437539397651) (lf 32437539397651)) (lf 34638441930791) (lf 16040730831) (lf 61030076833839)) (node (node (lf 7084274890716363292816) (lf 138550679928886) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 33539064504365) (lf 423388948615282714) (lf 2089213))) (node (node (node (lf 630813) (lf 3211591) (lf 630813) (lf 630813)) (lf 97318121808009) (lf 5167980613) (lf 486445941139456068)) (node (node (lf 99516071190675) (lf 139271) (lf 99516071190675) (lf 99516071190675)) (lf 11745452199) (lf 12175256455500821782594) (lf 495455339820105770)) (node (node (lf 120409073868947) (lf 92369177608216) (lf 120409073868947) (lf 120409073868947)) (lf 855785096552431766) (lf 941365585509941392) (lf 1144045712696787118)) (node (node (lf 29139809902627) (lf 15436611686) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021021) (lf 68725718605901) (lf 3326211)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211543) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526037914533249156) (lf 125358956118106) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691405471) (lf 69825364418591)) (node (node (lf 9961593105864873607174) (lf 3162479) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102816082649251) (lf 56630687883331) (lf 131407277777063)) (node (node (lf 100615985504407) (lf 14630469639) (lf 100615985504407) (lf 100615985504407)) (lf 3959857203) (lf 6241787981) (lf 7315693645)) (node (node (lf 1302559) (lf 119858042454056) (lf 1302559) (lf 1302559)) (lf 101717107875993) (lf 52232641470535) (lf 1876149))) (node (node (node (lf 1122437) (lf 3227943) (lf 1122437) (lf 1122437)) (node (lf 96218610196643) (lf 138554169589866) (lf 96218610196643) (lf 96218610196643)) (lf 9371810785588483047582) (lf 140202699612319)) (node (node (lf 1187977) (lf 11274616837) (lf 1187977) (lf 1187977)) (lf 7315365933) (lf 7896134315035445444742) (lf 66527500755017)) (node (node (lf 88520954929301) (lf 11274616849) (lf 88520954929301) (lf 88520954929301)) (lf 33538930286613) (lf 1695823) (lf 1135037413930401964)) (node (node (lf 14966579351) (lf 136351522422836) (lf 14966579351) (lf 14966579351)) (lf 279256166205636634) (lf 14564384969) (lf 2089087))) (node (node (node (lf 79791760533807327459983364) (lf 3277117) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 26940786663433) (lf 6644392003) (lf 7181492323)) (node (node (lf 84672462880915) (lf 15301640197) (lf 84672462880915) (lf 84672462880915)) (lf 7449485359) (lf 114912455614601) (lf 136904835915945)) (node (node (lf 50031738707987) (lf 15301640209) (lf 50031738707987) (lf 50031738707987)) (lf 30239992635415) (lf 14966972615) (lf 69826438291503)) (node (node (lf 3422855203) (lf 117660227125306) (lf 3422855203) (lf 3422855203)) (lf 68723570860061) (lf 121510733373595) (lf 2089153))) (node (node (node (lf 1417361) (lf 3195211) (lf 1417361) (lf 1417361)) (lf 6789194545579406164104) (lf 97926681079912863791333380) (lf 15906709733)) (node (node (lf 810733704834072708) (lf 10200743943) (lf 810733704834072708) (lf 810733704834072708)) (lf 16040452263) (lf 120410416455883) (lf 131407546245291)) (node (node (lf 1946378261) (lf 12886147096) (lf 1946378261) (lf 1946378261)) (lf 31339772813337) (lf 679955) (lf 7449976881)) (node (node (lf 55528357437477) (lf 17047224446) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401697964) (lf 12839492372788972978204) (lf 3227913)))) (node (node (node (node (lf 1204359) (lf 3195163) (lf 1204359) (lf 1204359)) (node (lf 25841275035683) (lf 138553095848026) (lf 25841275035683) (lf 25841275035683)) (lf 140200686117047) (lf 14967070927)) (node (node (lf 1302663) (lf 3187075) (lf 1302663) (lf 1302663)) (lf 837765199746654370) (lf 98531217821735768226848774) (lf 130857454854310)) (node (node (lf 118208171532435) (lf 15435874311) (lf 118208171532435) (lf 118208171532435)) (lf 3691405347) (lf 7315628109) (lf 68726792429645)) (node (node (lf 2080595991) (lf 136350717116456) (lf 2080595991) (lf 2080595991)) (lf 101716973658265) (lf 51682885648454) (lf 16712016057))) (node (node (node (lf 1105927) (lf 3244331) (lf 1105927) (lf 1105927)) (node (lf 127005338443943) (lf 139654889193596) (lf 127005338443943) (lf 127005338443943)) (lf 12953559225) (lf 1827033)) (node (node (lf 1204243) (lf 12214255621) (lf 1204243) (lf 1204243)) (lf 15906218155) (lf 1646665) (lf 7047258153)) (node (node (lf 119309428007061) (lf 12214255633) (lf 119309428007061) (lf 119309428007061)) (lf 270246767524986900) (lf 6375989323) (lf 8523735147)) (node (node (lf 1297054836638056464) (lf 12886392886) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 103916399583387) (lf 16711884953) (lf 8523595838))) (node (node (node (lf 7379382255801213173892) (lf 3244351) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3837174991453258285064) (lf 13624729795) (lf 7181459491)) (node (node (lf 1946329107) (lf 15704342533) (lf 1946329107) (lf 1946329107)) (lf 4228243495) (lf 128107668906181) (lf 1117020816129425608)) (node (node (lf 102815008792731) (lf 15704342545) (lf 102815008792731) (lf 102815008792731)) (lf 252231819058266134) (lf 1712209) (lf 131407411994799)) (node (node (lf 6644097059) (lf 128655343566906) (lf 6644097059) (lf 6644097059)) (lf 11658900734477227884572) (lf 122060556427418) (lf 2040001))) (node (node (node (lf 1679493) (lf 3211601) (lf 1679493) (lf 1679493)) (lf 8560118009301034123400) (lf 125907840344261) (lf 128108474179749)) (node (node (lf 30238650343447) (lf 12080021511) (lf 30238650343447) (lf 30238650343447)) (lf 3288719405) (lf 129207314784459) (lf 130857723322538)) (node (node (lf 6241394717) (lf 125354526933016) (lf 6241394717) (lf 6241394717)) (lf 31339638497305) (lf 6107586627) (lf 60480387940400)) (node (node (lf 88255274378863047984037892) (lf 126457259802696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 34638576148527) (lf 139103053766861) (lf 3244301)))) (node (node (node (node (lf 1597587) (lf 3211553) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 136354743648356) (lf 56628003282983) (lf 56628003282983)) (lf 105015911309471) (lf 17114587351)) (node (node (lf 1695903) (lf 1089543) (lf 1695903) (lf 1695903)) (lf 3020251173) (lf 127007083520195) (lf 1908841)) (node (node (lf 7895918115861830975622) (lf 16643981319) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1482805) (lf 15906480331) (lf 130307900350669)) (node (node (lf 6375596055) (lf 102266661453876) (lf 6375596055) (lf 6375596055)) (lf 9150449853405433495704) (lf 423386199232135190) (lf 8389492796))) (node (node (node (lf 581639) (lf 3244337) (lf 581639) (lf 581639)) (lf 127005875298467) (lf 7121298999747529801888) (lf 1810649)) (node (node (lf 3422740499) (lf 1572869) (lf 3422740499) (lf 3422740499)) (lf 12684992677) (lf 44535120437257) (lf 8121032777)) (node (node (lf 7969822186296669536392) (lf 1572881) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103915996881045) (lf 7449862223) (lf 8523735119)) (node (node (lf 106113677893785) (lf 125356540198966) (lf 106113677893785) (lf 106113677893785)) (lf 855787295844155546) (lf 52233044189211) (lf 17114718399))) (node (node (node (lf 630801) (lf 3195205) (lf 630801) (lf 630801)) (lf 128104447402149) (lf 55530236715075) (lf 59930162520101)) (node (node (lf 3556974613) (lf 16912449541) (lf 3556974613) (lf 3556974613)) (lf 11879702699) (lf 8560262138234951729288) (lf 1925227)) (node (node (lf 120409073885339) (lf 16912449553) (lf 120409073885339) (lf 120409073885339)) (lf 105015642742935) (lf 114912858317001) (lf 140203773452463)) (node (node (lf 11476967587) (lf 13423345736) (lf 11476967587) (lf 11476967587)) (lf 103916399665325) (lf 1810525) (lf 3195139))) (node (node (node (lf 918828892453732484) (lf 3162463) (lf 918828892453732484) (lf 918828892453732484)) (lf 10994736874783114616866) (lf 1026932878448541828) (lf 61029808365639)) (node (node (lf 47832446984211) (lf 12482723847) (lf 47832446984211) (lf 47832446984211)) (lf 97318524526761) (lf 129207314768067) (lf 1941613)) (node (node (lf 10805813403) (lf 138548666662936) (lf 10805813403) (lf 10805813403)) (lf 11511025036863824265240) (lf 5570600981) (lf 811059)) (node (node (lf 125905424130211) (lf 139651399532616) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705567) (lf 1135028616763637916) (lf 3162383))))) (node (node (node (node (node (lf 286739) (lf 3326223) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 136353804124246) (lf 125906229469349) (lf 125906229469349)) (lf 11732696719070832476190) (lf 69825364451407)) (node (node (lf 385055) (lf 3195235) (lf 385055) (lf 385055)) (lf 102815948431523) (lf 47834058006599) (lf 468430992672604198)) (node (node (lf 87421443301523) (lf 13422878792) (lf 87421443301523) (lf 87421443301523)) (lf 864788446912544912) (lf 5167996997) (lf 59930565189709)) (node (node (lf 14832345237) (lf 12886278184) (lf 14832345237) (lf 14832345237)) (lf 106115288719529) (lf 50583038361620) (lf 2039989))) (node (node (node (lf 172037) (lf 3309861) (lf 172037) (lf 172037)) (node (lf 88858040197222780681601030) (lf 138553901154406) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551833759) (lf 140202699612375)) (node (node (lf 270353) (lf 1187973) (lf 270353) (lf 270353)) (lf 7315267629) (lf 127007486173379) (lf 8121032807)) (node (node (lf 252215324504653832) (lf 17046757502) (lf 252215324504653832) (lf 252215324504653832)) (lf 33538661834773) (lf 15906480325) (lf 139104127590573)) (node (node (lf 12819095707) (lf 125356405981236) (lf 12819095707) (lf 12819095707)) (lf 34638576115755) (lf 118761685827734) (lf 16980484317))) (node (node (node (lf 1122313) (lf 3309881) (lf 1122313) (lf 1122313)) (lf 8486322024707295297670) (lf 6644342851) (lf 7181475939)) (node (node (lf 10134659219) (lf 14362386518) (lf 10134659219) (lf 10134659219)) (lf 3288719403) (lf 468418346611146760) (lf 128108608659657)) (node (node (lf 32437673615379) (lf 14362484822) (lf 32437673615379) (lf 32437673615379)) (lf 34638441930775) (lf 13893198023) (lf 69826438324303)) (node (node (lf 1335331) (lf 139650191573046) (lf 1335331) (lf 1335331)) (lf 33539064504349) (lf 414381199000682522) (lf 17114833089))) (node (node (node (lf 630829) (lf 3227975) (lf 630829) (lf 630829)) (lf 128104984289445) (lf 55530505183301) (lf 486445941139456036)) (node (node (lf 99516339626131) (lf 1187847) (lf 99516339626131) (lf 99516339626131)) (lf 12819226795) (lf 12175328513094859710530) (lf 495455339819909162)) (node (node (lf 837756402579759250) (lf 98966247473176) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465886920854) (lf 712787) (lf 1144045712428351662)) (node (node (lf 55528088969251) (lf 15705047146) (lf 55528088969251) (lf 55528088969251)) (lf 106115557138605) (lf 68725718605853) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3227927) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 126458467762266) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200686117051) (lf 12913148743045081579550)) (node (node (lf 1302673) (lf 3285391) (lf 1302673) (lf 1302673)) (lf 129204361715875) (lf 56630687948871) (lf 128108608413863)) (node (node (lf 118208171548823) (lf 14630838362) (lf 118208171548823) (lf 118208171548823)) (lf 3557187619) (lf 7315529805) (lf 7315693613)) (node (node (lf 2214846487) (lf 125355600674856) (lf 2214846487) (lf 2214846487)) (lf 136901614297257) (lf 52232641470487) (lf 138555109966004))) (node (node (node (lf 1220741) (lf 3309863) (lf 1220741) (lf 1220741)) (node (lf 100616656707747) (lf 139653681234026) (lf 100616656707747) (lf 100616656707747)) (lf 9371806279240076607646) (lf 140202699579599)) (node (node (lf 1319057) (lf 11275378728) (lf 1319057) (lf 1319057)) (lf 11879686315) (lf 8486430125394151096454) (lf 66527500754985)) (node (node (lf 84122774184073) (lf 11275477032) (lf 84122774184073) (lf 84122774184073)) (lf 31339638464533) (lf 5436465223) (lf 1135037413527748780)) (node (node (lf 14966841503) (lf 138550545711156) (lf 14966841503) (lf 14966841503)) (lf 270248416591036442) (lf 14564384921) (lf 69826438225983))) (node (node (node (lf 79791760605864921497911300) (lf 3309885) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 31339370061861) (lf 3615931174303144902723) (lf 6913024067)) (node (node (lf 1220629) (lf 15301910628) (lf 1220629) (lf 1220629)) (lf 3154468903) (lf 128107668906183) (lf 128108608430249)) (node (node (lf 10404224882845128286226) (lf 15302008932) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638307581975) (lf 16040714439) (lf 110621361574202983892762670)) (node (node (lf 6644080675) (lf 119859250413626) (lf 6644080675) (lf 6644080675)) (lf 68723570810925) (lf 122610245001371) (lf 2072825))) (node (node (node (lf 1679505) (lf 3293515) (lf 1679505) (lf 1679505)) (lf 8560118009301034123428) (lf 112713432342723) (lf 130307766132933)) (node (node (lf 1237015) (lf 10201653272) (lf 1237015) (lf 1237015)) (lf 16040583343) (lf 129206509478091) (lf 130307900137643)) (node (node (lf 4093878299) (lf 109961363914776) (lf 4093878299) (lf 4093878299)) (lf 66524279136309) (lf 6107619411) (lf 7315726417)) (node (node (lf 55528894308389) (lf 117661166649416) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401697948) (lf 14832853197) (lf 3293449)))) (node (node (node (node (lf 1335431) (lf 3244315) (lf 1335431) (lf 1335431)) (node (lf 30239321546787) (lf 139652607492186) (lf 30239321546787) (lf 30239321546787)) (lf 140200686117039) (lf 17114587355)) (node (node (lf 1433735) (lf 3219847) (lf 1433735) (lf 1433735)) (lf 1053937981860438178) (lf 98531217821735768159698950) (lf 1071984270166769830)) (node (node (lf 118209782145171) (lf 15436144742) (lf 118209782145171) (lf 118209782145171)) (lf 3691405331) (lf 14027432139) (lf 68726792429613)) (node (node (lf 4228112411) (lf 138549740404776) (lf 4228112411) (lf 4228112411)) (lf 106115288604825) (lf 51682885648406) (lf 2072701))) (node (node (node (lf 73735) (lf 3309867) (lf 73735) (lf 73735)) (lf 127005875314855) (lf 12953559217) (lf 1827025)) (node (node (lf 1543675923) (lf 12214902838) (lf 1543675923) (lf 1543675923)) (lf 11879686309) (lf 44535120453701) (lf 66527500738633)) (node (node (lf 6789122479188201341064) (lf 12215001142) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 252230719546621972) (lf 7449731147) (lf 8523735143)) (node (node (lf 106113677910169) (lf 109963377180726) (lf 106113677910169) (lf 106113677910169)) (lf 105015911211163) (lf 1117012018962432152) (lf 69826371108926))) (node (node (node (lf 7379454313395251101828) (lf 3277119) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3837174995301750325256) (lf 111063963566275) (lf 106993846205060452603936802)) (node (node (lf 3556941843) (lf 15704563818) (lf 3556941843) (lf 3556941843)) (lf 7449468967) (lf 8560262142083443769540) (lf 1117020816129425576)) (node (node (lf 120407194837147) (lf 15704662122) (lf 120407194837147) (lf 120407194837147)) (lf 279253966913847318) (lf 5436465225) (lf 140203773485263)) (node (node (lf 6644129827) (lf 136351925076026) (lf 6644129827) (lf 6644129827)) (lf 106115557187765) (lf 999920078253801626) (lf 139654890193088))) (node (node (node (lf 1417373) (lf 3342673) (lf 1417373) (lf 1417373)) (lf 8560118009301034107016) (lf 918844288368394372) (lf 15906676901)) (node (node (lf 47830836387863) (lf 12080701492) (lf 47830836387863) (lf 47830836387863)) (lf 3288719401) (lf 120410416439491) (lf 1071986469458493610)) (node (node (lf 4093878293) (lf 126454038577176) (lf 4093878293) (lf 4093878293)) (lf 66524279119913) (lf 6107586579) (lf 60480119504944)) (node (node (lf 88255274414894044026257412) (lf 128656283091016) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 34638576148511) (lf 139103053766813) (lf 3260685)))) (node (node (node (node (lf 1597603) (lf 3277089) (lf 1597603) (lf 1597603)) (node (lf 56628540153895) (lf 138553766936676) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866551) (lf 14967038111)) (node (node (lf 1695919) (lf 1106053) (lf 1695919) (lf 1695919)) (lf 4094009387) (lf 118211393167559) (lf 7047274597)) (node (node (lf 7896026205551422750854) (lf 16644104312) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 33538930286643) (lf 14027432133) (lf 130307900350637)) (node (node (lf 6375858207) (lf 12886376500) (lf 6375858207) (lf 6375858207)) (lf 1531963) (lf 119311441649815) (lf 8389361724))) (node (node (node (lf 1122439) (lf 3309873) (lf 1122439) (lf 1122439)) (lf 127005875364007) (lf 1597507) (lf 1810641)) (node (node (lf 5570224147) (lf 1572997) (lf 5570224147) (lf 5570224147)) (lf 15906218149) (lf 468418346611163204) (lf 8121032745)) (node (node (lf 7969822190145161576584) (lf 1573009) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12148056213) (lf 14027448523) (lf 8523735087)) (node (node (lf 10805813401) (lf 126456051843126) (lf 10805813401) (lf 10805813401)) (lf 103366643761306) (lf 52232909905995) (lf 17114587327))) (node (node (node (lf 237573) (lf 3227973) (lf 237573) (lf 237573)) (lf 128104984289447) (lf 5167947843) (lf 55531981545509)) (node (node (lf 3557007381) (lf 16912523388) (lf 3557007381) (lf 3557007381)) (lf 11879702695) (lf 8560262142083443769480) (lf 59930565173291)) (node (node (lf 102815008776339) (lf 16912621692) (lf 102815008776339) (lf 102815008776339)) (lf 104465954168998) (lf 14027448525) (lf 1144045712696983758)) (node (node (lf 11476983971) (lf 14362869846) (lf 11476983971) (lf 11476983971)) (lf 103916399665309) (lf 6241869901) (lf 3219847))) (node (node (node (lf 253969) (lf 3211615) (lf 253969) (lf 253969)) (lf 10994736881380318609451) (lf 1026932878649892996) (lf 56631493189671)) (node (node (lf 47832447049751) (lf 12483354682) (lf 47832447049751) (lf 47832447049751)) (lf 106114751783085) (lf 981897982156300482) (lf 7315742821)) (node (node (lf 10537361557) (lf 139648178307096) (lf 10537361557) (lf 10537361557)) (lf 11511308765289750265880) (lf 6241689621) (lf 679987)) (node (node (lf 99517413499043) (lf 119861129461846) (lf 99517413499043) (lf 99517413499043)) (lf 69823216672815) (lf 1826911) (lf 3211535))))) (node (node (node (node (node (lf 548883) (lf 3227925) (lf 548883) (lf 548883)) (node (lf 6641602578041397330052) (lf 138552827412566) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691405495) (lf 69825364451359)) (node (node (lf 647199) (lf 3228003) (lf 647199) (lf 647199)) (lf 129204227498147) (lf 56630151028807) (lf 495453140528185382)) (node (node (lf 100615582834835) (lf 14362001415) (lf 100615582834835) (lf 100615582834835)) (lf 864788446912512144) (lf 6241755211) (lf 59930565189677)) (node (node (lf 14832607389) (lf 109962437656616) (lf 14832607389) (lf 14832607389)) (lf 106115288719513) (lf 6174572564) (lf 2072805))) (node (node (node (lf 303109) (lf 3162407) (lf 303109) (lf 303109)) (node (lf 88859811084653856798556166) (lf 139653412798566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7084410014100092207262) (lf 122610245099679)) (node (node (lf 401425) (lf 10200743941) (lf 401425) (lf 401425)) (lf 4094009381) (lf 127008023044291) (lf 7047274569)) (node (node (lf 252219172996694024) (lf 10200743953) (lf 252219172996694024) (lf 252219172996694024)) (lf 29140480991253) (lf 15906611405) (lf 1135037413930598604)) (node (node (lf 14966579355) (lf 126455917625396) (lf 14966579355) (lf 14966579355)) (lf 2287666513556575436826) (lf 999917878962077846) (lf 16980353213))) (node (node (node (lf 40134926082057) (lf 3178813) (lf 40134926082057) (lf 40134926082057)) (lf 1384489) (lf 5033746499) (lf 6778806339)) (node (node (lf 10403094675) (lf 14630469637) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 128106595147973) (lf 128108608659625)) (node (node (lf 50029859659795) (lf 14630469649) (lf 50029859659795) (lf 50029859659795)) (lf 34638307680295) (lf 14966972619) (lf 69826438324271)) (node (node (lf 2617548835) (lf 12886425658) (lf 2617548835) (lf 2617548835)) (lf 68723570860085) (lf 423388398255423514) (lf 2089209))) (node (node (node (lf 9887797121271134814212) (lf 3342663) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 128105521160357) (lf 6778593349) (lf 468429893160960036)) (node (node (lf 99516339658901) (lf 1105937) (lf 99516339658901) (lf 99516339658901)) (lf 16040452267) (lf 12175328519692063703115) (lf 486447590205374506)) (node (node (lf 981871590655615122) (lf 100065759117336) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515577) (lf 745555) (lf 7449976937)) (node (node (lf 55528894275619) (lf 16644571256) (lf 55528894275619) (lf 55528894275619)) (lf 106115557138589) (lf 8389369933) (lf 3178761)))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855876) (lf 128657491050586) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691372719) (lf 12913288357382577569822)) (node (node (lf 1433745) (lf 3309935) (lf 1433745) (lf 1433745)) (lf 129205167055019) (lf 98530627489893313900199942) (lf 131407143297191)) (node (node (lf 118209782161559) (lf 15301640199) (lf 118209782161559) (lf 118209782161559)) (lf 3557187603) (lf 6241755205) (lf 8389501005)) (node (node (lf 4228128799) (lf 126455112319016) (lf 4228128799) (lf 4228128799)) (lf 106115288703145) (lf 47834326425623) (lf 2039929))) (node (node (node (lf 1351813) (lf 3162411) (lf 1351813) (lf 1351813)) (node (lf 127004935774371) (lf 138555109113976) (lf 127004935774371) (lf 127004935774371)) (lf 106115691421881) (lf 140202699579551)) (node (node (lf 1450129) (lf 12080021509) (lf 1450129) (lf 1450129)) (lf 11611234469) (lf 8486466157489772093574) (lf 8121032805)) (node (node (lf 88520954912905) (lf 12080021521) (lf 88520954912905) (lf 88520954912905)) (lf 33538661720085) (lf 6376005711) (lf 1957999)) (node (node (lf 8191210140627843104918) (lf 139650057355316) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 279255615845777434) (lf 119311441666201) (lf 8523726942))) (node (node (node (lf 110512261243017) (lf 3162431) (lf 110512261243017) (lf 110512261243017)) (lf 26940786647049) (lf 13356277955) (lf 6913024035)) (node (node (lf 29138736029715) (lf 15435874309) (lf 29138736029715) (lf 29138736029715)) (lf 4228243499) (lf 128106595147913) (lf 128108474212521)) (node (node (lf 10404368998033204142098) (lf 15435874321) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 279253966913945638) (lf 16040845519) (lf 140203773485287)) (node (node (lf 2886000675) (lf 125356808634426) (lf 2886000675) (lf 2886000675)) (lf 68723570810909) (lf 122060556427466) (lf 16980582593))) (node (node (node (lf 1286277) (lf 3342667) (lf 1286277) (lf 1286277)) (lf 8560081976655523119240) (lf 125907571876035) (lf 15638241477)) (node (node (lf 30238247673875) (lf 11274616839) (lf 30238247673875) (lf 30238247673875)) (lf 8781505959783715651750) (lf 120410282221763) (lf 131407411765419)) (node (node (lf 6241361947) (lf 117657945423896) (lf 6241361947) (lf 6241361947)) (lf 66524279136297) (lf 5839151171) (lf 60480388137040)) (node (node (lf 55528894341157) (lf 119860189937736) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808193998979228) (lf 16980353243) (lf 3178765)))) (node (node (node (node (lf 1597575) (lf 3277083) (lf 1597575) (lf 1597575)) (node (lf 56627600613411) (lf 126459138850916) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117023) (lf 14967070879)) (node (node (lf 1695879) (lf 57349) (lf 1695879) (lf 1695879)) (lf 1053944579064430763) (lf 113812943986883) (lf 127558852591782)) (node (node (lf 118209782210711) (lf 15704342535) (lf 118209782210711) (lf 118209782210711)) (lf 3959840803) (lf 13758980293) (lf 110016824868412175078228012)) (node (node (lf 6375596059) (lf 139649252048936) (lf 6375596059) (lf 6375596059)) (lf 136902151184537) (lf 47834259308566) (lf 68726792364093))) (node (node (node (lf 188423) (lf 3178801) (lf 188423) (lf 188423)) (lf 100617059360931) (lf 12953559201) (lf 1826977)) (node (node (lf 1812111379) (lf 12482723845) (lf 1812111379) (lf 1812111379)) (lf 12685025453) (lf 40136939708425) (lf 66527500738601)) (node (node (lf 7969714099905612644488) (lf 12482723857) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 270245118056103956) (lf 6375989319) (lf 7449927759)) (node (node (lf 10805829785) (lf 117659958689846) (lf 10805829785) (lf 10805829785)) (lf 104466222637226) (lf 1794139) (lf 69826371108926))) (node (node (node (lf 237585) (lf 3350935) (lf 237585) (lf 237585)) (lf 3837174995301750308872) (lf 1613893) (lf 1876069)) (node (node (lf 29139004497941) (lf 16643981317) (lf 29139004497941) (lf 29139004497941)) (lf 7449600047) (lf 7969930299079227113608) (lf 1117020816129196200)) (node (node (lf 102814874558611) (lf 16643981329) (lf 102814874558611) (lf 102814874558611)) (lf 279253416822489110) (lf 5436448841) (lf 140203773485231)) (node (node (lf 3615787041520735256611) (lf 138550948364346) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 106115557187757) (lf 120960977551514) (lf 3162371))) (node (node (node (lf 1679517) (lf 3195229) (lf 1679517) (lf 1679517)) (lf 1400875) (lf 8412634141899923931268) (lf 1062977070777794724)) (node (node (lf 47832447000599) (lf 12214255623) (lf 47832447000599) (lf 47832447000599)) (lf 3288703017) (lf 129206509461699) (lf 129758144315562)) (node (node (lf 6241361941) (lf 128653061865496) (lf 6241361941) (lf 6241361941)) (lf 66524279119897) (lf 6241804357) (lf 59380607877168)) (node (node (lf 95119098552483) (lf 136352864600136) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705591) (lf 16980353229) (lf 3293453)))) (node (node (node (node (lf 873787397950718084) (lf 3178789) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003266595) (lf 139653278580836) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866543) (lf 17114587343)) (node (node (lf 927837191354318982) (lf 139269) (lf 927837191354318982) (lf 927837191354318982)) (lf 7315234859) (lf 127007486189767) (lf 66527500755045)) (node (node (lf 1253401) (lf 16912449543) (lf 1253401) (lf 1253401)) (lf 31339638579237) (lf 14832771277) (lf 139104127639757)) (node (node (lf 10805829783) (lf 109963242962996) (lf 10805829783) (lf 10805829783)) (lf 34638710399027) (lf 122609976533143) (lf 2072813))) (node (node (node (lf 1237127) (lf 3326257) (lf 1237127) (lf 1237127)) (lf 6715398561535624495238) (lf 4765294659) (lf 1810593)) (node (node (lf 3422773267) (lf 13422362629) (lf 3422773267) (lf 3422773267)) (lf 15906349229) (lf 360328107062231048) (lf 7047028777)) (node (node (lf 7969822190145161560200) (lf 13422362641) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846777897163456660) (lf 14027448519) (lf 69826438324327)) (node (node (lf 12953329821) (lf 128655075131446) (lf 12953329821) (lf 12953329821)) (lf 104466155389082) (lf 52232909905947) (lf 140203773386943))) (node (node (node (lf 368645) (lf 3342661) (lf 368645) (lf 368645)) (lf 128105521160359) (lf 55530505150531) (lf 59930430971973)) (node (node (lf 83417800140907063963435012) (lf 17046683653) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819243183) (lf 8560262142083443753096) (lf 61030076801067)) (node (node (lf 120407194820755) (lf 17046683665) (lf 120407194820755) (lf 120407194820755)) (lf 104465954168982) (lf 14027448521) (lf 1144045712696983726)) (node (node (lf 93469629776035) (lf 14631305306) (lf 93469629776035) (lf 93469629776035)) (lf 139100906021045) (lf 8389369947) (lf 3227907))) (node (node (node (lf 385041) (lf 3277151) (lf 385041) (lf 385041)) (lf 10994736881380184383522) (lf 1630279) (lf 61029808136231)) (node (node (lf 84022336846697872777953286) (lf 1572871) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106114751783081) (lf 1053955576194228418) (lf 8389501035)) (node (node (lf 12684861595) (lf 98967321215016) (lf 12684861595) (lf 12684861595)) (lf 106115288719541) (lf 6174687300) (lf 6577340466)) (node (node (lf 125905692565667) (lf 125358687682646) (lf 125905692565667) (lf 125905692565667)) (lf 69823216672799) (lf 52232909938767) (lf 3244303))))))
set_option maxRecDepth 524288 in
private def p2475950 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b42d087a112ba1e3c45288e90bb612842538941003e08ec5a48b2312aa2ed44988b2512720a440ef89310f1a036c0fd8125008e24b25dac78b129a119c384857f0ef22c6a5a4c36716ce0de4498892d03f22d225d7c7a112ba18c42ed8bb5177225442d084a11282129c49a80ad01562ebc1b3837106da24a4498813f0f1603344a68bc188ce161a5d7cb2312aa03b449a88a511d21e745be83c1129a1e2c4988b25061224e41a883f1076e2ebc1488109003d2ee65da87a112ba2dbc31885db0b422ee45ce4bbf96fa24c45dec78b12992eee3c58b1d12612ee623f8935015e02b439a879d0d0e1ec452783c1043a0fc449c892d175e24f45dbc39508752ed631885a297670fc43d84bb18f1224c25d7c08d11d2046406483b8975b1dec3404b6f8d762dbc4a04bab80d201b45a785fa975307b419a4add8d3a2b725d3c5db16f92e9609b8928974708bc3494ba18e6a1a025cfc72f0f612e7658c8960973725643e9893c9733115c2bf4b6f816202ac34d86a516de13725cbc6fd172b19143324b93869a1a1a3ffc7ff01152e462448596971f03b409a4b2186f22c844964b8d8036058c5a64b8b89ae25025c4c7090cc52e1e2b68b5e970b176c3ce4b81970224b25c1c7b90de12e065878950967f190c59f4b7f8eca1bc25bec7090f312dee398864b0d012de60f68a8096ef1bc45bac72f0f5d2dce39a87ae96e31bec3314b6f89422542546c48f151a022a5b6c0db06692dae10e868296d3043c1c3813c96cf02b4055836706ee24a45b2c10f02792d8e2b28b1496c304f44944b5f81ee16525aec5650afd2d6e39987ae96b30fc43d94b578d6a2a0a5aac5650b011fbe03384e310d21fba590c0af01560d9c1b88b2096a708ec34c4b5184761a5a5a7c7d112792d3627f85d896971cfc3404b49815e02ac11a826a968f1cfc3414b4588ca198a5a1c5fd0b9d2d06381879a967f08743424b3d8ad215ac52d47058c8a1c1423486629677093c0944b3991ca228405080d101b2296a59bc3110efd2cd632286fd0d5e198a599c4b702491f6e44a87da94cb29940454b3181ee165a597c30906a12cb606b8332956b036c55a4b2b876e24e2594c23506c92c9e3f78066964b0f1c3ce4b238dfe1e62590c273046a24d258fc565163b036c2c04b1b8d6a2c4258cc7cb12792c5e3d88a5f87e20eda3ecc7d914bd2c5624485929627036c1994b1188ce198a434c89310d10fb6228851708f50fae1f6807507d52c3e1c28b0d846a09ca585c38506b92c26291847a960f0dcc582c047025117ce2fa85f29607128c22a4b01872a070409e4aff893e1a4257ec22b04e12bee2d6813c95f308b41b04af78c3212742d34af584221a62579c47f0d312b1e5638af1000216b44534ac7958e2bc655b88c2958f03b45634aef84221a4a576c21106c12b9657288d6959f233c54c88ca9597022c2008ac99002223442a4001956e0002424c89510912a7632586a5097f1224340400195ca235c00083770052009c0128ae906690176013802515c5000657288d7097e22cc45d80ed115e0dfc1b0800106f222ac11a88cf159e2a6454e4001897e22cc45d80ed115e2a9c20988df07e2017444f80250046000444b87b30252066c08181b31012224c40c4aa98a5e2b2243dc89310f512fe46188bb097e1f2c46f44bf8046009457288d706e204a407980ed00ba227c0148897036620643ec87fb15961ec43d783fd01162aa429b852f0b5612fa565c89f112e2b2a402c8830fcb022c3f2880495d70f1c1d54ae98efa160a573c7490f5d2b963e988ba95c70c2419a4ae182c60efa56fc413154d2b7639a8adb8c861a0256cc6430e6a2b5e34e868295ab101c1af4ad3846a1a4a25fc4bf117d2b462508690959f1a7c54e4acd85d2027a565c73b0e7a022a564c5310f5d2b1e54388c7158b18442d1481191262042561c7b30a761ec23fec08b029e1ff4409c89510252b06384869d15012afe2c985390f5d2af639d87ae957718043d94ab98c2613e42ea4ab78052009455ac5650b052ace31184f90bb11c96392807a956317f43d74aaf846a0d82543c029004a2a1a556c5fd0f652aae2068a50955317f42d14aa786fe0d7a552c6270b512a8e3978692954313ec2ec4a9f8e6a1ec254ec78b11952a663218a9895371c244654a998052009c3334a978c4a16a254ac4870d0120ae448882a9527009c0128334952312342c9853b0d012a3e2508696951b1ffc432c89110c92a2e2b685ff091a164a544c47f0d012a1e2b38582950b0c2c1e383309507119c3334a818c86199253cc54d14f129fe14886f894fb191437e86e294f7191438186e094f30bb404f4a7789f60a4400f4a758a36175a539c3b9035a174a538c1630ba529be07b835094db119c2bf4a6b843a0d3a2f9c5f300f529a637986f9057e146c03d4a6785d2077a532c7fd0fe3019c3eec7dd0fe1298e398868294c31f6406a8a5f8fae002a52ec4fb0ded296e00580670fae224c3f74a598d5e199252bc7fb112621c238fc7210e3e01ea52ac4f914a718a42e74a5187aa0ee2527c3f70f61293625085a09497125c27a8454949308841118a478016022c3ed88950ff929163fe808a948711443784a41871604f251fc10f0b4928f611a869694771a944d34a39936628de1b6899c946b28d450d869d144528d635786a5142d) (ReplayFast.packedGroup 6 0x1b82638c1a702c931be5168c15143d31b65eb8c6b8e06198a634c8a5111a30563228662967f0fdc3d94925943e265c5138b3f138924860d5811c923b1acc35e8a1a80ab02ac02a49198dfe1c2450c4915822a0d7a488c6930d32133436c490d80ee0592484c04300821a62482c6f111f21cb247ac1db11e9240627d845491f31bc415986f891eb0abc10348f183d62a0200fc8c5003d23b645e88f891d322d447a48dd91ba23c2473c8d911d9232647088e8914b235447348999182226244ac8b11129224e454889291232344448488d919a2232443c8ad110d221645c888491032324440409f914a027a43bc8a510ed21b6451886c807b00ac01e4033913600ca42bc02110ad23f60178c14913b0b6c634405580560152028c02b00a1014e01580528097028c025404981460122026c0a30099012e01a804a809300d4024404d806a013204fc89d013d005e00b809e802b005404f40138026027a00fc909003d23e6480801e91eb23e400f48f19242007a476c91d003d23a6492801e91cf246400f4899920a007a44ac8f5003d224e476801e9123245400f488d9222007a443c8f1003d221647e801e9103243400f487791d2007a436c8e7003d025604a801e8127024c00f40438086007a020c041003d00f601e801e806700cc00f48579132007a04bc097003d00fe01f801e80cf215c033400b90ae002a41fc857107d022e440808a90d7220443647ed91021fb23fac88d0fe91f8e44687e28fc322343f047f991221fe23efc8910fbd208e4488822901b224440648079122201a3f5c8910fd5195644a8654909f225443b4831912a21aa417c8951061208644a8820904f224c4274809912620ba401c893104d200644988088cab221432a47f9910e1952045c80301151fd6400808a80cf1fe403347f38fe6019a3f1c7f500cd002e3f1800a8fc31f8400547df8fbe002a564c7351591292601c8a4896931a9c5a44b67802e2d9a3ebc0270fad2f7e3218bde953b1cc454e45f9808617e25eec38717b92de63518b7880bb0db402e4101806e04020d9c0a503650be605382f883eb009c0fa41f1804e07c20f9c02703e5040e01b810281ff00dc07f42278072089a112c039044908a601c8228891f00ec247449580761252249c03b0925124601d849088d700a4235455981521562025c023009501260118048809b008c02640df804a037a60ac2af182931a60578c68961300c458444b1808612c2255c043095512be02184ae895b010c2564479806211e202ac03d00a9158e058856281d300b407440eb805a03aa181c0af06050c1e0578306838702b40e14051807a0142029c03d00a529e60218a78823300fc08c411b807e046a121c041048508fe020823e823b00fc08e4475806211d2182c0af0609083e017820e848b010412242418082090223dc03108f511de018847688fb00c423e420d805e0832104c02f0411082e017820a840f00bc1034c19805a30625eac51717a90fb601883ec8faf190c326864f001607cc3eb8893103d31a6156830498cf01e41f74c65809e04f2631c4f90ded31862ad84d698bf12a434c4c5d89f21bc262dc69304220d3a62cc4f90b9d315e27c87510de1315627c855098a716ac2d04c5187fa1ec2627c04f027d31360b083b8989709dc3714c49834e0ee2623c289076d31160bb879c8ff71fec0454c4385660a52620c2a9066130fe1e7879c987b0b5c16a834e9877035c1e7833298730c241b68c37879e1e7461ac17706651fde03388810fed30ce3008c318ada164a617c7790cc530b60c2864098570f543c64c298dfe1e6a613c7090edd1f6e3ed800a984b1a1c611c0ed08fe169a610c15307711f7617c80670fba20e242ec89110b9307e16482c7069d307614783b698370f041db485b912a216a60bc72f0f5a305a60cc0c702fa03aa60bc59908fe1a5260ac1db0419304e3848bfc8a6314c43bb4c1183ba0eda607c47f0d2130363a787c08c6f18dc21d4c0b8442193c3414c098f36301e37d867695931cdc39c808b15921012602c73f0f5d295e52b808a98070a441db4c018b5617f42d04bff8c4a1f025fbcbf70d012ff61e0879a97f71c243cd4bf989ee11525fbc7790b2d2fd61df83b702fe29a25f9c3d508751ca637d86f28e4f1c9c03c872890c3224c4304bf1846a0d725f7c23516152fb618883f707552fae52789b297d308ec1b24be7891216625f2c3ff17c7182c3d945f9883629e22fbc5f70bf201ea5f0c52d0b252f7e34f868497bb1044085835e97b7119c4f74acd80822b325ecc30b061226c25ebc6430c8a28823fdc8930ff52f5622884fe97a71e844ae8ba71299222e449888a97a3022c07f8801111a203a5e7c30b06612f3620e83649797119c25e4bc9861229ba5e3c7030f312f1637d8798971702c4055847f09122e2a5e1c69d0cc529de53b8b9a97731df42c04baf8c961cfc5b54a7794ee25125a6c01b01922d325d5c0db0b0d2dbe1c3893c94ef18ec53b4b678036129c08c85a89693190c3848b1094ef2eac31885db0f4225745d78b4912a22efc2d1810f1252168423f811501da25745b788a511d22d9c5918b2512aa24e45dc829114ee007c2ec8499076a250406d8b1d024a1de40238685125a24f41088b0a9773257458e87790f321a0437d8bb58e5e1bca5a4cbaf0c62168c0878929022a)) (q (ReplayFast.packedGroup 6 0x256c48f84b30c161804409c7ff0fd6012c4094d17839e09ea409ca45105e204c66483750616159467487fd0efe1fc468b830b065e0354129814f03a635626d7c375061636bc5038d63143a036c5d44daf91b6256c48f860b148a34c458f850f156934562fe83f7138634544bd85b11b5e32f45034daf99921af41ba8d6191b6256c48f8d5d8c0218241858ce91aba33e46b04d158f5a332435e837511b6256c48f830b165a36bc5128d9f1b62353c6ae8d149b632aa429b87750d0e09245b64daf86ea2cb43d68cc90d7a236c4ad891f0bfa36c46ae8ca91b5e36cc3b7851116b936ce2848b5c9b6317f43048daf940e34662d58a4c99b71ecc1fc83f707f612cc18587af1b6227a44f38c95117624ec47f86bd0e6a1cec6a787ff0f0e1fac41589e1199207b466d83c5195236bc385804b0cca34641294db18f5e1cbc1fc83f707f60fc4259830b0fa2247c4ad8a2f13860dd435e87350e7628946a787ff0fd620ac6d8897b009607042d8838719660bc421d83c119b60ccc50e80cd0d8a04e43498691020e08ec24d88dc9b631af41ba88db12b6247c1858d311b5e287436286930d22084423f8db11ac6281a6d8c3750616164c2cc87791ace078c0eb83a1066136be0f6870b066a19940678d1a9b5b1ca43bb4dab8e7a1ec26d4c3cb0f39369e3888da585ee1dda6d1c3c91b431c443cd4d9f8c9e085c3414d9d8fd61fca6cdc787146536662b3857e9b2f12046c74d958c86289a6c9c2c904a91b760ea86dc9a6b1fdc41a83c7061634d26c8cd810d21361e1b98b129a6b2a1469a8d869b1f15bc2c94d8d85ee1c443b84d8b804a009c19b444b889613926c4c2770e5e1cf413d88350fee1bcc4a94d87875a078c13d4d858ada1dfa6c1c0ed19d5360623f8d7f8aca164a6becc91136535ee22484909af31bc43d285ce9a630dcc5968d309aef02dc1d74d6d9ada173a6baca290c8a286a380c5570e021dba6b9c047160e049c067810299431dfc1fd83f90ffe21944068d4f1a82165423f844919421a4424880050966195432b86d89ae313942e34af384222bca6b7c047098135b60d385d69ad708f434c4d6981da04926b3c0f10fb615bc3bf84490b25359611b835c986b0c2c61a4d638d8a2b423fec30b06660eac1d480d5032e1ff26aecd4f1aba142c3f84d6187f20fdc1fd8d4f194211743ff87f50fe20024432887f0c1a15942cb877f0afe193c23184909abf0a6c1d64c35878a30d26aec7ad1a9e1dbc28987f09ab71cf45224d5984f60eba6abc1e306692cb618583c51659355602484c29aa732f44bc4d5187921e6c14f83a899571cf46554d4f87f60fe452248f18e2a23c2657c311195d35364988013002e005444a4d4b875616ec3d94d498bbe2c920c9c1930172053a6a3c199031e049a69ac1951a69351600a88869a870054473405d80ba22ca6a0c5990b2602f407f4d3f816a15c42ca46dd8dba09ea000c025004600040924d3d821e04ea69dcbcf196a34e60f18a5a9a6f15c405c85949a6b0c2c65a83330fc602dc699c817029d34c665a87f09a5f1fdc41a827a9a5b1fec59285e70bd232d459346df8dbe09ea695c0dd066d2afe3048abe8a7314e42c94d298c122b9a693c27b075911763fd845d1489349639a89a69a471ccc4d44d2188ce130222ecb2708ba1f6a68fc4a10b51347625086989a37192432387da9a3319241144d1796aa143c2c14cfb8a761594305877f0c92191c67d4d15963a344e2b4856b0fb534460ee829299430fec6504d0f8aca2822686c10f1a11342e683823b0b52188c6724d098b5e12842d24d07847612a46724d0588ce160a681c0a3014e095a680c4670d7215fc3bc8a8299ff0b2c16a825099fb11143bf4cfb8fc21f7c40b87ff029e0b441d74cf98ad603542c0445d8ad211742bf4c9f86a230f464f810099ef119c3344cf58e6a278a679c733143133c639989e499df19145014ced850e1bca675c5650b2933a618583c519cf03741994ce5802e004c0204ce3808e0952670caf504a5337e409882f04f60eb405b814e99bb011c2624cdb83da2f3a66cc1ed0cd1335e39a8a248ffb0b443fe4cd58a8e2f52669c64d0c9e291a668c5dd1939333e3998a4e999b115c2c14ccb85e21dd2664c375196b0c2c65a4cc7866a15ee3bc857b0ccd331639a8a4e967b078c0f48b3c998715a42b587d88aeb15d43ef4cc18a6a299265fc94f1226299265ec10f0b4532ee2b9877e9973078433b4cb7821e0d7a65ac3c303d20cc2659c25704aa071c1144cb190d22c9a657c3f706a132b6325877e99570bd43ba4ca987f60fe45324ca78c8a1dfa4a4c949002e004c00a8880994b11ac005885e90b3112429685810afe035425a850910b1328e185877e993332640a6485988d6216443087d90c9e1242650c3f917a1327e40687fe993b11a42bf4c9b8c861dfa64bc647192d32664098a44992f19245234c95930a0dd44ce4c9399260dbc1ba8998992725fc1b6898099230c441a74c8f8c5a18bc00b4c8d8a82152c26e4c8b85222fd2644cc8913020de44b34c8986e20dbc4b14c87937e1c0c4dd4c8586f2011c12b4c8385ce0bac0ef4c8184721a6263fc09d0a8e1be447c829298fb152c2584b478c962d1a63ccc79138d31ee1fb89b298f32cfc4d94c6f98de28b43818a1e98ef2cfc5ad89be98eb28b45138c738e62) (q (ReplayFast.packedGroup 6 0x37c610e864d06a603ec3ef4def891612345234ded889e12c2158c3b905620efa6f5c2cd039e09e26f4c41d076d379e2e985d9030e146403d4de5879a378e38a879a9bc31924186877e9bbb190c34e87351bba1a026efc03b1bc1377639a87af0a6e377c01d87b11bba067434e86430e1235743b787fb10e2198c29b85090ab137863f88dd69bbf1cd434e86430e121dbc25a86629bbb0b4c56c4ddb8efe0d441a7864d01de03cc5244dd9834604626ebc5371bab06745224dd386a20b4c1a94dd18ade12042cb438d846a0e341384dcf819e0c3c1994dcd8d9e013c26d4a638c96298a6e5c015002e00fa6e4c1c1027d371e3028ae69b8b02a405184c5127d370e30287ae9b7f07041c3813e9aa7159c2e141039016206c08181b30245163e2c782291aa636fa6dec3c706162c946d18dbd0f6536fe3d988ef115624ac1e3830b164a368c6dec5e70bd21fc41d587251586065c5224d8b83920a6c13d4d53930a1f4c47788ab1256264c6c58dbf1b7a0ddc4b185ad1aa536f647788ab12560f1c1858dbd0666182406d89890b5a258a6dfc5fd07ee260447788ab125636fc1bb8963197a354e6a989889b831abc4c64dbf8bfa0fdc4c083fb11de22ac4958b251b4636f42f385e90c121fc44c4881b197a168c0d9896301da36c606d81229b1723bc49588ab1b7d36260e681f28453163c65a82289b0f036c0924d358fa6277a696c7090eed32d61e3879b0e121e0c3e989e099671f4c49d476b8fa623fa114c58f04521dac46b891b12ae32d4659837312f216b4502860b0c1234d2659c76b196634b26a9c6091b7932ce4ab891b11ae0f1c1858dbd0c1232ca65accb50ed60da44e0837312f217f465e8a050c1618244ab891b11ae34d61e38b250f36368c38785e90fe236c265accb50ed634b64ab891b11ae0f1c18583ab0e4a2b0c0cb8d2c996b1dac65a837312f22c946d183f71382255c48d88d70bfa337c3048cbd140932d63b58cb49a4f155c3b74cb5996a0fdc4e089571236235c2fe83c706162c943cd8c350e1e32a43048a051b0e354a3b5c3c706160dd435e8b250f36368c6c583310e4a30d437d870f0dfe078c3b583a91b121ec23b5cc3506160f1c6c587ad1aba2c9c69a88090b76349a114c58f0f6608a43b54cb39b0e28142d6897884530dd411487b28ed7235c48d89571b7d08a61fc83f707f61ebc5ad87350ed63524114476b8e761cd465a830b15260fe41fb83c70d7a2c943cd8c350e1e1dac3f98ca9105600d46594dbf8f5e1cec6decb251b46337e2f485e7195120a62f185e5195108a654281e3196a36f4114882906160f1c1998b25186a337a6dec0a3014e255c6ddc6bd04a936e629e85629b6f19343bf4db5898e113c23b4db1948a353c6d54d2b9a5629126d7c6b31b5d2016402860c8b1f163c6d887cd13d136ce2298545095536c63e9858e9b5f07b45cb4d7d8f5e2d6c39a8a208b1f163c4c2858f0fa226526b9c8710ab1359e30e861919c9358601a8039121e07b41294d5d8152029c3ba472587f236aa391c7230e49340e68181ed129535660c681b29a83118c25e4d2b9a361dfa5b4c1c10b5a2da267dc03b006e165a650c7e700952d962ac806710e90f1618583c51a55204e234870b19b1195637e86628b1f204c32a87d51992163c5b289e70bfa0c2c35e8cb51526328456187b1127623fc4ed896b0e7a33ec4ee85ad19d221fc0cd8351197a26ca43fc7f5148a21fc30685670fe234c623185dd0afd33ee47f893b06162a4c3058601148a159467487f108c61e1c2c189e101aa33ea650c5fd18f625ac6ae89dd18f316b465e4b659992279c1858cb515262cb45b28ac30f621cf449d88ff1a62276a5b2c6bd127623fc4ed804719b632822c7c39d13ce22f449e893b11fe163c4b587b3167e1ebc63c83f107f60fe439787350e76278c3fa880f16ca11fc6a089dd0b5a043c1b2823d0b4618746834b658d221e1c36c458f917624ec47f89db0f662cfc3d783fb07f21cec6a787f5101e20742c7465580aa0c2c3e8891f12b628bc4fc8375196a2d946b3897b0382195450385ad16d2270c1fb83511922293c10a8ac303360b54399808b193e20d405c8d588cab0dd465a86bd13f2236c4ad891f0616182c30486011ac21ec454f87330e7a1fd452288170aca33a43bf87f10aae118c2bf84bd0b06144c24080d519b219540a781d5075d359e1ba8cb50d7a236c4ad891f008e2cb466d8ca10f621cf4698c0db160e06443fa8d15903a06ca66dcaa90a6e130a650c7ad1952155c3b7851119b92d964fc8a2f11b6256c48f805506161ecc59f87af16b60fec1fc89c30e5e1cd439d87f5148a203c40e858f12f607041c38ca1140e16b45b24ca1944a256c48f85651941163e35e83750616011c5968d310366155c0938d730986359c2c781e30efe074c129481399b634543ea881319930dd44f348139b5e33242fe88130f621cbc39a896b13c627742d884a10d32169c108810f1af9204e6d78cc90f621804304860b1b5e332425987330e7a0c2c54989e70d7a24ec47f8812999317f463d89e712d60dd435e85b11992357465e89dc9abb23fc49d88bb1ab936be1b9830b0f0e036c19a81ed13c134562fe87d1145e0dd435e8d1515861ec439787330e6a1cf45128daf12f616c46d88a0709421a642d38211021e32444e14db191b6) (ReplayFast.packedGroup 6 0x1e7272dcac5110139662b385df0b0101ce03988bc9ca7107c1db4e4181aa030a69cc3c11a7138ae14783be9c4b208c0f94e0b8a6e1a026a8c2e30de534e61dc888498d30bb42154c1b851e107c1df4a5783d234e245ac7330f6121363d98ac310090e5e2d9839680e701cc3fec7d311b101ce45a87cb11c21ff41ce8073001a003c00888b10f122374017802d07aa0cfc1b3878b119a0e3c443839111261adc451889b16fa1c242f385e90f3621340f582a31b1a33fc3328777190a1cec3bd8559180e295a426c8a3004239222bdc73314f910c64668011001e003446a870318d101ce008800f001a10c444386bd00e513f660d879a80e722d43e588e10ffa0044007800d0862221c42688dd06da0c24451889b0042301c7058073112208741a9834f168e0ff445284fd0e5e1d243798a4504ee15ec327864d0fb6035467c83350bce17a40f487f08af7226c010877f1a26078c0eb44fd81da0044007800d0f5e1a1c2fe847f1c4901ce01788b50f9623843fe8011001e003421888870af62334018884d11ba382c33b830906da301c451889b00421b144608da100e61ec43d783f107fa13f42f385e91bbe35443f88797148a0ccc554857d097913f66d088a3113600440078021001a1e64591879d0e1e22941e083cf07720edc3f8828f148a14ac302809f02c22202039c7cb11c21ff4008800f00e600343978733114a1bc4379828f047e1a642a284fd013e12ac205862702c20ee42e983c11709382e184836d0df61e643cd85e70bd20f346a847458e8a1fea6a8c8a300421fc44398c071aa21dbc7058e21955215626a8c8a3113638aa426c011001e00344438e530af70e742bd884d108e07b435b836d06120cd4198817507a60a8c155825719b2119c3f380db009529862a28698909b07b41b683091136008419a8331109a3864324864714c121360ba88a300420aac1e9884d0e161fda603c3ff06a2066c3d949218a1e1e622bdc1ed0d6e24842bd4659816e05322bdc36d06121e6419a857b0cb124861b681ed06121adc19887971c3910c645a87cb11c2354472d87fd1c8238841b68c070bb6091c184878f114600440078021001a179c2ef85e91102248444985b51c6e2c4c06d861107820f343cb83350b9e174c59387f309c2058441181f3038e07340e4834f0efe1b9c1f88e59114a0edc295843092431ff4016802b001a0e540e085ad026a047449081610ba538861b68c071182091c18488a3113600b401580210d6a37942f385e908ce38843f88e5f0fd222a402481c10b5a131409a88c5155203b45f28dd31489390660388c10022003c0068e5d1c82224a72fc8a3113600842f380db066a119c59381e71986160a720c30906da38dc61d88a3113600846d085e716261fc43cb8e0b1c571cec7154da1879a368271bc3ff01e60d42705c6bb1146226c01087af0f621dbc0ce83fd0aaa155c5324c078022003c0068e37180e1b343678e0a980f00c40158011001e003401784df09b6154c23f8e41003e12844488ddd0e6a1a944668c070edd39062b28e410b2d39761ca8dc89c8303b407b8e41115138de1b683090022003c00685b10b56224c4628b130bce17a41e68e369cb735443e588e1116a0c24451889b006200440078021001a00bc5be88cd1cb6230435d879d0f320f3c1e686fb0e1e19dc59387f30d8e224439a8c0b19f2330c6db87de9cb72df44668031005e1b3c5e286769cb3228c44d802119861fec0e381c907fa307c61e82d89caf036c4518021163a160c0bc850f1cab0f4c3f1884a9ca71e1c46647fd8ffa3546008800f001a352e3e888dc9a2f1f3c46e4397872e37223fec8b90f9622d43fe88b11a2e1e1446c4d17916a1f2c3fe88b111c20fdc188802d00560044007800d005e345c1b38371067e22a43c583c1038237242d888cd026a16b4460811d1242231423381a30aca15fc2ed8d4b1c29345e1fb83111146226c0108d510f622cfc5618351069e30f40cd808b0ff620d43c588cd1a2e0f2c59387131ca3179c3cc4d1787522d0468b47fd91c239441e383f70622228c44d8b250f622cfc5618d4b186a1ff26e4c02d00563722728c02d00560d9c1b5836d11522364727c5b31b91393622084e29c970f1c5fd4431851e027a217c02d005610c421781349c931f8c42583d09c8f0f541db4e1781da043c70b4e458fa222f2721cc1f0ee93906016802b038216c409b4e3f8a12142c5ae4e3d82f205d45aa4e3b8c122af271cc1251ab204a271bc8a30042159407b8b5f06a2374c6ef85969c6b0bfc1774e338f962382718c3c70f3538be118840f06c538b63e588bc9c5730f45224e2987fa30f43d84e27851e1bca712c5910b52007a711c5770efd38861b388a3113600440078021001a0e3c1ca88951126379406d8b27066a079c661877f1c3f19742c14e1d99b207b470dc57d066919663bf86590afd386635b81ed0cc9385e67588c49c2b174c4404e0d83da228c44d8021102638345414e138c8e19243ec4e1180e200ac017827104ea0b741824d3d805a00ac69e4e0f8ef2160a706c6470c92296a705c8cd1c1337744484e0789122dea702c8e10f9223b2701c2d714c9380667c81ef03ce37fe06e8dfd88d2118452d4dfb8aca2d7a6fcc1a30ba537de016802b036a042c09a4df5834a109a5cac1ef172937ce38e871b00f5)))) (q (q (ReplayFast.packedGroup 6 0x460d1811a801f18045ad400d80622334010839700e60044007800d01b623b41c4838511ce221c35b81ed066a0ce43bd877d061619942c082ab0f2e395a04fc4ad0b5101be2338d6e805f17943ce402d8c0e1eca015c11706c9008645e8e330062233403780210022003c006802d00561b34704402d917a1ff4008800f001a221c01888cd0d6601bc3848397005a00bc5be879b07820cfc44a8e190ef63872038c103048101be008800f001a391446e402b80622334039802b0022003c006802f04e208d41088ad911210086008800f001a0e344568021118a22f404f807111a2352c007800d002222f401888cd1182119c1cb8b5d00e637dc016802b038204d470b85fd00de22542b2843111720c2c5428e310cb61dfa218c03100e6101c5f886d880df176c037802d0022003c006802f0f120cfc1ea88dd02ca177c70a409f8062233446084670022003c0068021118a15942c1802d005e224c06d889a804300c446688c1115a1a6c008800f001a0e3447388bd00e600b4017809f1a7a224c3e588e11136162401888cd08ce0044007800d01b600842c180ed0ace396a04fc8c1115a1a6c008800f001a0e3447388bd00e62ea41af835d01da045c08788931c66162401888cd08ce22f4037802d0022003c006802f004222c43c4833f07aa23741e0816508622d043cd809f0df6040e1758d50804300c44668467072e01cc1a088a30042036c72f85870b06048c28987790ad63a040b98a83020607bc3f84ba98062233446084670022003c00688bd00e601bc1f88407081e10442098165013e23843d985fd168223743c48895175222042f785d29753159c2c180db0b5a22a25a0c0310022003c0068431156622042b388d98bbe15fa217c56d085d0e3645688c1117a0e5c007800d00221e1444a838d110e00c446684670d36236466c80dd01aa1c3470648d983da2ea43bd8a82915b22b446c87d311790e36008800f001a0e32456c8c100622334039802b0022003c006802f0d6a2d044568271046208d4108889115b22f7c3218dbd11c21224341835f003e1cbc08b809f0c5a1f025a0cb411181345e39f87b088b7116c3238666968300c446686b5005a0044007800d005e119c5a08cd911621e2419f8bfd11b92d0601888cd08ce0044007800d0e121c3446e8789112a07b454187790b06035406e8e0c957303b4576442f8c0216521c6c38d112200c44668011001e00343e787c911ba37744704397801e0034008842f11b2381445e8397001e0034008842f11b21e1444a8031119a01cc0378407081e104445c8165013e1f3c46e83c7164a2d042ed85df114a2ae44404397801e0034008842f11b21e1444a8d17110e0dcc47683971151345e039842f11b20d9c01888cd0022003c0068bf11a7222447088ddd1a2d36f6015802f04e2084401888cd00e6384456c8e629a7300c44668011001a003c1c688910da223045a4878111b90e36039802b005e1b2c1c64b8f8aca1dfa217c031119a0d9c039802d0022003c006802f171e23442178bf1110e0dd444d442f917a0d9c039802d0022003c006802f07e2104c207841111c2027c3d8872f1a720d6c11a888706ea0de445888a9085e0cfa69cc07306c21a64076847f09522314609c5650b2d2e3e45e878f006223341b3802d0022003c006802f00e2224c1bb889b91621e2419f8c1311b901c6039802b16d237242d88b8e806336f4008800f001a1e1c46e878b112a01bc716809b006222040b385df164a34e43ce40318022003c006878711ba38b404e807109f200c43cc85db0d17184c2e74031801e0034008878b112a1e1c46e8e2d013a01c473c83cf09f2368473d82111146226c0188021005e1bec38787970cee1bc43f98cf90d361cbc34588910d063a16326864f0fbd39e627c879d0f36176c37d8e6d8b9e23562a786f080e336f4008800f001a1e1c46e807111aa0a5437f8e6d0f3538b6008800f001a1e0c473878711ba1e2c44a8e2d11c236844768e7b042201cc451889b004239e42f485e70fe23a1404f82c3047a22443528735153e1a1c6eb87ae9d0b0034008800f0f0e23742ef88810bb623846de878b112a01cc30b85d302c2068c45c835f070a163a73cc00f002200344768e7b1b7a1e1c46e878b112a01cc592879d110a0f0473683b905c6027c5ee81611cf139fe3aa86290f8139ee6de800d0f061e1c039836506ba03b47168e7f118a33ac2fe8e7b02360e1c3ea4e7f801a003c008878711ba38b44708dbd00e60d741b3836501da1e2c44a88a30042043c44980db1b42048c73f85e90bce1fc440d8e8383663a060c781910f6539fe008800f001a1e1c46e8dbd00e60d741b3878b112a036c451889b004216043ce879911da1df41e7870f16160cd459e88869cfb0e1c45e4e7b8022003c006878711ba1e2c44a80730216068c44980db163e39642ed8e14860b0b7c1824dbd87e20044007800d0f0e23743c5889500e6228c44d802111da104c20388e11b7a22e273cc893110239de06d8e589ceb0e1c739c10f15a939c608785ad158939be20e87c09cdb003400780110f0e23743c5889507820f1c1db88849cd70dfc45e4e69870e070421d4e678bb61e625c7c8c1005a00ac46285b50aca12240e08b8f0b2d39960dc86409cc7104c4704e61862a15ac3bf4e5f88ce383c58d4e5d8bbe) (ReplayFast.packedGroup 6 0x21da574c3771626036c5744b8b82f20cca12fc36504be0d7a5b7c16307791c0e38186649643178c3cc4b0f879e311419c4abd8bbe1e622bac6b10ae91ed60b185d68b33304411f41e5819a160205dc1e5128202ec6cb8e450f6a34fa05dc59901da2ec405680ab011e023404880bb019a04dc49487b5161e036c6a647b58b3203b405580ad019a04dc4948b211c8a176c58f81218f1624c205dcd91024216640768b8b12a22c84363892d157a2ec432b88e5011e0234450809116b61ed45878d4d16c21f7c3fc857101761dfa587cb0f1269084e17a821304a92d861868d568f6b16640768b8b12a2048459086c7125a1ed455ec0ad01562d823dac1e512822e2c4a8812116422af45d886c7125a1a6c2cc88e501422dbc07a80470ffe1cf417a87b505a609525b7c93501da02b4055892916de04f25d8cb8b12a2048459086c7125a166407681e51282239405680ab0142228407b80fd01f624a409e8137019a2ec46f68d97157a2f4c5234ded8b3203b405580ad01ee24a409b80cd1b23391469fc5db16a92ec61b78bb097a70ff439e87b49763023c0468091062624f41c88d571a992e961fe873d05ea086416c4b218b3225345e98e4503ca2c844a04b0f8f660fc40768b0e964303b405680ab0aca119c2c18b21019a24c409b892901ee24d43d983f1161f2a9c49e412183ca25045c589510b3203b45878ba5129a2f4c35a8e4501da239405680ab014222842b284670b2615fc2c1847f090203340bb8d3f026e24a407b8121126a13142858697042208d449687fd04a52e965c58951174a39143d7872f1c8a36425d2c59901da176c05680ab011e02340488b55019a04dc3c58929163e3532590c0ad015615942c180cd01b62e92587c0ad01562c822cccbb10aca16640f289411716254447280af01560284047808d114202443d786090c0239142cb89490bb62f4c2f7857f12ba115c23187990f3a1ec437d83c1055638f41f88ddf07fa19dc65489350f1624e449e83b7161e23d25d8c59917162ec26c0c13f027a031408e4bb18e5e15944a88c0f0b2d16665c589510b321b1c496869b03ca250447280a1011e023445080910aca165421785971146182c72289490bb617bc2bf895d08c612d43ce8799055638f43f88cab148916665e98e4519d507965c5895111ca02c405588a1096637b44a68bd31c8a395c34d86cd125a2ec42cc85950f5e11fc3bc85710ade1cec26b849108ae218c33381e50fb52ec65c589511bda395c366892d015a02ac0768bb116c30d9c1bc8b60976303b44a886cd125a1a6c5e98e45129a02c405680ab176224a409b8e27126a03f407d8e5b08ae360426b4e5b819a396c2c14e27815602b409b80cd027a1b34496869b0162023c04680911cc60e0c26b8d4d08ae07b47134bb181da25445e98e45129a02c405580f701ea03c449a8e631762135a731c68d16b20d925d8c6cd125a1a6c22b87af11ca0284450873d0e76291468d86630cce1c240f68bb112b9396e47280a111421de42b787af0cce1cf439d81e5148d395e6f680b1015601b426e84df089e11ea722c0b1015a38ce2fe86409bdb2e2c4a880b101561b1426e84df08fe115c2b280b1015a164c2fe86410bb615fa590c367027a2c844944b8b96e616245c58679016202ac048869b0d5637b44a04b8b811a023c0488601129202b42fe80b10c8215942f7895d0bb6182430588e5014222842bf8457171616043cc879d02ea144415587f1148a1d2c716c68705a61ec2713c6670ef60cd26f6c4dd1bda137a70ec08b105a08925f9c0af015a2fca70bc71b08e23856378854d08a938462038e1102fa2942708c78b00ea101c1bf833f06ba0edc1dc81dd02f6082412c843a87bf0f7c1db4e0d8dfa1b82704c9b113b22ebc4e94e05803603a2700c2910ded37de1ed83dd00f5299e37482bd14ce2fd26d5c2c91b5537ce3cc879d0e1e0f2c5934b1188b215f419c83330552072c1878a5a8aeb1bf458841878a4e061c03d45738ae615d20b5c5c11aa61ecc29a8195016e05ac16b87f50ffe291440b87df1a36053464cc3170efd171e2e385c1032a05bc64c4de78ace1dfa6eac2330d252d163898b449b970f1c1e68401104e2c9a6e4c935002a004c00b88e89b7b00a401386689b1f1a4c348849b0476010a6b3ce6106261f7a57ac3f7149e0d3c3978af4912724a400a80170026224a6a8c43f1b1d00360068de69a7b00346b34d39801a372a391c00d0e45342e0068df29a0f00346834ce5801a3392645c00d1a1530260068c8a812b003404a4093801a024a01fc00d007d025e0068096808300340204043801a010a484c00d121117de00685f697eb00345fa45f3801a17ca03dc00d00f529a60068a688e3f003438f4ba9830e06041dd4b419c022d52470c6010f5d23463668696919b05fc0b248c58e5e1a62460c2af052522c600688b0917b0db41848330917314bc6ea48b18e5e1cd44848890915b073c11348a98916139e273844c9147165c29b8594913703d42ca819102451ff60f581e514b510c62b2858303da040c230833506721dec1878e3d0cca1f7c15587f2872f0784604438d870a101c5f84389801a010401f8309061623a45e688848207079c186833480e70e141b14021822e0d7a006c0730042003473e88a880631d4c713400d80e600840068e6b1161)) (q (ReplayFast.packedGroup 6 0x1dec6b34dcb879e372a2c7c2470b1d08a63d582288ffb009c3fe4e0d8d5a2daa6f7c03b1bdd381e18d858e967b009c59e44e989d2385a65fc8cf197d380e3228e0c90271acc4094c7f8a9e31fa642c6c119092d2e3258b4a91e31a8c47845758c8a15d245cc0a91171375e01d8dd69bc71d3c34c46dd870a38ba14fc29f0db934461718d108157151405548c183b623026ecc0c91bb1364603480150026005c4484ce580d20054009801711d92bfe57f8cc0802303240084cc180d2004c00b801512112b360348acc98a300546724c4583c22f4e22b8676977f0fdc6484bbd878222f25d8c0cf066902866d580a088eb114423a4b978d4e381a5c0c41d06b92d3e087838306c12c663bc85809547006c0b24a898fe222e253bc0db06d60cca4b0c2a7054609424aec211154525662b28a6c92a333dc12784c4928b076c10449419512135a49ec1e10b0e033419f493985221bca49ac22d06b924c600c80ea907f20fc17c492d985e15fa472c30906a5228607981269007089c401883705f1178e32481c70cc916ce3578b9685e71d2c3d882d3015d02ee1e48de281630a9c53240af8c861a0a056c70d164d02ae22984ac81431cf43ba40918ada180458a408f8bca178c3f8408d89122fda035c01902c901a6034806b016202b4047808d012215942b3894514ee25242d686110c8101a61798b1912c201ac05d85b312b216b44a28b4f12ba24f42d88941157e2e0447280a1011e02344508091015e17a435d8bb1177a24d44988b2710022f4c49c8407177e35343fd873d1b561ec43ba82d300d2165c24484b912a22fc4496837504a901a608f80ad015601a407680ff026a02cc07542f380d602ec2d98959163225842d6894505e62fce3d98595833216525e9c8a101421fc44728ca90e4a1ecc3058a44926336846d1893112722efe2038bf2977b1aec55f88e5014222845f28bbb148a1fc46d0871112621e6c1538cf717792ec647280a1011e02344508091070e0e4449a8d4d17ca2e6e5dd8da114c902be58c896100d602ec2d68945173618243058b1912c201ac2d68945170224f45a7895d11ca02bc05088a10f321e7415583c11c7a2c9c3fd8bbb0e4a24d449c84071cd12e6e5a7895d00d602ec2d68945163225845c088e50142228471d87990f3a1ebc3d98595055638f439e819914c902ee5c0893d163225840358b4f12ba02c405680ab011e023404887d312b202ec4a28a7716d2190462289350bfa25242ef8581019a04fc47280a1011e0234450809106ce0e446a68309180e1e746d085c10f5e2f4c1e78cc097032d3c4ae85e70f322d3c387895c925317a43ce48778bce118c2bf42f396322584035808f011a02443058607128a29dc4a485ad188903d62e0879909c21bec378406d87e22e7a035cb9b125201ac1b8893d10ee24d2035c78f169e257417985e70bd2176c03585651252162405880ad170224d45af85fd0c8216d4259806d0f2e03dc45188e5014224f43e5896101ea2ec41518bbb0ffe1f943fa87eb10ea20742ac81b30eee049c35e804c97771cf46284bb191ca028445080670fe221d452285590e7a36ac3b9406d81ee165c5af8b4f12ba0284450879b00da374c53787111bbd01b61848931169e01b44ae4b9d8fca220c3074b8190ee24f24aac0db067121de3c78b4f12ba0bcc2f385e900d61594494858911ca028445087cb12c202ec55f85b5096621dc4aa873d01ea29143fd87f110e21c44710879b16730a8c3bb40f581ea182c2ca4955969e25743d7860b12aa2cae388879b16230a8c3b8495591ca0284450894d80ce1fc443a8a451c4236ac3ba4877815e02ac34d86a50d7a2e0229cc53b0a7114d63a587b085e701ac4948b4f12ba2c7c5df406d8e122ef2035cb9b125201ac036894c82431c2455e406d928a2d3c4ae88e50142023c04688a1012201b42fe861b0c2225844a485df0ace16042bf87af08c205aa036ca77128a2d3c4ae80b1015a19042d589410e12119c35a8b1b1cbe1e6c3cc86690c8e19242f382a7167101ae4948a77128a2d3c4ae88e5016202b4050808f011a2284048806b0b5619042fe861b0c2225844a485df0ace160406c857f1cba1e646a985c10f5e1ecc282853480d724a4090806b128202340478091128a2c445958b1912c22d3c4ae878b1a9a0bcc3cd879d0e1e17a403642f3969e25746d080db011a023c048894914ee239405088a1079e0f1c49c85d30b9e058c5ce82f30f2e1bfc387858112aa2c9c66184fb10ed2e763d78b5b0e5e255437984fb17612cae5a7895d0ace177c5dd4b11969e257447280a1011e023445080910bfa186c30889611292177c2b3858101b215fc72e87991aa617043d787b308c614d615581950a6a380a036c8e5014222845888ae880d701ac1e086fb169e1e6c4ae406b92521bec035806d169e1cac6c88a77128a2574047808d01221e2c6a680db1cb2252430885cf0dda2e743d98e3107e22caa090c92906ee04826c8cb9d05e725140568a77016217f432085ab12821aec6f68b4f12ba1e642f485df0bce36441794ded8a5e14ec3b74d91811e0234048819b03221e2c6a680db06ee048a179c8e501422284306887d11061fc43f282f30e7a1dc26abc4fb0b9d28f63638a3c9a7f1a04343864f0449311605880ad0c82184405d894490ef071443b4bb18522) (q (ReplayFast.packedGroup 6 0xed475f4a6794ce26343568a1694cf1a7c35b898e80d301a4533418780d2061a006c069001934f60348d3c9a7301a469c472380d21c8a685c0691a15341e0348d06991701a46454c0980d2302200ac0690029004e0348012802f01a400b4c8f80d2323a2fcc0690bf117de03485f697eb01a45fa45f380d217ca028c06900a1014e034805294f301a453c407b80d201ea534c06914d11c7e034871e9dd30aac7244ee79dce28743c08a1a9dcf1e1c3c18a2e9dcb3a8c4d5878b14353b8e2b4856b14913b8603483b707720a240ad807a9dbf0cc419a866702ea14443f94edd94262aec5194edb8c861a7c33147038c8a1c0a76cc2bb04193b5e034826b151e014a76ac38b196d350e03480171a8537de0348df69da70afc15e833e9da301a438f86f29d9f16842d485af0231351603480171a89391603483610d2e39143494ecd8a92176454b85cf1d9706043d44ec9883e0edc17387c0989306b46244ec785d608fa762c6f70de20b9c1494ec180d20054009801711093afe17282929d6f027414785009ab717c42e94c97803a13dc14a46cb80d213cc03d85f102aa174a0a1c6cb0d25034e3f887db01a6050c0614a8f8d9a2a3a62cc11506c922560fd8c8290ff1d6c3e047a983463a4a036cea3135624bc45788f307e23ae44d7806d0a5631643c389a50f52151c2a48545192e26842d485a1112a26a427c89a30ace1ec43d986070b5616b44cf896508ce15fc2f08d5b0d32269c321874b16362d5c154887e9ab703b41f8821106b626641b88354992f01b43d48eb9135e0fc455d89a309f222d44d447a98f523ae44d783f10f621cbc3788d228f5331643c389a500da14ac75189ab1d7226bc1f8892f115e23cc37d8d5b1d6e1ea44d18abb0f6626842fe86070b4216ac2d6899f12ca397c58d80d10e7a325a3d4cc590f523ae44d783f1155a173a75bceb9176626ba6adcc590f521bec3c389a500da3ae44d783f11d4626ac2a585cf13462aec4d084a9093a269c4cf8643163531660368eb9135e0fc44d687b30bfa356c37d87990bb631644d48d17134e3adc25485451342173c55d89a29d6f3a8c75c89af07e21ec462c89a91a2e269c6ad872f0d2219ac3c64c59935a3ae44d78d5b0df61e642ed83f10f6617f40368eb718b2268a75bc9ad1ab63a9637d8abc9ab73ae44d783f1135a1ecc2fe87b10e5e01b4295892f115e23cc44a89a90de213e42a289a31576181c4d085a10b56356c4cf48959d7226bc1f888b48e0f1bfc4d4406d9d7226bc1f88ea30e0e268c752806d135a1e343d887990e5e176c76281a51a9a2b341728ebf0de6348a036c0691d4a1c1c4d1806d133e3a8c4d587870bde269475d86b519ee2c6c6a68acd03c2191432182ed05ca077c4d489a71d8a1bcc37c86990e3e114c0ac88949d4b1c1c4d1806d133e1bec75287870bde269475d8d4d05da0b94379857513513a9637d870713463ae44d783f1125e23cc4d687b115861ecc39785fd0dfe1cf44d486f305ca35340c581a50fca174c4418ec70c191c1e036899f1d7226bc1f8892f115e23cc55d8ac30f621ecc4d085fd0c0e1c1c6a681a90b5211fc7528eb7135a356e7608d5a9d6f3a8c4d58787134a1da45e54ea59d7226bc1f887b3157626843838eb70b5a259430387b1158624bc4798ea51ab52f2e35a8bca9d4b3a8c4d5806d133e24bc45788f31d8226b43c389a51cbe2c6c0688d1a8e0f3ae44d78ea313560fc43d986070f621cbc5618567157601b44cf892f115e23cc16182e5148a1ffc3f588651d8226b43c389a50d6a119c2bf85830bc221fc3838cf7163607ac32386431a361254068804909811c1e37d87071d493b062b385df1cb2397443b8799055605d43f8406d9d8226840368eb9135e0fc455d89a31d463b1c76281a51a9a2b341728ec90f1a1e7c75c89af07e222d47524ec99d7226bc1f88ebf0de626a468b89a70d8a1a4a75fcebf0cd61a4c4d34ec59d8a174a763c0691d7226bc1f88abb134624bc45788f30bb617c42f785ed16ba01ec4d682990f621e6456187b30f3a14443058e3d164e1cf43fd4ec59d7226bc1f88aac80db3ae403689ae9d87056c1de4ec19d8635340d681a90b5212847604ec385da0ba468e8ec1934e3afe75c89af07e22a7a75bcd4d1d6e06a42d14ebd86e2266275dc1ad034a174a75cc7cb133919662e285c1032e196259bc565166d3ade30c861d1a993ad608980929d6706a40654eb187ee0c441ab4eaf820a024a756c231161502fe05f814c9d5708bc1384ea9847a1a4a751c7851d453a9e15d83b68b37182c3d981990b353a9637989a89d471f4c4ce4ea18472077a635c64518d53a7e4cd831113313a7628c84fe9d37273c0f689829d3306a42134e978bb2173c0c081649d2b1c244e74e9381920592748c7991d1f1c244f04e8d80d2004c69c4bc38c862f0a745c10901d604fa744c10d0b453a1e118835c9cfb01a41478bf49cf7105c4f44e798c5a39ae24e85a09cc701a400a80170026237272dc4b11caf136c26e851d08f539160d48a789c5f013c13a4e2785d6314270bc1170b4531460348c509c0f01a43178c8f002a004c6e48041007e0d9257ac31115e921663bc885896f31c245bc458f8636163a114c24704512c4e1bb8b1298db1eac7034bc98db631b25cac36b17911d7e3838b948ebb1d7404e875e9acf) (ReplayFast.packedGroup 6 0x148c23e84d309a2113c22885db08ae18a480383f10b421f5420480170aa21cbc3d88ffea00f1a6c20f8ffb002e15443ac8bd71f2e198c802cb5d13fd3ece5ae8f6e8c533ecc20f8629002d400e4dd836d1349400614486f69fff2d745044ffd943e2e245194f99835a3e62677ccef13fd3156314875518a93fee31285a09ff311dc7fbc66f16113fd67ca82891fe71bcc37b84f90ec93fc65ae89dc9f5b28a44c98a231f5a27027f7c6ff137d1ef633787bc9fdb3f0c5044feb86de29aa556c01b09f62ab27f4c5f100f53f9e2b28a068c7318e42a84fe5964a3f8e59189a89fc3272c07b89689fbb28ac4fc8a07172e28927eac1df012931fe2a780168f7b1ef423b8fdd0b923f540d68b09003a31fc00b4c63850e318c00a4fdf878e26727ccc09b034a2f542ec47bd88ee1e8423b8b0907da0fc422b869b0f7a3e647ee465597ae3e9c32a4fb38bfa3eca7eec47707da2c2400d8aad955a17627d3cf970f313e865ae8a068f7b006c55687bd0bb12ab60c081a502c911de3378fa71f4211dc1f883ed1f221ed42e78fdd0de21efc2a7801715593f761768a4301293f6e0098aac9f4f19bc7d084771f4d3f6650d8a31145e37745114fd793760dc44b94fa787da3e447ea8fa718fe173a7d3c3ed1f4d3f5617686f09f4319bc7d04aad955a23227ddca711f76173a7e9c0130a8e1ed27a4c9d514523d245174fd1945a27ec5138a9d14113f3e51589c3144a2ebc4ca4fc793b23f1c5194e0993a238244c14fcd8ec63302691cd23135d11d628b84749e933d244d54fcb93aa28c463689aa9f931ec44ec8fc7945a3d244d74fc593ae28cc63689ac9f87272c63689a0800300044534fc18dfe28b27dfc9e513ba276c5cb89e29f7b02742134fbb97aa114404b4fb99d36266a7dbc9c506da26ba7dac48915b53ece34d83f11ef93ec6064811a9f5f229459a888c9f5b08745314fab9472279a7d4c9d3139e2cd44ea4fa78bae243600b8013121a11ea7d2ca1d1456191432a4fa19f421e041f685cf0f7a17f41f884570f663e8e7bf8a309f1f031c7c74fa187da173c3de85fd07e2115c34d8f7c9f3f03246ec8f8f027d3e4e48c879a9ef311e423e801b12191346268851d08f93dd6263844f08f111de7ba8ebb002a3e5423b467383fa0b0223bc4771eea3aec00a841f17aa3e4c2e744779eea3aec00a82e5159a11dc33981de88ef3e5417482e503be078423b8f9f07e2115c7bc4f7f943e2cd4516447785da11dc2638c8088ef3dd45ea801d1efe11da7cbc9191f2e28727cfcf951eea2f543de85ce9f3b0a2c0ef4f9b883e108400a4f998bfa3df27cbc6fd14553e4e20485fd07e23e4a7cac2ed05ca1bca7bfc0771efd3de65eb869b0cce3de27c9c7b313d53de67bc8a1e9eff3dfc7c8c1ad034a17427bfc0191efd3e3e0be816495d70c2c5754f8d934e26844d48b97133d3e2e4f28f4913393e2632586829f0f28bc5158995138628947c2c7310c9638327c1c56513953e064f186830c9627927bfc1650bad175631485d49efb1ecc7bdcc6f14653de65eb87b10cce3dde50c873f142d1956515865514392f5e5eb8a190c96285a7bac66f07da1a2a7b9ca2b0b6628727b8ca2f14562cd450e4f6f940a27fc59a8a029edb0fb42e74f6b8cde11ea7b4c36706da0d846e44ddb82b6060c1de4cd39bb61dfc1fe8cd29ecf37744464f658346032408e4f63944a177c5064f618d3e02ba7afc3f307ea2912102c205071e0cfa7aec7310c961a94340474384361d0c3414f2d802a3cb27adc7090cc93d665ae857f0ace27f27abc51508a93d560fc8eaa9ea7013c2d8813e9ea30c643bf4f4f845e3cda794c6910d321b1c11f4f1b84020cfa786c5a10b4612a40868e8c9c0f1b1c3494c8f85d208fa3ddc4250c421f02015c7bb0c5a1ef43dc8e07047a0d94015859f19011eee3dd80191e52323c21184251e39323e79487c10d1e31623ddc7bb0f823c345f48f3d0b511eee21184250f763c6c78e8cc1012e323c7a6c35b0d313d2e1c383629e930f1c6144f4780a609aa7a2c23106c53cfe1c58f3e9e870bfc1354c8f802e128c6474f41846a2a3a79fc42502160d8a79ec4a700853c3608b8f0c805700ac1b28c591e1a3cd401f402b884a00aa79dc4a90bf2106420d8cc09e5f3cac7974f399c4e1a5a79bc6c70d2d3c962548411081e3c9279ac4a70d313cce1c28aae9e63101c1dc4f2f835a153c1768f2d8026005c4644f2b8a9e06b417680149e5304542d44f2788222b341bf840f1d1a0d82792c0151e393c8e3a987511d193c8641187f29e3f0e045f84f1d894e12a400980429e3708ec00a875918bd007e00b8013002a007a78cc381155d3c5e11e8d070b513c563aa87c09e27158c3204f1186f2011c0924f0f88460d72786c7590eb63a32647cc8f0b511b2e30b86ca9e170e540e081388e8f0b7418147458e8e1d126a0ce3f1a813c261c38ad495ef16c45a7810f196e2f7457b8acc9e0f177c2e24f0587ce0f9403d4f038ba6173c0ad84f300f53c061f08c469dff25ac1b889b290531af43b7408f8e4a023c4148efd8e76370a414c3fb1b4620a43fd8df2811f1c946d187b31586181c3fd8a45011e37ca77dc28d00293be634c86930d8a12aa77bc23b045a1b5a77ac3d907ae01ea779c6c515fd3bc61f183e100f53bbe203835c9ddb122430089ee9dd7))))) (q (q (q (ReplayFast.packedGroup 6 0x3e5c7b7879b0f5e2adc2b28e3d157e2f946918dc519f642d283ac281076d40a64f585fd200d408e1eb82fca00f2d6c4f242fd85020bf27b5c20f08a20ecc2fe84570cde40a26fdcdfb12d53356140907505812e0e4d9847986de26121d9cd6d1cda410c00b420f8f2211e4107890d08ee3dac3378b8308ae0ecc28b8ef121723ebc66a90229707083c23c8f6b1cda401c5c190aca00f11dc48690071ed542e670085cd1ecd3ebe1d985cd1ece17f41df8289051e01ec0c190b91f5e3f4a85cc89116e6232285bd0ad200f17341dc43b38bae0ecc37b4faf8356032a66ac62b02c6306c7e94479841e19bc66a890d08f211dc22b8faf0bfa40a27d7cfaf200d3eee07b88e499ab243423c866f08ee18548038285076e0f041f083d71f2627a223cc90d0cde3eec66a87b508f1401e2e785d30a2e056c03d4f818d360a1485583b704220f5c345c68b0c523e02345ca27145a401c7c444c7850a1a2c1db420f921a11dc1078c570062131c14880150f7305841df44c7841e131c337890d0f723dae2e785171ed51ee62fe87b907da1ed23dcc8c911621eba263cc5708ee1ee43a784c717fe12aa85ac3cd14c942ce1e08f929f5f0a141db83e10d170f5c3ea447988ae3eba107c66f121a1a2c22b847b08f20fb403c86cd0f6a35b42e7820f1f5e184c858cf9d047200527d7cfaf11cd42ae14281dea0eb096c17750078e6627aa3f7cc2916461bfc0bc87710dc61b9415186510fdd3fde142807a9ecf0a441df468b9fee1a2a5d2c015110f08ac7ce468b8f0a19bc7b3847b00f224343c4847721561ed444390250faa0f541db868b012a0a52345c3d5076e42c460881db0d163e72443c90d08ee42ac858909308f21b3423d85031eea1ed43c484570d36315c3dc8e010062007c46486f10dee0104443803310ae21b446e85650e5e09dc803904911d22afc5d28be520e942a600a82371f3940de2c381750f39408e4738095012e024c81b5007a0160d941c190a89ecf243485590b10cde1e247ba84d10f6a1b5481190a71c0207e43ae90071ecd42c60b086170ba13d9e7ce822b1ecd3e767ce8014a15f380404b90ad8de2410c3b250ab8cde0fb2854d07b0235429e04a809701263d9a852cddd139d423611e835c921b24343e990a5121a19bc23c86d1211942963c2890ca1471cd4343508da14642325bfd0431cda2dfa851c7c7121b19bc48650a19646229284fcb25135e41c64d3873520e14276699879ca1371f2c4f3509982163a3284bcc7f0f3142563e889e6a12718442e7509197d6271a847ccf50f5d42364f589c7211731b44ce508981ee32ba843c9d3132241b44df508598a23a341b150838dfe1dc263bcc7716b6274a7c2ca31145a289c4cb8f851389420671889aea0ff274c63689a8a0fb032401f507b835641ea346c68d0b513f467e88a30a0f7068c2e85079a07a1eba83bca2713f64154504507198da41c283acd8d14c941ce1e39071949e2662736c4f91cd941be14182fd85fa0b02836c311202f0dbc80b506b9df63f52834c6d720ba417c7a390651dee419e77d81dea0cb00fc020807291ab13e446a5063846e01c21facbd913b228cc4d789c520360fd405b8332a0c3026c81786270ba53d1e1c2801304621b7417f81071e8d417e82e8617205e174a82ec4f90d153f563798e271faa1d9282dc3a9032a053a82cc64d1a750a963ba82a50edd415e1d683ab059e09ea82ac4890d0d40b60098159205934ce7ef89c687eb368c3cd879d075a0ea428983f50fc634ca829ca93115d414612e843aa09f30a44f2429380ea056404a8292a09b036c2c1504b9e4207c2824c58302ee15fa823ccc119022422486cb09121a0fb46b6501181f637ba5eaca09138a37ec4be490d97aa24327b6c0c5007d2f5658483ed2022173a486cb0908ee115c7b685fd0c2a184c3088bd50bae24347d4c6d51ff23ea2486c5fd08ae11ec48680770f5240247d4cfa318ee3ea2822c9bb137e2cd44e050438de20b9c37b504186da0ddc4b3503f939e293c4dd502da05a01ea81ec7351ffb274459f89bc9ecf004c7b34d95943e36547fe4f679cc6364400a8f671e594046584847b07da01dc03c9010a07708ac0ef503986da0cca81bc0131cc6364400a888d206b1c2476d5033940e26b455a897aa06307dc0ef502f81321d9474f502d8eae40ae14186f2a04f057c04947b9981a315c31587b91bc61bcc1718cc09ff3409c7fc50299afa3e8a813c23106ba0d941c58fb0a04b0fb4811c6150b9d408630885a0a03f37744dd501d93c627846ee89e89487290c7d1501b93b228cc4d79019878e0eb280bc3f714d5405677d86f2a0270a1c37b50118bae31c400c8ec49d3f05540af8e9f00f5403e2e78f7d0bad40361f686f09d3f33b40494bd997b23a7a805c35f06ba00fc11b8e8c9efb069c7c74a439efa290c6355009847a0d927fcc0131a7231441b24c6b93ae0fdc4e14a4394860fdc6354c8793ae289451589c30e7e293a635cc6b139d290e52189ba98d731ac4e94a43937e321c60a47bd93c22f1c4f244778cde11da314c7350e66288223bc7bd1ff2290c31484770a46176c22b869b08fa1b243c08654a00f184c2a846298cde18a27ccc2e505be0b0263fc6ff13c918a63de8ff90c52290e22886f71f2a290c1da85d9035a31fa314c4770bde1ef47fc8f9908ee) (ReplayFast.packedGroup 6 0xf5c15983b68a3f3f4c53842858caa294a0ffc9f90912281a0bfc787041e05fc0ff82851122232452588d50a3e3e540d68f2c83ff380414888e709e613e437981ff00f61d940ad8f951ecd0a160bf828511aa42b427d851f07e23e540d680151fb5147e46a90ad09f617242798faf216d0a16107817f0a3e224452590af050a13cc27c829103fe1bcc781807b0eca3e545d44a4b82c60bf453885d91fea3e5427984f900f636d40094285841e224404b80950eca0a14379489189f61154378854d2159147e47388910a3d239e700829103be13e437982eb0ec922460b182fd0bb20fc47ca84f90f62004c2058cf48a3f147c27c8e15012d147e85684fb01263f54142c28916cd05fe0bf8a33073a0a14275c78b135d0a165168a270e62192c7e088df12be1a6c5918c291b4231d437181790a0e1fdc41a8deb14c505fe3c5817e840f126422a417f8c52081c5d9817f050a147c27581fb121a29c447384ef8ba6173c0ad84ef00f513ae00682fd02b60584486807b0b9e13bc2758ba511cd147e1428a231452192c51786ff0c52312c1db83d713cd0a16338828502fe1b3c314875d041e1a6c006815b02c201ec4488a4b076e077c1e082110456005427585cf0bb6147c2a8847f0f3a1a1c5124a4b82b601ec0b0828b1d4e0052448c15b00f6058417e8b17076e0f044488a2514562374277845508fe2dea448c89114960252448ca4b1132025c44888a5013e2a7400f4a4b89de292a58bc15b00f60a547bc809496072dec515428582fe1b3c10782031f020a141e083d7209e27a2525cb850b9d0a16158816102c61a6c1db827705020ab45818a4b04be34e401f84f50b9e11542ed82851f6239a484b4a4b82c2058c3148a4b0f5d2c0e5128a2b13f2398c46e8a9d09ea2c0c5034a4b8c521ec40ce8d5d0d16245c4698a21135222944df843d002e2eec605852b09ea1ffc2e787df0bb633e2345c6ff16461b94263c5db09c2173a17ec16314e20ac4486417f82fe081e2fe8d7c82ff081c0bf82ef82c20036158800c840f18a45d9417f85fa131c47a83b7077e05fc1f7807b040e076447a86d70eba1a2c00a843505dd1a2e1078fa0898f23d431482bb162d0bf636b820f0d36131c5118a2913ce1a2c17e8a4b001a056c03d8ea71f3a3dc61088a629d4f13ac7a54a4b87ae304485542fd85fa00340b1815b1ef6239a17ec07900ea0ac417e81631496350a345c4071f59131e36b8629041e1a6c5d984c7001a056c03d8ea7038a3e8400a8f9d21521ebc161821118223e1c649868b07821e743d885db033a158421b85b10b5600047b886091f4630a45104fa38d0e2d1c341803b12a626444df877b1be21ffa21bc4370c813e862ad84eb121a14a2753c629176600347d08ea6801b00341dc4fa182c6056c04a8f7b80f63de62778f4b921a173a753cea7052a2b82263c6d7041e01e403a84c705fa1f52263c62917660ac40b184c71d4f09045258d91002e3a346a288a506ca192c7068dc89497292c04b4dc58e5e2ac26dac1a91b69350e0098d429b6b06140654cd58aca2e425b3c90d1e052a967ca8c1c921b17b47f447bd9d4e081a337c0ab0b51027e00b8e8d013d085e2038f4a83af078c186821703ad195627a80968c6313d400b43ef85760fba142c5d902c60a141408043094611422fac63b0b41114600b81610bb1083e10785ef0c62083c29185db0cde36d46e2890d003611442ec81810f52059455284571f422df480244d38b4216b45b344778f2219bc10785230caa11f42698db50bb6115c23b8ffb0f8a3fc223dcb5d140111de33783ed041e148c23d86310caa17642fa801b08fa134c6da85db08ae3de433783ed041e148c23d86310caa17642f984d11b6a11dc1f0900102c21b543ae8551002e0bec66a46559f461f1c32a4793a03a27aa32ac655041e148c337847d1f461b4423d801d00360fb431885db08ee115c34d85d90be21ea40b2809b013242b412087930fa63dec1b187bd1f9d195610785230cde0fb42ed84570d3617c403d90010ca93e8e337820f0a4636d42ed84571f463dbc3e58ff09f47083c291866f08f618c42f883ed0bb2006c23e84d31b6a176c22b8dc51ef305942d0809b215a3eca6e2c20f0a4619bc2f8807b07da176c22b90011b8a3e5c3cc8fa09b8b083c291866f0c6211f42698dc498f731ec4f54f719312280450189b7043a3e227b7c63b1ff537166da85a098ef3bd41dd46318c62083a638c54f0ec530ae3098617002d0bf677a82fd00f5083e3c8820e94870e148288b0a841f083c22885cf041e114423b84571856290c1d9866f0f1231c43e289e713c22cd44f24c7188ae35b42eb8f790bfa184c3088fa31f521b347b74a439b8a083c22885d718560ecc8078d6d08ee19bc3ea801b18e205ec03a88cd0bfa007422b8a4304123e8c7b78c7706fe0cfa521c69b0bfa184c00b82ff08760e145214f6f96b641fa615c615041e113c22883b3185619bc23686d308ae17f436c8d6d0c26005c1198fa316eb2dd434c4f6b85c60b9c34c4c2b841e11442eb815b185635b423b807b07c20edc1408613002d30ae6158dc58cde4092615c20f08a20ecc2eb8d6d0bfa3dac6158cfba00e27aa615c66f18561a6c22b815b0cde184c00b82c30bfa11dc83a807b0a0611b436c838d05fe3dec822861119f60e3c31b4cfb9ee2)) (q (ReplayFast.packedGroup 6 0x429a7f6cddd140d3d466618f510fb13fa623085770efe3f9618c83170fb13b0e761815b1fbb0b941dc4fdb819a2d527e9cc870b41331e663877e9f9f0e3c100826a9f471fa47d14fc9870a24d448a90649f8f15c43bf4fbf8e2a1994153879a9f632d143bc88769f5f1bec7184fad81d20cfa711c3231c453ea60fb828705813e8e02484c49f4313ec47c4eb385fa3acc0094ab382c60bf455983bf0c4e0a3c0094f8d9c02300c7c2c4f31de93e063a4848d0d0119ce14386729ef713ec1034f79880e3b827a3cef51dc13bde1a3877e9d4f004c6a24e938a5a1a026d4c5e91b51385667f87b105920b4c128447b88d2179c23d4c8786fe127424c8f27190d383610d874b015d382628986629b6f0edc6dac28900f5248638989211db534ee01d80390d0934be49783751a05337e2f98f0299af13cc2944c7f921e252c4658c3516e3179c5ae85110f3124a61e7892888ef1a6c22b8b7108ed25161578944986b182c52287f1157317a471e879c951b11a43898662950b14cc72648d586fe0d720e1c17b0385233620383b687e726345b589ba84bf03b4553417f81da049a0b7cf2706bd01c63c3878b00e2233436783f3146605fc4ec8a271246237c4af869b135e3f1c185825f1b4638c459286fb0e1e2354542872f0e721cdc3798277203634e40ca816f14c92a164fd8a27141241dc55c808c91ab0e144f5425f82fe01c47e389af119a0fcc51989d90cda38c459286fb0bb622447368b7f09e6418433888d51e5a3e5412f48cd80e205fc513878b1199290e2e985fd19d523364cb8a3313b228c449188df12be26bc1858375078e0ccc06e80d50f362c9438785791b6e34ea1f9c071146605fc4ec8a2707e6091c3c589c5062228c449189af1f6e0f1c19988bd1b462c9406a85790fae1dfa1f9c17f00e228c42db8f850db61e2c1f943f58bd2179c59343f393b228cc4e2899706de368c513831114d60fcc46f895f135e427c1e38e31150a30d438781e31a5e0fd2038c78b00e223343678a230cda28bc0bf89d50e6a290c63f89ab19ae1ec43d783f113ce17f471886fb112219c41ae825f1dee2a3483284f902223d1a66bc38513cd321e48a900a98ff01c40bf878b1e91290e0388a230e6a05fc4ea8a4f13812336038817f13aa31b4345c78b13551646083803e873f193434040718f1605fc336869b073e1a2c25986cf1f8a164403888cd0c2219ac33888911485233663688f3115e24bc7e28fc3119a15941fc83fb157e368c3fd8cdf1be501c634d84b30d9e164433688b7126e27444cd87350f5e17f46d087b107e219ac3388c7f14863f0c038835d06ca03b45fb8a8d09e613e464385db0bd2417c74682c30bce377a643c99b213a2c7c1c38968951b42b45bf85d9013617c4749407180e2364c11b8ff294872354266c5a9099a168a2c8cbd91926164463690708b2323ec49b89d1130626c439a8e0d043a2eec60387af0c9a0d4c34385910a6e2a32345c39f02fe19b436b868b190e19ac338889106821b5c123869b119a0fc412f88d519ae290c3978d2519ea1bc459284f30bb641a2521c2470682335c46683f10f5e290c2fe8b250bb6173c73685d309e640bc7fc48d5822a045c01f906b09f2235474b4d559c62267266bc91f12b628944fc8a070e6a34a46da48cd8f6223341858d24948724bc47989a7133e290c4d04c878cda1a6c4e489d10e6a19ac33888910f621ebc1f885fd04be03b404689cb022a045c4428e9709f241aa63fcd5711222e4e2ed8bc48d171b5c123839f02fe1a6c3458bd9119a31ac1fb83f911ee22cc49989bd133226d46d18735078e38c45928b130bd21ebc2898ca90fe6377c55487eb1aa9290e3048db4919b1ec46928cd7078e38c437d8bb48d1705fc5ec86d7048e1a6c45b88fb126e275c4e489d1133626c439a836d0f5e368460587b11776301c34585e90bce1fdc3f8883d11721fbe17c87748d17368439a8cf90f3a1e641e7870f08ba1fcc6ef8aa90fbe1a0422284bc8b1f12245c9808c873f05fc34d839f0d9e163c3f786cf0c521ebc2fe87b107e2097c3458f8d1fba3efc59285db0ba61ea406481a3119a05ec521468b87f60fe42fe86290d3616dc2c4868b123e256c5128a2b13f220142438b4a8d170fc412f8117022a3f9434585db0ba61ea4466817b148631fa345ce310f3626a41d0868a8fdf18a42db88b711f624dc4eb89c913a2274c54e86ff0f5e1dbc7e485570aaa06743f782cf1009163e2db858f0c52321c8398a4f185226fa3a1c99f06da26d22c7c62911f624dc4eb89c913a2274c4d88a9d0dfe1dbc3d78fc90aaa0ffc1fe8804873f18a434d86d71f8a41fc2c783410e8631b44d3839f0b5618442d0847f1eb90e7e7e28fed0aca3f24656839f18511d0e83f86ff0c5222dc49b89d11306266c325876f0f5e3f240ce8c2916461d0c2858dca9bd7024c476809506fe42125dac3a90f6209dc5da4b1783362c5a6dac4890f6212fc34383f907f6193c70e4d9383ba01c269cc3c706160ea263ac64f1be1312e589897497530c2c5894ba586ea0de44b24b858436364a58bc191024d1ede30587b68e7f260c1b789b08cdb19b423b458f9c12163c4d489a713322ebc4bf458f8e7e163c4c7473fa10e1cfc527858f1301294e59289ae94971cd43b848e79dea3cc20bfc66b02fd195631487b08b93) (q (ReplayFast.packedGroup 6 0x70e0629095038603143e889e283871a6c03886d3018a31fc36a84b3038617bc4488629041a1bec12382fb00c2018c3b8876f15ba2b64163852d0ab220fc43a48918d3601c436984b3018a31fc0e186fb0e3e05a444882fb8e6a2a645408edb1aba1dbc56e81ef0a120bea448c7d113390bee2968b64838703140e18ab30fa218a417d89e4841f1844629420d85f626a20e1c20f041a31fc06280710da622444d3897506ee17bc0e18a0115122ad42b28a4113a20c2c651865d16d929067788ee11f2a3aec7368d90912301c436980c518fe08341078ab303861f4444849418b161eba448ca8911220f04778896b133a2ea44e348918c86224473684b112821cd456e899d0f5e271c651858b13b92506448905f1cda3b845528ff5002a147c66f803d0c6618d426b41c3818a1f4403886d3156608341078f7b151218442d5905f0ba6070c32084c90b4122764cd837712d111de1448b6e87d30b8c0ee824485f7380c5ad84e116850aee13b8a7c841b03143e8820c856f058c04b420d93c6083417d82678dfa2792106c47700e21b4c2d8820d15661b540278c7f018a083c5448ef113c61cd415b83e9037a060c133813e856f1cd415b82bb15b20844135826787164242106cab3018a01c436986d5041a099c23bc6fb13c60bee03886d30b621b5402787350d361dbc2a9869b0c861cd423b894084cf099c0de80770b62013c107889120ba417c17d889d0716278c39a9090913b04f409f8e8d01c23db41468fd485f701dc7618ee11d1a290421542678e3e083c448905d16fe13cc03d905f05f60b041418ce4841b01c436a80c518fe2acc36985b1009e1a6c0f088fd04b6099c44e8075041a2fac37d8a8113c52fae0de813f02fa01d437986f71ab615243b286cb0c223cac6b28d80913b078438f8a5d16fe39b476884f30e5e1d9403d8aa51f2a0a640fb835d012a3eac5ec80b320a635745f588fb13a2266c4d8864315023b7c333846118161f7a17dc721113a0bec76886f70a921d9263fc78901892ace2f780c49513158466b40c5818a01c450f8a330e12289c321869b1b2a2b045598a88986b2d7c4e24ab3818a28cc0388a1f144e2b0434d8d950e12190c49188df12be0c6c3cc850f0fdd2a264d7879b1c461e623f7c79b0f320a9c2f48e491fd22c9a23dc83d0fdd0316038847b142e1cd43d7847b00e21b543698fd90faa2a244ff8a1d142e1cd4259869b1566269406289731b4218244a588cb18fe24a458f8dab0bce1dd43f888731c41031650e873513fe1a6c1ca85b1009e070409f813d018a26946d086090bfa03ac63f85f11b5619042a98774956711ec03886d50da63f643ea8a8913fe285c39a869b1566285c39a8a1d13fe25cc3d883f10c1618242fe8c351c3a273c3928da318fd38761c783d51c223fc417e8fac986b159439a87b107e2252c46589bb207e03dc6058bbb07aa0ee46098def02820c5406880c295670e3c34d81c10b62013c09f813d0aca033407685831826115c23f87b109ae40141f8856104ba3c1421d4a89942e1cd43d785ab0c22162450e8a170e6a243c4a588cb048e1a6c2db8a89134a2acc4b983771b421ec41f88e1d13760c2461d8c349c3b168424c8385122a24d48534c358e6a1ec40ce83770612302c5dd8b6d100a07cc6f688250e1e1fda559c9a50b561624487894b0b6e0e540e0804f1ce204fc09e89bb20060334086830906660f043d88bbb180e0fc4402843b0a560bfc7464a89871e16ac3088a170e6a1ec41f88a89156640fc2d08915093a126449a8dea95670e3c30883d51fe20ee417e8ff3067d2a263d8819d07e20e3c2d58589121e252c2db81c1009e39c409e89bb207e04345dd83d5077220147a1852b1d1911ee3ea80711fb21b4c36a869b1c3a28943848a89156630d44d38a250e121e643cd8e310f5e35f43d985db078205e44e8872f0e7a1cec1f88c0908f60e540e085b1009e04fc09e843b1eda0bfc6158d56986b01c436a87d51c3a1b4c7ec8a250e122a245598a010d361e643cd87af0f6605e439e873b186a11ee4ba8a01119e244c4a7847b19d606640788cbf148a346c7df4c35871e07042d8804f1b0604f2559c611186a269c51287991c621ebc6be87b30bb627443978d5707e22aca61aca25071e1e643d78d7d0f66176c1f8909307da3fea544ca2509661a6c7bc8a010c12253c489860b119e1c243cc879b15121cf43fd887108f630d459cc55916713de62c48a250e12233c489894f0d3616dc3cc879b1bda176c1e08a890c521cf43d68fd3100a269c849819b1c622cbc27989d11ef226f2544c1790ee21dbc3d882a31b56142c5444fd3871e2894384879b07821e642ed869b1bda16ac2c485fd1226253c2db86290e7a417440285d30316066c0c88d911e8625d480d8fd31379406e1b88c0702461dec2be86629e870bfc0e0804f027e10ec2048f8e9c3b38745b94e6184563d0a70ecddd0e6a256c48f88db0c8601c436986d5048e2b7456c847f0a6e300470e487980ce21e42f54e1d9fda1594305848b1cc23872802c5b1200938763d8877f05a6074470e4e619cc22922802c38f0382013c09f84d701ce154c2b0877500f60bc47e74ffb8e5e18442d58f7b156640f42d08915126a010a559cc091566429a597c36d165d3fe614881de9fe7056c0744ff1840207e448684ef14e2) (ReplayFast.packedGroup 6 0x9d413882dd048938460c98bec986b0e2c7a24bb5963e25f2460cc3512f922660098017002a2262106c0e91446230410689d50c961f445178a29140a1f2c5188faf078e255c46b830b123638ec5da879b125236843878ca89c1b0c041018a5c9c1314ec2978772841b03a410689d49bf303742c04df38e1a07bc540416b8ace05aa6f8cda31be5163e355858e9af33a346bc4deb8d423ed2689c5671e0d322e1878c8a87bb0f7470841c38e1a070a0b5c02502d510c655b843081a7344c0694d9382c63aca42cc03b10b135e66288f68852f0dfc14b452d8d3a14b26a2c8b71dbd134e25384d29a83068c7cf4069852201a2683c69f05e508a618d8228843f193c10f4cdf802e387231fc6170c7d1a8e3518e0c9937025c6f54af787062bda64bc6af1eb5322e2b58e4098ff08f46454a418eae290262ec3011f9d1e9e33c87a683af193c0eb4b6f86164062556caad1aad2d861ba8b60950b08f468345058a0a2a125a0c09d192d2a262828e4c8f7f1efc7974187857e061a52ec3951c5d230607489e6843f1ce410f868287d71cdc52240e98f021e0c074417da086230437b40e98fa627a43e989e113c61f1c1f540c7818e05f40744a5b8e6a28ca52ac735143d207e5b7897a8fdf149c39647d7a07e287a3d3c6290e6228b23d2c7d3138d1e8629e87618a2a158a36bc7d313d519b623389fa8be713cc2f685ce899b42944ec43eb9bba27aa1b4c01314b90c1e2b28988852f3c9c805408d8f2202320b2c3691355057e8498df90193173c76585d8815f080c160408d80e21f2c4f3808d0f0e023403887c502be032439780af0b9e13844f28e0313c102be064872f0daa091c0af808d00e21a6c2ed85f305320a5c7d9878900522f5c4e389e502ca26944d388f3015e11842d986fd038e0fac7a8881e852f17cc6f887a50f4e1d8417382e10fae0b02064c6d302be023403887890f821f143d08ebb0ba6173c14b866d060e13343d480c900ee3b3c24c84fe852f01c404687a10b9e13842e987c11d761e2475c87c502be2f5c36981f70c620a5c4e389e51946159436b4297899a04541ad87a9007e01d414b81df0faf07844f2879f8b66278236bc9ff1c061cc45004671971e2772183cbd9060d059601481648cdb026c7de416593c223fc49d816513c907de21187c082cb27745a085b282bf02340af87870da9057e04680710f8a01c40b287570eaa023433685d31aae173c27986e90dde33943d1815502be01ec0fb80928cdb1e840464165811a01c43e087a10f3e35e42e98d5714aa3aec37984f3205a40540b246258a1e38221f5c9a5134e07c4540430793c2278c64d89dc811b01c471087ef011a01c43c58306878b0e0c08d430784861f2c7c542438f96271a089c5ad023102363f7866d00e21a6c04686d7078a19ac338878b0c4a1d5c0898e210eae1cbc3eb8ee105321f2c18383eb05821bbc6c985cf1cf617642ed8aad03460d945ec824313b91f5e00b8ec11b22004c00a801f1a9a2acc6a2886d0066215c1ba8e3107120ccc5c7870f01aa037482c463f9a161ba42f88ecc848735743cc870f0f3a324c4f18fdf048512be3e58ce4878b1d5427c809f9d863d2a046c7ef0cda01c434d82470d9e19ac3c58c5d0c4a1cbc3ab808d11b6247c4ad8a2513ae27e44d68e631dc2296c14c84af140e240424484bf18fe3504343864f0c9a1bbc1089031012602cc3ec87d7078a2c9a046c0710c4a1d5c3f7866b18ba1e2c367866d013e3b8452d84af120239ec377808d0ba6057c3e58cde811b189403887ef0cd61a6c367878b18ba1d5c04f8ee10cda296c25789011cf61cbc2ed8a890f9618fc2e581af01da276c4f1879d011a3f7c4e54e7b8bb2404c8134a89882e2a2475c4a5b94b602ac2ec85cf034637e631d8ac494b716a47b78df8813f005c7138e8d1d8236446a68ab3013e004c00a8f6906160ccc00f886d0066215c5c780d501ba38c4327864d0e221c3c52d462580e21fbc3358c5d0f161f043788f951d7213cc27d86251cf6398a312c0710f821f2c67286251d3e3b840d485d319da176c0498b2501963f6c4e54c5d8eaa3172770c90d0d96173a766c1550ba137c62a68ecc969b03245a685d90a32174a121cab711f6260c4d88d9f171e38f46f841139ef6133474681a30226045c01f85d904861bbc0ef4df19be21fca639c64b18e53b7e49b8e489d8713e447c4c9b8aca326a711c4f912091fbe3f780711c431f2c4f447ef80e21f2c3f789e29a77228c30747ef80e21f2c34d87ee953306840d4813c8fdf27843218a9916fa34ec4e3870915823b6c718850f12761fba17dc2fb05f1387600980150e1222326b2c38f03f20cfa6adc2a71c91337e04983eb03ef07dc0ef825d1f51335e71889c698ff1764809815f11b9314e180843a97d73a543cc4ba998e627925bfc5270b9d2dbe5038b1f13592d9621082fd012522462068890968714642ec4ab39a9a0f1c7604a89964a271a52ec015002e22321a5c68506961dfa337c9d1139627247c18b148c4b18940d481a50bb213343374a41883e302404a42939aaa271a0b2c29302c90ece27d83b29123107c2108ce4907f042401f452d8e7202bc163877083871c2c5938103066a330c3308582818b0a2423b8a5d119101c606287d113d6031403881c30fa2278217dc86b1079083650285651945)))) (q (q (ReplayFast.packedGroup 6 0x421630a8b23185213be2ed83c109dd41fe3e590458f8627a23adc7cb0132027430a8a690eb621fc0fb82e9208a3be44ee8565136641dc18889c6a0ef279465389e0976b109427c8c5716fe2ed2255c4530955404e22b858680570d040154df18026404a1facda307ea37c283ac78b133933060ee823e884b30343a78425198141ce1a0841d1cfe3ea45e641d994ba0764122507188a60322835c9b706da2682820c017208141663f98b270fbe416407d8dd2a0d3053c1d650618f162782157c9e513c6192c4d989c7062219c214ac2af0529417e11a8e06a0b31fec3ec80fb1145414e01d80371826241a828c6bb0d7a261a6e0c22f1fe52b865a689e4923b24746e0899294f72b8453d89f6a09f27dc2338a1a95c31abc5704b4d93b615d44f041f1904207c21e2c3c5169a0d921e2c35d078a0d92822c01b0d32114c74b504180260054850503f8f8a3392717c5650efe193c6bf8e2f19d540f623086b30ffa1c0a766c38f05fe08cc7664d5b8b6636bc6ad50319b5e2782651cca3138d40a635789e08d2b1b3434a5023813202748128c0c9d3b3a742ec4d03925e340c49550198e122652808ca1d15b628927ddca0712f626b44e183771f753af68208ebd12c93a762a284531d39394e1ca8c6489df13bc729500b855a10ea6eacdd513a13f564f489e313ca1bfc3258ba89ef328ac3228a1c9e731abc4d24ee1935230a44d64ecd8d9a09b20bfc47f097205fa66bc6a519ad37564d383c71449335e35d89f295c31aec4f84a7b8d62286a530c6af143924263ad8dd48c63335c4f443698c6213841b48ae1045e1d645304369850a2294484872f06d229ec7314bb7836a2eda711c2331c0d33ee06484ff1d3a01dc3d4469584661a525c4c6b31711319e3a98dd4976b1d447114b439fea114c7fd462b8ea61be2177c62b08420bba570c01d002a12ac3ad8c8094d3107c43f40e98f8e03a23c8cb55140d03a63e980e88287152c2a7869081d31e0404f85fd028603a40b081ad1ece33ea074c0e9013e1e440a187830bfa00545a18cfa828703a40a186c30f22027c5348ae1168700c43a9828f0df217347708f4495c3185c6724a69a052027a105cecd077d050e0748791013e185c7fd9025041629a43c1814294d31d4c14786f915c213ec021420b8c2e30ac009901a828703a43c8809f0c2e40947fd87851f9a09bc5708043089e114c3e6814304161c9c7cb809f13d21e647c985db0782175c160815b00f618d429447cd85c20b74349426f85c60b9c3494143813e03a430b87911f9a40947fd87850466050c1738ae10086126c1738f7904dd1e46309809e873328244d789c5172a25f204fc7d30f221f340748399013e3fd42e785db0f063e9c4f4447786122e3a1f7cbb51411027e27c8751013d0e661cc847701d21e441f744518e06402a1f7c01d1d3a058400a828b0f0a1f3481283b70fa6007463384ff0b9e17642f8816120210e663c884770f9a03a48028b431e7a010c80c84530936176c48684510132409479c87830fa61f3448682810be2176c1db80e90d261e141f78ea314d209be170826f04da0e640294f398f0a08cc3c187270416408c5348ea29e071ccc4fa4ec399e6287a534c9dd13c225644fa8daf130d11de3c88477052203a45b380751d860fc4812840b02c229a41de4ec39f523ce415e90b088ef1e443e680e91e062d9c7618fd5081611da761d02505fa3ce480d871d09f6005c3a9890488ef2d9c03a82891d863f5404983f108ee29a6534902f8e5e40b63d889ea9687058c5a18a7098cf01dc6334b8d8a9215145a94b4396862e32812cffb159a29e43494d93830a3d146c9501f85da1d8a80dc04100861a5a80cc5cf0ba605847fd84530085404e00b80151ef540461f790b084cf099c4f0500b99ee27d279cc2fd1f5200c400b801500863ce2802c6970d220bac3b14f399e72411a7fdc6971c4e1a427fac5490a8a1a427f9c6930a9a1a5a006c161035200327f8cf471e0701e42f68f029fd3289c4fd8b499692287a7eecfaf12f53f6e32586e29bf727746fd89b29fab185c7d44fd386ca00441df426f813202741738e27077e0edc137815b07dd13be538828b050213bc04a4fcf939e27444ec8ddd13ad3ef60df81889f6b0a2468586f69f6715944db4e4d9c9a280253bc30914ed3ebe4ba8ddd12e53eb64e28e4113793ea6761816105fa3d9c0494ec38132026c7614f9f934e26bc4d68ddd1349245e03b80750e59234e469891712a629927cdc8cb121e252c5324f8b8a4e1caa7bdc043007e16a27bcced9076d3da64d689c3061226b44e1897b1eb70dac5b64f4b846209ca350ca25143a190c3504f459fba0ef27a1c1171d191a863508a829e5f036c0944e9d8bb23a742e9417f82fe16a2743c4191d0d3cae10186769e0f0bb43b240ab8b4202ac2e74ee1857e29d257cc10f15f13b7e292847c9d97038c08280ca96cb3b2c5b28ce49d97290400a8f9b1d9529d639687ef14e92f4e37d8bd2919301dc03a872a8f6b1ed44644ecf9aa212425e6cc511d1a2f346e44ecd85620a521cfc48b073d012e3f38b27009607a412b4c1b81f62392520ca4102c6306a765c1611ece2d9604c862b16ca3b0e27d845094831d5c1478a4109f61be2759c47f09a939ee3d987af07e21cbc6044e4d9fda27fa720d01f138538be07e90109c3b) (q (ReplayFast.packedGroup 6 0xda423f84c9084617dc168c7cb05a1108e0d5864086d306a421283691eda11b42b084d686d306a421281ab0d9e007414942fd8b060ade2b3856513f90a4e2b084d71612190208ec1050b62013c08e809b021a1e2c149801d1cb50a4e2d88395023a06d462781050216013c19e8e1c823b04142d88395009e047462782fd05263a3424e8497056e00640838245087209ca149c5b105fa04141ca804f05fe297413981f904620a4c08484990b3e3dea08ec1050b620e5402780e301ce04ac2118f6d06d2136c24b84991d1a047417f8f4a884700740fc878b15fa005415b849d1cad0da67b6846d1e0a01ec1808368820b16c41ca804f0d9a108c0828e8d093e0bf426e80e30a862b4c568811c820b1b341ca804f1eaa16c408281a9036a024c627849b01ce137426d851d084b3c14629807a884708cc17f8272883f096434b43c58ab613621b4c35704e610ec1ad824486af027404c82ff04e62b3421d42fd872a013c62784dd09b606ec28e82d59e0a3c6c03d4293848a027404c829285a3304c162ce4d14110ade01f811d03f208b413842938962006c08e428586ee0c3c5d842778ace28520fbc5a3021a37c20c7c1c7058e0a84401415f831e06341a841458ca21dfa089c5fd16b502362fe803d011a28cc5ad8a2a811b1f442fe803d011a401c516408d8bfa2d6c01e89ea80db19b450f403d8f8e426c089803d09f201b4046852b0f861f2c3d585b720fe27744e3893b117605144f183f510f6131c4ed855f18aa11fc60984af1afd051604e806d0136185473f8427176a315c37d8292811b18540af406d89f21d5430a8a7f16ce17647d082b6807b044c01e81f70c2a03243e1806d011a1f2c4f489dd138e24ec47f88bb13c6339435287bb0e5e0fd41cf8fe50aca23fc49d86db0f5616dc3bf864313c21e2c7ef899d125205120fbc6150192023413b81171be105166d18565156e05141fa40d39c7e07543b740c98eae07da046cc0d08461092036c615148241ca01ec11300da1f2c4d986150f961f0c17e808d01a609dc06484fb01da27a44e389e306220a14746875717fe0fc456682df1fd626141a8836714723bfc139826d021207e401e42858c2a068c2e985db164a2df4830899c84ef18545628a970b5618ec6ab84ac81a727a406989b2828b21ec40488110efe193432787d920ae064c69b81451a75034e4ee89c7127623fc45d89e30aca0c443bf8da307ea0bbc326864f0fb203ec60980d311460a120eac5110a262d72036c1130f960b144d987cb05fa41fc30a8c0d1a320fc43a789c7127622ec4ed831107ea368c40481d50df61c2437989e104ee34e43c5806c83ab271c30a8c0d07e21b6c6aa87990bb6174c0a08df5075e0b0c13d8d8b03aa2d5c83042c58f9626cc08987cb0f860bf430a8c0d07e22ab44f4874f0cf21b6c3d585b713ba271c1b4836714723bfc23c836f05a20b14384906085a3303434d86bb204640944ed8e99034216c463242c58aca0c4445d893b07ea368c177879b1022222c1e587f110720b443b882f9058e0b141ab42d1862214e43a682d105aa0d5e1d7819306ad0da64ee8565062222ec47f893b0ce20fd4648841f042203ec77c8e1313c10bf65208b64855f1bfc382903d1829044e089909a850b19f47af835682271f2c4f282850f9641fc08982af05fa278a157c6ff138e185468c8b4d05271e2c6aa4113850a0abc83f82930c2a058c0b08df1078a044c2a2836921250f1630a83c4850b1f2c14289e4862f005c009801511490a163e589dd20fe0a143e585650dfe22ec4e3893b0f363f7c1fa878b062d17d62ac876e862f22ec47f89c720ee278418c8317166a11843ec45d585ea1fea277cded17c21dba142c7cb050a2792263cb63095e3352177c70f1ca10a163e589dd20fe0a14177852b0f9616dc4f1893b11761bfc32586a50e621a042458b23185231cc7ed85e90bce138c14e8cb0895f066c30742858f9627943e589dd20fe0a141b4c5db16450a1630a82ef0eb239bc3e5907f0f2a12bc51c8b830526026c28f82850eb218543e08dc1045e07e436386cd03be0da41da85d4895f0bbc829829320fe2adc04d851f050a07142b287590c2a1f041f88e6f073a1f2c6148b231c7a179c49d89b3083e03f425790750aca36841848b8f0ca24162257c93b13c22b846ad8aff0d9a261220fc59715e60d52177c29305de12ba1e2ce6f0a9215347b7909285fb1bfc30a8b23098e31ca149c7cb0526279a157c6150ba63a742fa429385261f0c3e580990c2a0abc21181f710fe0bac62c82fd1d2e13847ea42fd8f860a4c1578615084621fc0fb872f05ce37a41e082eb17020d9c1b280ed05fa1f2c27742fd9ce21854515897b144a192c352868108fe16842d589f90aea28743c589ad15d2036c59942af85261f0c3e582af13d20bf44f286ff13c6192c5d4909709c2176c84942fd93d2185468c89e50dfe30a431882fd0f162b8217ecfdf13350abe3e589e50c2a0264149841f05fa044c23f8f5d0f96185453489e28227185454b81130b410a4e3e187cb055e1d6c1e289e913ca1bfc14943c58c2a07dc1758423013202741e2475b8f861f2c4f484efa10a2792157c75b0f960abc3e589dd0f9626cc3e587c30eb61854764878b20fe27944f18565195a13bc18487069d9327a48598ec889df18543cd84ef0f31) (ReplayFast.packedGroup 6 0x223466f8b7d0f361dbc0bc850b1c9115be0588ea7002e005400988850ade0fc411483f71a9a326c474456f802e004c00a82171b22010c3d8872f208d0e2619a833102ea0aac72a434b8fa2339218ac72f052f004c00b8015042e36440219046842f33940098017002a352c1c48f2d01623a9c2b78d43002e00540098217110a1854836829711d1085e2e38015002e004c2b78d4301623a9c35683891e5a21b442b8033042e1ec43d98ac30e96178c1b7821d1fd60d54223877b062a0c4c6b3834b033610fc6f787e50afe220c31dc5df0c19085e1c48f2d16e6171c00a8017002615bc6a180b11d4e1ab41c48f2d10da215c01987ad033a367c10b85e306de08745b585510b261dec32687e506a61f7c44180b51cb218322f1c017002a004c7468c510b15085e2b78d4301623a9c35683891e5a367c1f885c710ba005400b801310ae00cc7468c510d46086c1fe868311d21de43268c9b042e1f7c6a68893174a035467c8b850b06179c023846a8b8f005400b80130ade350c0588ea70d5a0e24796886d10ae00cc7468c510bc635341ba89290c2a0e742e3863b0f5e0674368821b07fa0b2434188e904a21de410b81e911261fcc2f38b1c8da3214c3ff84010cdb08742c9463b87123cb400a80170026178c30a85c710da00cc7468c510e921d2c3ff83ff0b17162c47446159a9a02c47538017002a004c11488848bc7171c1c48f2d01623a9c2b78d430d5a005c00a801310da00cc1f88c9b1b9208741fe83ff0b261ffa2e3c3891e5a005c00a801310da00cc3d887b315861d2c2fe87ff0c16007a2c9cae70e9214dc343458b880e0d92223c77d0ef21ab45b587ad1fd50e2601e89490ace0e24731803d1292005c00a8013088e04844464389802e00540098447111a190c3c48d4d07121dfa223c01700260054223903f11b9111e2b78d4301623a9c00a8017002600f44a4856710da215c0198e8d18a2177c72c8e5d0f3215fc0ba82ab0a221fc42c9888511da162c2238dc9043a32441d18f5f1a2614cc2e14593802a005c009803d129215bc6a180b11d4e1ab472e8e5902ea177c3cc82ab10ae21b42b3857f0a222c9c43488110fe6217432b8033073a2f3432c84411ace11ac656842709c9162e00b8013002a22147468b2511da2b7c6a64551843a0dbc35686830ef60d4c1a781990c9a1a1c6cf858f01ee03ec6f787d919422e12223c36706de154447443478a262c9c1548954862f15b430085c70b26111c27240b18162339200fcdf1003d02c6058801f002e0054009831711622ac46f840b181620c5e3e58f2c81630c5c1a38899002a005c00980431d1a314434b8f330d8e372471d8d4b17ca02c21a3c015002e004c0218c5111a20c5e6c88347062e1cd400b801500262dcc3d885fd0c020fc444090651b92293c2f143478ade350c3528017002a004c3258b5b168e2d2c68b858b07e21dfc83283471b91178e7f8888481633a3400b80150026337c3cd80b111d23c641c68ab28163337c3cd8017002a004c4468b7d02f2159443b856f1a86005c00a8013111a1ad443688570066337c5dd879b016233da2b7c7d319c9156e3008b728aa3104c1b1454180ea0a2476841458ade051214bc01700260a5c672451d8b3e06ac7fd450181b216020b5c16b0f5d13fe763869689b31df41bb833289a328f425382350d8e3fcc82f8c5920362fa444a8f4289930ecc3da44c7928e00f44af40b7800e02dc6898d53095f14cc27244919a1e00f415b44878bbe2732241cc7b138d11e672c846d8b0610e64fc8467143910b62ef89e8884f087424387370d0d10964e78add13a102b638580ac88472714513821d11c910562418487148d0fb654087710bc60a84124904a878b32f41b0835f0c3a186456643698612379a17ec6530efd0ba676187d685a33fd427f42938fca219c2b28ceb0b262f440038490840f343c2c141d995a628f42088a78825711b400b8497078904162d88104823b0e5402781d904e50416082804f160104163c4812b05260b440868109020a047436880710b620da40b3810f072a013c17e83ed05fe0ba41358c5d03f201ec01f846d09e2081a1f6ce8d085a12741ea83bd05120a4403d803f08da318217ec4151cf23a32149c12b0b62047408282d10d9e04340848395009e1c9c149803f05fa07e42688f7507da39847468e790eba18642a842938b620da4168810f020a047436880710d9e013c00e84990526135c2368f0500f6080462e8f9904890da61ca80e70376313a149c4d108aa145429e850082570b4408681090b620e54027829305fa126426b8f570b620e540958c4f03760b52095c39501ce04ac21242fd807e07e47308e8d093a135c2a08e6a85270b44086810f0212041408e86cf0d3616c41ca804f052604ac0dd82fd1d1a0b54236803f03f2398217ec457013a0bf400e846d048a317403d42fd807e35941ea8e791cd636542fe907885270b4408e86cf1eea04342d88395009e313c073842508da3db40fc8e611d1a186414942d1820a04743688071072a0da40858423019a039c095842705a2115c17e44278abe1584746840f08490b4602785b1023a1e24367810501da135c23f82d0884716c41ca81c1189d0da62d88395009e0da40e08d8080e300f40384369823a1b3c08285b101da0e5402781a9036a313c073842500f2))) (q (ReplayFast.packedGroup 6 0x13a451889af1412271444680931b06032a446cf9d03c222f2274c09f1a16056c38e890d0bae17f43768b59077d027e685815b09d211b401e8719013e1c6c77a87d489d3342c0ad8aa10e3a14742748093030e364a274c51d09f217640c0816300f613a4049488b838216c4320488580261d4457f48838ef21e642bb866291033d3c794487f879a31043cd43c5821e0f12435cf2508221a5c0a5835b1e2d06b60d690248e8f042c55746618fa633c2310c4a70d2116767ee897c8a4f08bc54742e585ca35ac255862a8827119c4f941118196024a01fc111007d09a62a7826884c314cc13c883510d6022c303850484832d3c0878bdd18fd05063ce85c3078205041dd41318a4e061c2ce410792fe32541b38c9306ee1f444ca87cb132e31b44c1841312c6070415683c107ae3bd41ec8bdd1e120d74083813102ce090461489908483243482e835d0026389c73e4131877e07741718241041604c413042ad8876188415683b68c431d1c1ae44138826101c4cb8c6d13050cb6196858283a3193c3bf81d10d0913fe27f869081cb0394049461f8c3e1884009454b8a9606ac00941c38d9635b20d0c01916a2363c2a687628207036c1bb870d0206160c574877d0385040e06d837702061984142833902f237f20cfc1a1033e0d92436c69d0e6e3a4c3b748538c861924113445f8fb6117c3f848038de6152437b47b78ea2317a398c38515a91bae20c8e2a8d1f026c04e842887db1a746f9870d07d91a264fc89f11bba27ca215c3270b0906961de83b7034a10aa317c62f002516761dc85c9030201ea28fc3091eb514766ab8a71012511b614883bc883f1d2c1fc87b0882f193465d43e78c3a39921d6c23919061a4a19ec4a704d7168430c82698b4a14742d04265833e1902131c97d0e6625da130cf230de200c4276801284bb1b140a54205857a08220a5c1431ff504be3578a0a812f1e140208f050a060f5415f83c1020a1e241028d0b0df604bc04b41499b7a232a097c12f0052009401388cb11b6235c7078c96825f1bec097813114f6287421c8c2f08d904be37d8a7b0636091c098895b145e27e450e843913ae24b458d8cf702ee1dec324812e82631bec3cd412f94ea412c0a08d5e812f0f5478285030782041418d8247012e009453d812f0f36256c48f89f9143a284c21c89d7163633dc2b390490ef6191c324904b05360a841d483ad0ee21ddc0a4814b05ae1554523412f945e28442b38730812f0f0408280970ace1e6c50940978f3611b2020c789040a342c082838f012e033407180410262024c11781f903be0acc37682910dd61a4c3f7900f04ba12a477d85ad021a06d42d1813d035a09a40974131812e0cf402084a508a6129c04b8789040a342c082838f04c21cbc3a787530d121a3c009827104da06d409883010e5a1fbc2908d6d1c660adc13587af07cd09861c78041094a114c253801d012e03343c482051a16041413189050df223e4293886d025e0bfc130801284c7010425282330026114c2538097019a1e241028d0b020a241429382619ada097615b846d0b0639641324041812e038c0828789040a342c76f825d0ea21a641178bf90081097604b80e3019a04143c482051a163b7c1c786fb04c61a4434c8233045e0984020825d00262a6448083f1082e16b415b846d0b061edc2ef826597b6282a131c097020a1e241028d0b1dbe1ba437580e3067a1154049822f03bd0966132841e82131d443a98012812f07041c78789040a0b5428d833f03c2342c76987ef020a3b7c37d810905fe099412c82630d261a5c7f98135027e1d3c375847f002603b483d859d0352068c1dd8e4f056e214c1f38c1320a6025a084c38f067e07846b2810508760fc4401878510fe220404e87510df23afc775840d0a3e032c076810910a6096c23f888284b71a4412d86988e63286c3988a6d13ed220e60987b70bbe27f2440c86d0c56004a43fc1a51d95200e1c7843b07e20cfc0f08d65020a024c3c28455094a3cf4429886d0df21cbc53c8f91056e1d3c401486d9d7e0b9442bc40b0025214e51789f9143a298467b48038f620f9e50a806d11b109ae3d78a32840b01dc03a83e701ce0814396412f887604bc135425d846609745db80128f8b1a4c7f987628f8325f41b889c48f77282c2d98a0e812b3c9c78f40938126025204bc94311861eec5034095812e025400947bb9396023c4fe47b78f323b7450347b5834a10ea3adc5150de11d660e08758838705e40e147598b62394a3aac5df14291cc62ef8a108e0b34f42d446d1870e2ecc1af46a39a9e1edc52245e3843a2f7a2e3c7af1461162e15683028a4b007403c85251d8915be4e58311136d0d2e1c18cb6862b2cfc2c68cae852f27ac01e89de842f417c2688235147a29e40d48360816300dc01c88e511ed010e3d782d70f65007e4e288e1136d005e233896c8027339400a8017002600cc46e801f0f8a3cb2019c2171b22005c00f8f2d00260054021803d129231446f185df2081007e3d5801f042e3f346c8401f862a1ebc2fe801f0696398c05880150026005c6d08c51062a1ec47468ce50ade162c1fe87af033a0fc4436803311c218244408a451e8e21b442b850312521fc2058cd4d0f160d2c73182970e5e02c475382171b22314400a80170026010c2b786970d3636341ce886d10ae) (q (ReplayFast.packedGroup 6 0x12841348a4c84d71284135435b86821e944ea836d06e21cfc4cd810512d105ae12189d906b6272c45b893711f62f940b5878b0f0e266c4eb8e3b12522dc45cd416b939e090c4ec835b138e0d044e584b30f4a275445b893711f61abc52087950f121a2c4cd8bd91f06260c1b684771202329c32389d318ce22140dc816b1486291c2c18ab5019a19ac4b44a478cba386a521cb550afe33e46ff416b8f4a2754357893711f60a6438681ef019619a419a89cd0afa18040b54a418f4a27544e786af13b22f9445b893711f6275c74a8bbb17d61e6c0bc878d05de38ec18d87e51c9221d459c45f38ab21dda1adc9b10f4a27541ad89d70f121e1c4e789c7135617cc7dc85b313a517ce1ad89d70f0e26c42f98bdd070e2214207908c86b7271c3d289d51362272c4d589830f96276471d84b3116e24dc47d82ef0d7a0d6c4948da100ce2c9c43a855919561fec3058ceb147306643d9435b9362272c4cd835b0f162f742f9435b8f4a27544d889ab1306266c3c589cf0d6e0dfc45b89371d2a2fac177879b157a17a472489cd1b1a0d6c397908d15fd17ce4e58f83136226ac4c18a3913ae1e944b488b7126e1e3418d85f316aa03643cc879d16e23ba22f9c9b11396176c2ef89cd06b62a9c076801114850d6e01e89d913620dfc1f88f271c8a0d6c3d886130be528e64b487a513aa24dc47d87890f0e266c44e89cf0d6e036c2c08ab50a1e10c24d5c23517de0e14722411b8352046a4aac4a1204125263548a6b0ef62daa48ac3c5136119f63bd867d06a524060f3869d1bc123b6738896891d3189464e46b18d621c340f58cf691bb2d3c63c82311a79236674a8abc816f159c2e185c1016e053404384e4916332dc1af8d831395229630e810d1a3d19ae1ca8f528c2b17a428045f3936218543d28565007a27643978aa706be40245f4899b070e25a44528691163a1f442ed878d0cd61ccc2f989d2914b22c476081b9035e409c22988a491631514452c5cf0bb62c7230ac9b1081e104401e89d90e5e22942e7890d11f21852452cec1007a276427c86158e66274a2f9c5f30f56174c82e83b30c2a409c74f81a317d21d9244cc7710ee61aec2ac48959242341c532459f8bfa167c5ba48938d8e22360ec8bee90db0c9c3bf46cb861e035419a469d8ef21df4663410386ea07b45b68b1d0ef6040c70c468b93ae1e244cd83090f0227541ba82470f0e24747dc89cf116e24dc47d868b10260cd428f817501aa1a7452c8cd919ee19247098dfd0546012a34ec9d70f12266c12387871f721e044ea83750612273c40988b7126e0e22345c7870f123ee445e899a88bf346c332866303ce117a135c5ab04d512d625a857e87db01941f6467f8ef631d231fc64310d9132601e84c8818b00f406245f58c862b5a2c7c03d2159058e34e8df282af1d3c378400d83560032049c157012505760ae8092822b045404940e181c2024a071c0e3012503ae0b18092816702cc049401b803603aa0b3c01b02cd006600c81668233006408c411b8032046a284c5df131513ae21689de89ab157c24e84d48997159c69844b18ace1774284857e895b180c07e8cea891b033472c42398bbe2c7a106c01d096104ee06680ed027507465198a5b0f61070e633888482f73a8c4d540d3922a24d404940cb921a070a04fc2390f0600f40658719013e342c0b486fb02f600e40698a07118628244a18a051402272c35287350f5e37b41778da319521ec2069c6fb0e32342c0b4803d013e032c11c817b0b6e195c1068565156e034c4ec8a33098e289c1778da307ea1a943f8887b10e612346f6860f0336165c66a81d0891b35fc5b1848d03a319fc2fa40d3956e159401c8abf01a62744512894f0e4a0bbc6d18cbf19522f8a069c565157e2adc01c86a50e6a2a7c5b98d5d01a61dbc3b8819d05a61fec3ff8871164e20ac2ac82f70b1e12240e8822484731c744868d0b2126184400a85d309f605660ac809282f705ec0658719144a027c37d879b0f1637520bdc783007a1c6404f8d0b02d21bec0bd88b7126e27544eb89d90d4a1cd43d7879b05de1dc434387b1054636ac6ef417b8df61c642db803d0f0605ec11c8e3109d508e639a87b10f0600f437d87190b6e05ec6858169047212b2106c20d1dc912b6718868a84730fe41fd87350d4a1ebc3b78ded01520bbc6d186871bbe00ec55b880482f728cc48f895b145e296c352876f0f5e37b434387b10e4a0fec40287fb1c7e12246b940158f06032c38e890d013e00f468587190df6424c308905d0d961bb42e9801502f61f5411c86110ba6007401e878b051a37642d680ab0b4219042a984cb1a820e547e28fcb095a42044ec44ad97b212b44c189d10e6a20a2256cc6d133225fc80b89a6851b168c2d485ab095908e611b867503bd032e065828d09f21ba431f8015047219ac349463f851a1c74365428d8196006438e890d013e424c146863f0df23444446809b0c263a5a446c01d1df118fe06587510c7e0052146c28d0c55032e38e890d0196024c6ab8c2b09f618ac335826e819700f438e890d013e342c0ac85d320ba175c2fe86110c2e1ba4009866b1ff63aa423f80ca89d335fc50340cb9afe28244db8b3f1395027e3c1809f0bfa1e2c685815b007a1c74308890d0c2e184c009828f0bae13ec3748f4517ea1bac6ed83c1159a) (ReplayFast.packedGroup 6 0x3e605587a5084a1e344cd89d706b6275400a89c9116e24dc47d8cf90f321bec07c8969113a036c2c085871cb21df42b4845708c627345b681e114ae19aa07cc9c701f2272c081c5ad078903e6212899b002a27244eb80ab138e0e1c5ee87990df61e741e68cf906b622dc49b88fb0aca2d545ae8877064a11643f98b27171e1f7c40888690c9e194c4e889d30f96276471d84e50cb2273462b8103211a3b02055c7a5084a1e344cd89d706b600544e488b7126e23ec2ed85df0bce273401e89d901f2033406d80d50af225a405589cb02a20d04218879b079a34cc19287f30d1607041c38b8f101a015424381350fbe03b40e2865319d616444e985fd1aad10c60a88341084a1e943c685db13ae177c4e6899b01f2036c4b480ab139615e406a803d13b2179c1ad8015139222dc49b88fb0df61c443f9880d090e1f7c0e286ff13a641741d985910861121e2408dd10b3603fa218c6fb0f4a10c47608bdd0fa910c67ca8c3506ca40248314151884a1e943c685db13ae177c4e6899b01f2036c4b480ab139600f44ec85e706b6275445b893711f626c45ec836d1c76301c7148a4510fe1fc2055c0152126184473885ad0ba62b1405585a10346134c2a28ec119f641f404f8753202903e64eb85df139a00f44ec85e70bb61e94212878d13360d6c4ea8015116e24dc47d843101f226c45ec848706da0f3469987f30fc61fc4411881d1d060cd46038e29148a14ac71d89cb212618442e981511bb21ea40e085ad00ee3c4a0a8c01508ea13840f086570f4a272456285ad12d22c1c4c181f3093e07340e486770dce027c4e940f98862275c2ef89cd007a27642f385db0f4a10943c6865713360d6c4ea8015139222dc49b88fb0f36271c1e687f3164e1f8c408881d1d061a2c4c18b61160e330c4b485831ce219bc22c89cb0cf21f7c187877f0ff2054407680f90e8a1b420a8cceb1916182c0a8468b807a276400a89c90f4a27541c2849f111a2744355868b06ba0d7c49a8211046203b45a389d319aa027c82e83b313963ad4760468b807a27641f881031a2e41744e9466f93a2275c2ef89cd007a276400a89c9126e23ec73889cb0cde38ec5c8860b01da1fec3a586d08863275c2ef89cd0f4a10943c6899b13aa1bec3cb84310ad60c3c2c183370666115c0f083750cd719dc267c983093f1b1c038443193ae177c4e687970bce10944cd835b002a272445b893711f610c422c85770e221fcc3ef830d0efe073419b448793361e944ea89b117b240e2218c7a513aa2ba42c189690efa3e0c738833306da26c2212c9d7084a1e944ea801513921e2c4e786b51f6210c474a879a886300544e4878b139e1e944ea86b506360d6c3cb8cf7054e3512212c7a513aa00544e4878b139e1ad44eb8fb108ce0c6c1ad892d0f3a1c546a2435b802a27241ad899b0f161e244e789d708ce17a481b435b86b6273c3c3892913ad0d6e3d289d5002a2724233835b01ba0db41848b8b0b0d0d6e3d280151392119c06e89d51362160c2c385671f0605e44e684d911d9090e2d68a3e82d70db41848c068207103c2088ec0802b00540b589d10d8a273c12184a10206266c3c489d716fa083c2434103848600540b589d10d9a260c36289cf0d361e944ea88b7126e23ec18d8e9b06ea1e3434e879502061a2c4b48d0d1361090e00a816b13a21b344c186c5139e1a6c3d289d5116e24dc47d89cb1f06090c18d8e9b06ea36bc409810308621e344e98969019a1e5434589b1138e0e1c5ee85b1038236fc09c8045099e3c8c67042438f4a27544e5801502d6274436689830d8a273c259899b0f12275c1778b7d06b6176c2ef85e9139a271c52089b104860dfc4b483790849090e4e3899b0f12275c1778243072210964cd878913ae00540b589d10d8a3a543cd86cd13061a6c45b8937138e39244b08d8d04221cbc34c835d093e3c9a121c99b0f12275c00a816b13a21b1474a879b05de1e944ea86cd139e1a6c45b893706ce1cfc4e38e49054e0a8c381877713a6154c82e888b1e4e17f4458416b8f4a005433c8071139a1a6c0b5899b0f161e244e789d70c86177c72e8a8d0f320aac6a2823782ea39620b5c237130605ac00a86cf0f4a19e403889cd0ab6109439a89cb08fe30043d74237846e00543d282470cf201c44e684b30daa1e1c4eb89c70bbe159c58e89690b620f143e5866a846f005434d87a513aa0dd418d867913622f6410e8a6b11ca0664345891502d7090c4ec4015802a266c0b589d10f161e2411b89d6802b0054480c9d70fa2271a00ac4b302d6274400a82430cd727644e587a513aa22dc49b88fb0d4a1cd46948b730c16368449482ef12990d6e01e89cd0f1204844eb4015938e00541ad834102d6274412189d90cd61e2c3c3899b17b2275c4808c07122b24a41a089d1116e24dc47d90790e6a2eec6d082ef0f621fc45cd88b90b261dd410e87dc92031e9435289d48cd719ac0b5823713a100562d5816b13a2090c3d289d5002a0d9c48a889d0f161e2426689d6802b271c00a866b8fa2275a00ac16b13a226c400a82378486133200ac5ab138e0f144b4816b13a21e944ea878b0f0e266c4eb80db1cb227341078611158a11fc24e8499022e045467d8ec1046e3bec00a90670de607843978b6d0d4a2eb21e2c38707890d6e1ad89c682d709ac0b5426995a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xed44e283110762027c3ca88df12be4174035872d019601dc2798b7f1f1e004c3d490930bfa0b0c5048bd51c5e0e440e08a27012e0302035c0c513b20ed44e2831107621b5c518809f143e1abc37d88df1246257c03a82bd05660ae41b38391034e01ac55180b31106196c1fa41a78dae28c404f8a1f12fa271418886af0df6237c491895f034e355c81381df04220d4c44183f501de196a15cc2b907ca3b4c7c781b90f690ed61d88795018a0dfc82e83b5093e0f9415c8ed31482031a24fc4cf013e1cb403b83c78f522a9a1dac37f013e41742e98a75099e0f9415c8636876303144ec814f810a26ba062c0c50df6053c147840909f9053e062814f076204c47a3851d09e6175c61580ea8763053c06286fb0f2a102c79684f9078e1be41d883b51542151a1e3c4f9018a1efc2ec8b67078e03aa0a7c291029e3cb4539905c829f102c3dc40c5818a3e347008a6b081613e479640c5818a0a7c48680eb029e3e142a343c789f63e842e487bf14e6173a062c3d701890cde30b840b1f510a7e27d83b3200224320c6c125031a04a20a7ce01099104d62d58954818304d409c85b100a9021624f8cb5029e235c40a83f5101220444948a311a920f1c3ce8e31061608a406083370af20354042877f053e0eaa0a7cd49113d03060138e310e120f1c3ce85131b4230a424f830b0fc61fdc0d68817104a20d43bf81f3106603040a7489f913e009c7188709078e1e742898da11852127c185892907ea1fdc4088809104a20cc042833306ea07cc002814f8392416a042c929078e1e74718830b0af203543bf814f032a021244fc3c7102a1e7471885131b42127c185831b179e0cdc1b38375004a05dc08387e30fee1fcc40b88350af203543bf808507e20a7c4918fb717e23a14513429f87f20fec14f9068810b34e45758085053d20ce1e3830b07562dbc1678d8a902b1f2c01e83c70f3a1e54275465b9c261dfa0d6c2a91e422b120a1c14303590216042814e893f2c9424f84c79966255a24fc5df128e0f1c1858b13124e127c2b2857912860ccc738836d1265127e263892b06160f1c2ef8e310df61e3c4a3877f102a035419b81e10cb6252c24f8ccd0ced2056185877f1c6201fc03e8057113e2054419814f053e2dba44fc30b0efe24ac471889f00b20f1c4118ac5179e0db449d893315a21f7c3278de115992b46323864d159b252c449894e958b196c6c444c78bbe08a42634ab38d821302221c44319f92ab603c80750bf5082619f878b041129ce01e85ef148728cc01e86eb8dd62e9c50f46eb807a1e1c5198a730bb6290c3758b231459290e01e87871466176c01e878b14851bae2f8890d1f6a0a242e584f90dd60efa539c03d1b3600f400685db0f1624342f88b23178a290c5168fb50512172c27c86f31e0e0ac2006c03d13d61e2c01e800d12fa27144d7830914e6176c3c38783146628c44868b1307820f1c4ec8b230f322db434e8a2d0df6078462b906f0025003601e87871466176c4868a4316460f5c516800d013e315c54bc031002529ce556803d0f1626bc3c18a3106ee25f47db8a97093e24345398f2a955b00f43c386fb1543399c5194a978dae265c1ba8a3094f327141b7899694e7115c2ed803d1ce23ffa538c325177129ae204904309e63d1a006c00d036a05842058c49035d29a63248c9894bb20940f94a5b8fc61fcc40b87df08821962529d08d21320d7a526c6170ba505c60b881750251290e52989d89483133c7344a3f9bba1c247b18798934b158423984de8dd71bac20d801285bb0b7421d47c7876e106c20c80128cc31f4c33087c713d5253656a80111e6124d63998a0e922b1e9c51348ed94b628922a3c8ed1e8a174c2eb8547002523b60b08a72910f027444348dd8e66380a458c6cd16190b2e3b7877705420b2c3ee488d8d9a2b4a436c4a11a32187412e48139a1216bc086825d0b41203610887b68af715ec51547f995f223721f5c73907d51d2e06d89708e8b26943848d550fa61e3238ac10f16d2342402a46e78bb61902317c61d1c2d18b6316862e8da3179461f469d8816313212fc3f104be10ba345c6270c46004a17ec31305f919be2d285a1021a052a335c10f155d166e3058bf2899f103c2088012890f3c9c1a5445f8622329a218c3dd06fe101c56a8a51034710c40d18018886341f40d18166884b12a42d043c5964e02b40f7866886b72b9c3a48e0a815739141ae40158f4a275445b893711f600544e4835b01561e243c3899b139e1ad423380f90afe41342c180d502a20f1400a89c90f4a2754055878913361e1c4e786b508ce07bc3868668878b2c9c709886d0ccd054603285130a16117c66c8fa281f3119c35a87790cce2c6c0f681ef03ce330c3f38b270a2614342c384c501b60122055c9d706b61e944ea8015139222dc49b88fb084a266c3c680ab01f226c45ec836d19f21e743cc83cd0df605441e288770afe1dfc3f98b2708b220343ef88110ca6074c32789d3069e0d4c4e881990202053421889d9007a055c4e684e11a2510c671d8b9a878b275c212899b0f4a1e3405580f913621e6437d81510f3a0f3467c85670ad23e0c4e6870f12d20d6c45b893711f61fcc3ef81c50c2216b456285a120e220fa0a8c35b0f4a00544e4893711f6036c28f85871cb216040f0845708c6273433b8b3d099d) (ReplayFast.packedGroup 6 0xf4485856712060fa619b857e857b00f448585df05790f962c49052866f119c19b43b38d6a34821a4c78b11e50cde3c5890e857323fc15c87cb12450ae619b82b912350cde19b89230f06243c6ee891f0f9e23fa19bc7c911fd0be605888f285cb0cac3ce42bd8f86247a15cc03900761a94851423f8d8a09a20bec05719d603ec71d87b300860d24695414f8d1e10a417682e481d3275c72e89cc81530a44144815d02a613c403d40a7836a3abc72940a38fa6028a052c43504e609d41178ed881471e047518783014603a43d289e91c962782051c9e909d63a42040c0ed0b2d01fe3168f0c80fb179c64e405b80ae008c6ce804c80b3015c011803514c9015e263805900b601f403f808100ae028c7cd86af00b2016c03e807f0102015c0518f9b014e02a43bb870912b61f4449d40a3847e0ecc040807f00fa016c02b80590572028c65f86a5014a254c6ae872f07d21bca052c07d00fe0164040805700b6028c65f86a51ee208fa051c0a3127e1aec0be892b1aba1cbc3638c0f029d028e3c5892f05f2028c05282bd1e5e249a15ec3b3126605f4495878b125e0c2411f821105f20d4c07683e4857308fc10883b312660be40be892b014e02a437d878b125e0c2415e894f066e1aec49f877306a61cbc0768d6312860ae449383e58eb224ea1dac4a110250cde37d80a701521dda15ec6fb014e02a42c7423f847e0cdc49f817d1256028c054849f12963cdc23f83b4847f01f403f80590102015c02d8cbf066e24fc11f82bc876b1aec2614337814e020403f807d00b6015c05480590c6e1cbc1da809b01320cdc46987630ee61bfc2ea43378c6e1cbc32d894b076a05f449583e5129e1b343a7895f151e1a5c4a1847f066e24ea32dc6af1ab90cde3e8878b12b624bc6bf8601010a251c19b8936876b18dc0be892b07ca253c36683b512a61d4c44243b58c6e24ec39780a701521dcc37f83b48c6f05f449583e5129e1b3434943e59276029c05486a50eea1cd41f2423f814e02a4355823e8bab1f0c4ad4093812601ea2e4c5df16b9163e352877685730ecc49982f90146029415c454783820e142d886cf0eb2013c6278e0d0216269403d8183030a0d5c009855f191a222a27ec381046a3c7c3668e4489931864735449f814602a423386b509890be61d9893306da0dc44978927127605f44958105127e1aec040807f00fa016c02b80590fa2256c3c582f91f350ed63e8895a876724ec1d98d5d076a0f963e5895e876b1cbc0be892b014602a439a894f046a1a64569847f0d9a130c49f43b382fa24ac35786a5159908fe39a877482fb0af403e807f00b2020402b805b02fa32fc11f89570d5a1cd46ae42bd92be1f2c49d423f857a08fc75143b181b62c1a11fc23f0f06252a11fc07d00fe0164040805700b605f45bc8cbe83bb24643cc417d80b2016c03e807f0102015c0be878b1f3607744ad823f05f3029c0548d2c847f0be411f895685f305f435b878b12950ae607b8126847f1e140bec1dd12b6029c040807f00fa016c02b80a900b205f47cd87090d661dda0bec92f02fa1e0c4ab86bd0572084411f86928573029c05183751b7507760ee8787129507760ee82b912ad07760ee83750f1224ba0eec6b30cae091c3c48d0282fb020403f807d00b6015c02c869b02fa3e6c17c895703ba1e2469741dd80b2016c03e807f0102015c0be8f9b0d36029c05481dc85f31a6c75186c90f0224fc4ad870908ce336215ec95b05731f3c49d423f8e5e35720efc1171e450776696895a82fb05f436189570d36029c051878b125e0dd412a8211118a35720d3c6991e460d820bec6c5127e1a6c23f814f814602a426140e58f621ebc0ce80cb01ca29144a388e11285039648588e1120d032e304860513f903166d582f8813f1ebc6ae8ded0ee236ac15087f10fba39246b08a44812f1e6c540888307960f24534904a80d703144ec814f013e01ac37583b3018a032c072820102fa13cc782809681cb1bac03580cb1cda027c1c783b303ba3cb482184f31e0a0cfc83780e500f5032e04f806b0dd607e4065905d034d032e0ef83e50195077e06583010ce5069e80a8c831e59027e03586eb076603144ec8085135e027c37886f309e613e40d38f0503bd027e04f80c500d61bac4ec8085135e41743b282e105ce0ecc2c784f31e0a08fc1608c83012d08fe06289d9010a26bc11f82b38f16287a11fc1e1013e1b5c5188a270c86325a04fc06b0dd60ecc06289d9132e02144d78c57013e1cbc3a98013047e1bdc2798f050196077433982f10dae28c44ec86bd010a26bc3c58a1f0e121dc2141c77109de175211fc06b18ae027c3a980130c2e1bac37785ce83bf07747968283012d07768138a4c834f33b40658efa813f027c36b8a31018a27644cb8085135e01ac37884f31e0a1bcc62b86eb0766237c491895f0f16287c4a286d9026a28242488b7d14d217a42f38da307ea069c4e2831106de1dfc3238e1320b202cc0c58efa834f0dfc7938aa7067e0d740ee8f6c813f01ac3798c57018a276404289af0dd60ecc349826f03ba004c11f8ebb007e2a9a04bc07b01ca05647de406b8df6399c04f80c513b21e541d883b5138a0c44035905d0bae174c53a84fb0dda17f430b861100260b0c50482bd138a237c4af8bd51c5e0e445138ed31d42038a035c0c513b2)) (q (ReplayFast.packedGroup 6 0x1b547598258857b275c5128cc5146504e60da810d02710ae67d38f86856701ec073820884a700f40228589007600d4082811f08fe12843c582590d3a094a14fc0e3107e04e212cc0570056299c49282590622293c59f83f7017a301c29d8005193d09664e889cf0bc6260a05ec05700560c445278b3f07ee32bc7148c070a76327c04580bd017220d43bf8bed075e0a7436f425387aa126424e801308123d141db828b01d509062d785a0808b1f2c022413585b6162a022c7d10089023635e898880d7015c55b8240808b16c402281c10076041425983910f16020c03589fd140e04844ff4083942a28cc03fc121143d01ae0158057056e2f9455b8e3b00d6262c5098a0b025e2dc455c8bbb0e121fec4388b270ab23692035c02b156e2f94300842f02fa03b450e848d027101162d881c100fe085c3e8803b006a041425980450106004c2af8641011a01ac521809f97ca15bc603408d838201fc2d880450966041401a803b042e3c143e880830026157c32085db07221e2c04f80cd011a1e4204fc33f027225147b283bc811b24342ed80130f321bec48c84f918c60a7c07585d881073c140c5869d00d700ac02b806b13ae27644e588b713062eec71d8b710d7a1f9452288750ab22ae4041406b80ae00ac2db8391062201ac6578e2907ee2efc1298a4e80d7015c015831111be28cc0358a0909223f0451682ef171e368c3cc879b028a194c0bc9058808b16c40e0807f0fa200ec01a8391013236040228391038216c410b8f05013e0414259808d146601ac24889d9145a117c159408d80ae00ac1c88f05013e0b0c2db831b011a04d41888caf177e0fdc5278c0704a703b4561884d02721fd4045831501ce205c41a877f00f6074c14c86df03270ea41d7816d032504d602b802b0586275c4e5898317ca38ec5b886bd0fca21d42ac80b10f6222d439789d3026a10ec7ca86fb0f321e6c3bb817905ee351209ac2f105b636b2058c3f10f5a332c21d408d967e02c43d9407f807617f43098617002601fc04687d114662cfc4eb83d50812307203fc3910c26185c00985b10382360402285fd007600d4082807f167e1ecc05883d5002902c61f8809f0876272c4c182f119d61af41a68254813f10241db82db087501fe02b802b0bfa04144cb806b14123f045168ceb0d7a1e6c3cc80fb02f20abc159403b80ae027c01e89c50f12270c1c8807f006a00ec3ce8799020a2604459831b01621c3c4db8135048338f4774413580ae00ac3ce83cb0f320aac1e088b3136e3ecc5aa8e3b16e2166c0668ca90fe20cfc3d88a4503c233fa04fc02b00ae26e43c489c300761e743cc88b306361f2c4e2870f011e08dc774403b8f12270c01d85df137100ee2ed8789138601fc0828981007a27142f485e7016200ac02b88b3023e12cc4db803b0c12182c2fe888b0aa632ac52280839b4e1fc203fc10513021adc03f40358056015c04f803506de1af42d887d113861f2c4e281c11166041404181351372085c78280b1136e182430582411116154c2af8cab0fea1fec42a83f50e7e100434e87b1116a004c39789bf0812302428e42418bb62df403f40b18b621f4405842178ac217b43204135810600d41b7809f0fa21f2c4e28601136e1e2c68c8fac810700d41b787d113861f2c4e2811f096600ec041803506de16c43e887cb016325543c58fac813f00d41b787d113861f2c4e2811f096617f401d8611010726e4090807f8f1626ea01dc057005626dc7d98b731c76010c2cd82928073186430e8012806b041401a8789132900d63c58034806f10bc1a28aba806b00dc082898d16fa00ac02b898d006a00f44cb8795130222ac259878f0bd2179c09a8989060e406448e879b1c76166c5dd87e5148a21d459c87f0806f04144c6898f006a00f46ee8996806b14245be402b91fe00ac041890e80571dac48d809f11d601fc477802b12460ae44898039006a00dc829803b120612847a088f706e23ac40588355024a049c47d88f307e203340d883d5071e0cfc12c843a810701fc47782b91226020c82981e5870a085a04fc8ff0572244c03f88ef20a6127c481803b121e0e5410b808280771dac48d803500760eca041c8f701061e2c17c40838ed6246c1b6834880ff01fc3b586bd123501fe829876b12360ae4489807f06de0de41ba88f711d623cc47f810f090e2d3c04e84a904761c1203fc07f11ee020c4798d610b1e23ac47f8e7511f602143c3891e8107015c03f88f7006a00e412981e104aa0a8415c8913010600dc44b88ff06fe1e2448f809f121609044758125024e0364066833f1e0a140c3f18d14813f159c2ef8e5d0782079419f407f806a00e412982470056248c01b83411d6223941a9835511e61df41f8807f12060ae448988fb11fe12843c5890f07aa00ac4918083112e1e241db891f1ed601f42cc86990e5e2df438485e9013e1e6a03fc76b123600d401d8337156500ae1f289070572244c01584c7120500ae01588f3057a00f4485856707d100ae03f88ef07ca241c3b5891b0572244c1ba802b016101fe1f289070572244c01a803b0c363464481807f0d361b1c690890e80ff0f94483842911e60ae4489876b123601fc47583770b1d01fe2d6890900fd163e01a80371b0d10a61f289070572244c21484c78c36346224fc6cd094216bc3374429857a) (q (ReplayFast.packedGroup 6 0x6ac13244b78bbe231c2f3820e864717a42f388c70efe06b43cd426b9c4a085a004cd351422036c2c183770b0217a42f388c71b42083c40d800916da13ac3bd89df08b2118421f89ef141609ac02d8e3884d734d450887950d7a0c8c7b186c504d61f2c4fe8a15113638ec70a82b886471a0439a87cb0ea9002669a8a1101b616042f488c70bce368410b88230b06115c3ca81e1096e002422c8461087e110c22281f313de282c19186bd0f36277c37d87cb0cee28543628ba11ec512de06d85810bd2179c1bb8da1042e2174411820f1036070c25b83331b9e072c15e44b781b60ddc2c085e90bce160c191877f148e073425b846a89d70ddc06d8b6d050a0ce418682bd079a070a25bc1f305972c1c6ac8f10831b036c69a8a1106ee1df419a81e109b20f3461d856b0ad21de446387fd14161aec17782cb0c5a083c10b84570aee262c16d8799038e1bec33b86c7141a1a1434184b7031a0faa165cd3514220ddc06d88c70b06161c3be85690ad613642f385e9066a1e5c1e6862d0d76179c2f488c7041e20e44c581c30f2a13ac04289cd1a6a284416585550f96285406287710e6a1cf47b1825d071a05ac4dc47fd88ce160c5e085e901f1008e011802704ad1fee38889610f351fde1bc8ce28feb07041c183d5080e0ab23f8c001011e1c943f889b88fe7021404789a28fe325c44e6837121120fdc18887e59c6e19fa3f1c3091ba512ae3e58a26842b2efc10a80bc836f26a406d8976827b3fd4255410b836e042c09e47e1803620fa3efc5df1d211f7601480250b091f6e7a685a88fb3267c06d896c8fa70f2c19b47cf82ba0ee23e4c0d105791efe10c834e8f7b103c7a684cf0ea231c23dcc55900ce21d2171c2e319811a8e41782b881bb035406e86a28f6b2f2c3b48b1a8f23349447042b584e20ad4139478f8e6a25223c2c73b05711e0660f858a88a7114c3c0478391ea1ef23c0c4a321590896159882b04491dae43481c28e2f08fc444871687270e4c78d46f98ea21be2377c83105710d661ac8110875709746b942c7875e0a741d540038d4a000c39a8ded0f5d000e5ad86a5058e2a7c0ce825910de0ae439a8c731fb61e6c3cc8179053a141c2dc820f0006138a163c7350ee20b1c5a346ed8e6a1b266d587708cc3198436446eb83d20f3445e46df945226a41b689be8dab0a2463b46c98e6628a20b2cc93132605944e046c3907e168a355c2db05651a8e15e81c28d3b119c5418663055217520bec25d038500ae0158d66812f00ac0be405780ae025a141c02b00ae0a0a0d6c05703591a3e015805714b503e6015805701f10546015805702a10b2e02b82ca878b015c1e2467f8056015c42643eb8056015c1f5465b8056015c565463780ae00ac44a42618056015c13043ed80ae0fb2056c057015918d602b802b0d4518b602b802b14ad105601580570829154601580570aa10c5e02b802b062d0a4e01580570525178e01580571bf90d1e02b83468713015c1c445d580ae412a2e1c02b00ae41622ccc02b00ae2e721fac05707e90abe0158057055d163e0158ca48b17015c3ee404b80ae012a2b9c02b1ea115be02b88788a77015c724451d80ae00ac40245098056384a26ac02b00ae334a047c0570056023a263c0571dd1123602b8ee2890f00ac2b9445f80ae372a22ec02b00ae1ff221bc02b117110a6015867e87d3015c6eb43e580ae37ba1d9c0571bbd0ea60158cc2874700ac68d434d8056015c6a743498056015c59e433780ae00ac65443158056015c22e43038056015c64f400b8056002a17cc02b0fc10b7601587da85b700ac3ef42bd80561f6215cc02b00ae2912159c02b00ae1ffa12ec05700561fea12cc02b00ae1f92129c02b00ae1fd2045c02b00ae022a120c0570fc508fe02b87f680cf015c033421780ae1fca107c0570fe1070e02b8b26828300ac02b8ac88237015c52440e9931e37744c640b186c2046c1ae40839ffa289a022c6cd038500ee3e58035808a16bc0588955114a1f4401d803502820f0478283d50ac203a468f843701da176c11f80830f3a32bc4eb40e992aa128412e808315ea03a20a0c0450b5e02c44aa87d1094222940a085fd0c3209740098083016201141c88105038212843d7872f0d32320464782dc8283128412040b1808a07042d780b10c22085c7828253041d02c61c880450fa207042d781050f1e09641ea87cb0162176c556878b0daa020c3f78141154a0c0c21d83f108161ec4009872f201a13520a0c78f057102c63e88045072209641ea87cb038216bc08280b10ac20f9c32085fd0c32004c20482bd0876285451982770eaa04d40a040b18fa201141c8825907aa1f2c0e081050f16020c15e888b0aa60acc05887b111da2a7c51f8a168163299c05842b387aa0e446be87b31cf60fc4159900b076d0af62fe861d0c3235f43d98013051e297a12cc0450fa216bc2c4803b006a041408f82bd0c6a1e2c3e580831f9e09646118cae857b00d401d80450fa21f2c15e82db1e0a16240828391023e0c5417c85fd11162ab4159878b038a005405e8082862b0af43ce80e90eaa33147b142db8fa201140e085af007604142b087cb057a0b6c32085fd05f21e7483c875485f341e44cb8a1513b2289c13b87550b860c441d18fea85b700d401d80450ac21f2c3c785af0b12041408f85230f16) (ReplayFast.packedGroup 6 0x4be69a8a11065e268c2a987d114261f2c50a8da1025e283c49a86ff18522c8c3b98829079e031425b8838825f0cbc4d187d114261f2c50a8d351422231c3f989cd02a636841aa840b0f361e641e083cf0a4214e435e86bb025e262c4f78d63071a27f425b82b7137238ec2cd8bbb057114866db85210eb514e62a9832f13461f4450987cb142a0d5446387f3139a054c205877705e21e6c1e08c0900ee14e404e855f0a7a14fc4f789051e5239a44b8818d831a002229ccc21183a004a0a9cd351422285402b8553141a1cd4352876f0df61bfc50786f10de614f428a82891d6e3bd403d801302a6075c79889b888171bec01886f10de614f428a828900263bd4610807a86ab0cbc1aa868b0ff10d5669a8a110f9628543e88a1307e20cbc4d188c70fe627346d087b10f66101c39e89b90612301c597867f0b1a30e413b434b8812215a197c7f900ae0c6c3e58a150fe22834407834b13721ef44e686b7065e0fc4204840b0f66004c29c8be503360d5229cc7f90f9628541a589b90f7a0cbc1f88bbb118e19fc2c48565157209dc38887990a721e6a1aac9fd101a0d523dec34b13721fe43e58a1500ae231c1fb83111586301c0e5432f8ff21f2c50a834b13722eec19785891c762f9412e88470f7a1c243ff47bd863626e43cc879b02f20f4429cc2a70a721ffa35bc8c7141e24d437f8c291646420c3b781790546142c29d432f8f9628543fc880f069627f43de832f13dd10c66f6851c865f1e2c197434b869610c44e6434b8ff21f2c50a80570fe2283440287b10f661cbc49a88130c1627f435b89ef102a3c7c1a5898b12e2011c58b4815881e133c79287b716a63d3438248138f9628543fc87f1141a201456188c70395203e69a8a110f1604ba402c37f118e0fc41fd908d154e072c2958e3b0026045c4fe47f18f9628543f887f88ffb08742c9851c82bf057c0d947f98fa2284a3dec7bd141a1fc66ee87fe8f7b16ac3de8d35142200ec2508a511bb216923decd35142226e401d897106e21fc44e646b78b121eac1bf86b7141a10c44e68a9f07f234d45088a9f0e6a1a941f883fb0f5e0d743ddc51d0422164a35bc37f0b56128468c85a500721ef484640579a6a284402b89b906e225c434589df007627bc35d8805065f0cbc50540578d16015c3ff41cb8e4a09741fa405793be1ff44e6868b1a6a28440e583791316195c18d8d351422231c357870916fa179c2f48da300ae220c5068a691e3e175420887bb19ee01144f741cb93be1ff44e6868b1a6a284446389710ff2262c3e586b7142a1c2439283f511061e6c0e58cf713de2bdc4fe8e3b0b3609723fcc97113be0d043fe89cd0d160c6c1b382470ff204141bd89fd056e27bc421846716ba412405d84b68ffb1a2c3ff868b101e0e7418d8d351422231c3fe897106e2277c4dc838d141a190c34f8a8d0e122df4560879b0bd20a9c29d47fd8d16203c69a8a11102626e43fe89ef0d6a0cbe384832f19ed204e4ef8d3514221a2c4078105071a27bc50684672069203e69a8a1113160de41b7897113be1fd44dc48058f161a2a3ffc78b14151ff669a8a1106e2277c08289708d171a2c4d147558e121994194879a8d1734d4508837712e20db44dc89df06ce1a2c73986968e9300e463c4697810a2732345c3671a6a28444ef837513160db44dc837712e227f4463808515723684177868b139a083c2038bf1141a1a9434b879b0f961c2450a8a0b16e61cd407285471dda38b2356c2d30d0d1a5e69a8a110d4a0f043cb8e690f960bc45258a148d171e741958b548cbb2bdc01d44498f96285221fc1750a750e0e0e3822485f30be440e4327864e00244b84327823e17a42f388c70f3610fc1548583096e0c9c06a880b06462e3c3168449070635fa21fc5e90bce15f4199830d061e1e6c15484b70386202c15e843f1aa20e0e2cb819b01fd0c5649488c713fa0adc7ac8b7116aa085c192877f088609f632782da83af2834184887f1a6a284450a83091c5205ac49488c704fa08840eb82b9096e33e418a41d78706231c69a8a11142a075c1848e2912521d2455482ef08bb162c3ba43839a6a1a94508427d918e34d45088a15061238a40b5892911ca09f4352859284fb097415c8253038612dc4078b710f3233e42888bab0201075e1848e2902d624a404286ad0dd608745d78593057220bc25b827d19f2075c18a41cb9a6a284419789ef0d1634d450886af0e12220c03e831b054e0f040f088c707060cfc06685830b02118432e85e90efe070c12081cb109615cc1e8432f8e1234d450886af1106078446388770f36119c72f8b1b07820a9c82480cd065e192432389a30baa117419f80d113be0e444b845398bd20d0415b8d35142227f4357807d0e12231c67b8c970f3627bc29c836d06e2268c4b8868b8076277a29cc6490ef61abc27785390aee0a8c3bb8771187a0eaa29cc77b0c8e15dc2e144ef8a7213ba342ca27007a28322ccca0b007a287a2bbc0fd06a20bae0ce8cea81bf160c82480de84ef2afc5b8817c801b09dc00684910aed003600686c51ac6128434b82eb0d1616a46ec85d28aef16dc4e2897d141203dc36b8a311d7a26bc1cc87e3138a25f407b88c1114606742cc42778f0e26bc13b897d01b628cc3aa85808ad71b142508117022a11bc5a1845489d707ec3638eaa84cb)))) (q (q (ReplayFast.packedGroup 6 0x32544ce837712d61e0c4ee8231009e053c1b38f0f13d60d741f882df04e601c455d8008894b053c4f186a516f627920a7c99d06ee25ac64a876506ce0c144ed83670eca32544ce837712d61d1c1b38765192a26743c689eb029e33c43d883f117e1053e1b3837712d619ac259878d046a053c4e38bf11d0e2abc0d38d790bf236cc2528a7f0b21053e1ce814f17e11e3611a8b81138e02148224305809e0c122e7c5cf001117462e88008860b1b3418245d98bb20022182c23511620ad41828bf08f0731e401c8231021e0e2c1b0476b8d4a1a0a36fcb731449044641f81108147028c36f476581463eaa0b2c0a302c91d6e051891c8e97028c6ba45c78146171a37bc0a314f51b96051904e80e3028c03846e381463f6236cc0a31e911b5e0518fca8da7028c7e846b781463322351c0a312210e6e051839a8d2f028c4c9468b814628a2328c0a31381191e051878c8c7f028c517461f814627da2e0c0a3140916d605185b48af3028c4bc45698146288a2a7c0a30da515260518a1a8a87028c36c453f814628d229cc1f9207502fe2e085c5032e02fa09ec13d0d2108de11b853a8a6b191c32485c28a5b028c5178a2b143a10e459a45218146426a01ec7cb1c42279401e80090bbe2c8a28ac6770f161e0a283c6f301261bc2088c0e1022113b630f8c0c89c715fc2c080d90bc5136605189e689ab028c3ea424981462d7c502418f8492063a14ac03d0011076e0ed829484f31a8c13c44b78056085a247c99d130a40c44f2444981f60e8a205c54f0a86190219cc025004e0ce21f3c7a513a90d6636b8a30865f2a9437b86f3034a15243e34327901221a413c8a890dc90c562bb82b886070f941878fc68267043c65e85a9094e3cec65b836517d204cc1ac815d150902f65618311017a001418142578d7a095a17dc7791c3d0bae10b85e3100e037a170c77f0cfa165a16bc30f05b50ade021859b0571075e4568192834708d43db84cf17dd063634186870c9a123a0b1c2d30cb5054607784d4825f05d42c040f987fa14d2072c0b505b9032e16b812e801300244ef40c188ce03e482685830afe03540a8856e8153066417540578e6a38ec24484bf0d0e193c112400981521cbc00485fd0f961ebc50a403382c61a946d786fd166a1b843b8863f0a5a0bec5444009889202a4397832f1346231c3e88a13056e1c4438780c1187e083c3d8832f01521cbc3e88a13056e1c2450586ff141e102c25b80090e221c3c06080571dea03945068751064626e41fe87530066062c15c87af019616b40c640e59a6a2844054872f065e268c46386a5153e1ebc3ce819d079e083c0e1883901ca26e41fe843704ba1dd42c9821d0189039669a8a11065e268c0ce86a5038202a439788c706820e1c73982ad08be27f42a382d31dda1a1a02bc0c107ce1f4450982b70012070419789a30152015c37f8a0f0e5e102c25b870f0e221eac463807712521e743d8820f078203941708519208606340eb89b9070e3cc41568c1903463c2a0c6c72f0ea2004c19189b907fa0632072c32f13461e7405484b70e5e16b467c831501ca28345dd875113720c8e1c38a5285c334d4508832f134602a43e88a13056e1bfc507872f07ce00240e088c70e221c3c494820f0c82154c2a185610a2a27bc82186bb00261dd46d5818d9d120392060c3e70fa2284c15b8009038234d4508832f01521bfc507872f0e12282c20584b7073a1c3c38887ab118e17a410787b10f5e06740c680c11dea10ec17882e1064e154c2a185630eea1d941da86bd01ca262c5dd8bf11371030603b80c0831b34d450880a90e5e1f443d78a130f62231c15b87110e1e17a410787970012015c3d5832f13460e541c3898b13721af418483fd03ae0ccc21b80e5076615f425e8d1913dd03063878711118e17a40e18797065e268c05480570dfe283c397840b096e1ec43d7819d031a0ccc2bc832f1346015c19980d5019a0cc40e080a9118e1dfc19181e3057a091c21e864d018228340d18f231ece3aba0c6c0a90e5e1ec446387110e1e083c428832f0dfe283c205839d0f56268c18489b908020b0c19385430a2a294c85640099a6a284419789a30e121c3c38888c712e21d2c004818d125215a426c80670f2e217c2358586896f0fc41a58a9f0ea22832205c69713450f9e37d87f9056f02a4397832f13461e646d0879b079e0ada08dccaf1c6e03bc08d4355861238a2097c2cf02a502a63fc832f13461f2c50a89291b42102c0978355065e268c46387f3139a302425b86fb0de21bcc14784e3064e1e741e083b901270a3c14480a9002613b45a08092864f231c38781c310f6209c400820f00ae0cbc4d185db0f2e0f9c0448bbb008617f4306856500120c9c4b883310d96222c18682bd01fe37444f743e7865e268c15c852b0e762b0c00980e508020f9c53b85ad12e1138e14782891a6a28440c5816b002626e42768b410126239a25bc79b0f320adc39a873b0e7a28342f383c11a6a284419789a3118e070c12e816b13720e341db898b026a39a44b8874b00122d841d442b79a6a284446387af0f62179c10782b710e602246d58898881734d4508832f1346231c50786ff089224d46d08c29164622d45ad83cf02a60b3c2f382b7833a070c107825d107210dc70488290189054e37186e50ca2141c299876b09c5) (q (ReplayFast.packedGroup 6 0x1d943e8844f06ba1ecc2fe86510e7e270c384844f1f5a0d7426b8ebd13321d9445a80a30a46062c30587a51c6216b426989b10b42168c41f84a90696300a291c651089e0d744cc80990e861cfc4e18de51166059412387b10e7a2b0c12e883705721c2435a80c50eee155c10783cf0f35032e0ce80cb0801137e1f685ce89b71f443b244d78e7e0f043d182b597f6270a149c7330ee109ce7458e5284cb24c43f040998ca2026475e424589f21bc2115cb7d0e7d02663b28099041b1f2c4e240998ca209942af8165009e1d942d88b0106ce1eac04c820d093e04344de801305fe09ca106c7ab013205943b283670fa216c402781c1027e2c0410688d11f5a1b3c118827103f63db2106c165009e16c43b287a5160203b423f8c12813305943b283670ca209943e8855f009e16c458081c10132004c086822b014e0834122422b82ca013c3b285b116021944132855f06ce07043e880990026043409f80cd05261b3411584da8527059402787650b622c0432882650abe0d9c0e087d10132004c086813f019a3eb46e6822b9f66333204cc04f013208cc1158d811f5a0ad441f42659d7a059402787650b622c040e08367089e0d741328293013208cc1158d81137a20fc3e88e41056b12641184293809e16c458081c1052606ac01c8d80852716c402781c1027e006c4458185014e24c412240a78b620704027849f045e126c0538d8084cb16c402781c1027e2c0414989bd0d9a127c15a84df1b021f4413281850a4616dc25f444f8f961d92149c5b1009e070409f827306021f4472086cf134a137413884df00f607ec22780e084e709cc3678292803716c4027888b09ba135c0c286cf00362c22149c7d11c81037e6bf8ceb0aca0a4c159836d01f6201c4328ecf01bd1a3e35486a50d2d19ee37f8a248c630c6c1ba81068ae717842bf454d8a6a173a297d08d1e860d7a28cc0eb0ba5143664c857289f71ae46b744c3894e115225fc4ff0bda01ea0aec15d035d12c61b58578859b0b3425842d18bb2174c28c82d089630a5c77344a5846a1f121dec2211d6109e6167827882cf13842e7401982ce006407141db877a3d140ed44978266043c8048372891705841dc43738c2613ec009436386e615e2166c65705990c862e78f7d00110c7e50186ff140d0b3634586fd0a910a5e37f868a8523319c27642438c961d0454a40f58bbe159c07a42258ada2c520decc030f9d053e18d83770e8e02144bd40ab847602aa09dc52f1c7e12c428e410b8ee214343ba40ff8522004a05cc1bd0bda1902038c60b14722f9a005c99d06ee25ac0a789e30eca002c4ed807108fe122412189dc80e326741bb896b192a1d94038878313b901c61b3899d0eca28dc64a86b706ee053c4f1800b13b602e416186a5094a01c458a8b910bfa066c064805713d502e6352896b0e9227740388b151722042c00980b90c122a2c14b40b9833625ac05c87e70092130c07f84bf0d0e193c10882251e7e0b4c816410b81da066c29580b90fce012426180ff15da1a1a07fc5fd0e5e1cd43b489eb1cde1f0c31840b981da200412e80ff0e720c3c05c868704220b341698363075e1ec44e3841d13d501c63bc856d0d020a5439a89ea801726741bb896b192a1d940a78367001601c4085874913b9042e2d8804f0216004c18f84570642304c09d8582864316243bc8320863f16242af89e309ae137c2a6849718fa1b3c4f08643063e0c863be8670863f278c4f08643063e27ac7378ca2863f278c56e89e08017053c4f18765192a26741bb896b08fe090c4ee848b0b62013c35285650016190c33d864f13c21b3c6e684dd08ae154c2bf85830ede0a9428980dc80171d944ce837712d6002c23f82430ce1002e0a789e30eca32544ce837712d611fc12189dd0aca122c2d88367009e042c25988bb061e0c2c186831f0642002c4e385810b06217c22b850f08d6135c56085b30ac2157c4f489e51de2004c313c28f0f8d0d1e3bc834680bf018402f40bf8efa02fa229c4a708a50ab620382ac88f3159c23c46238f1a3e92283c9390a0d000e37f80028bf7388c3f945d780ea3ed22dbc5b70bf500662db801882cf16dc0b340098bae00222e9c5d30011185e813800881d703ac004415982b2002227ac4f50011172e2e580088b9b1734004415582aa00220adc15b001105860b080088c27189c00446118c2e00222f8c613001117be30880088bdb17c400445358bde002227fc5ed001113e627c800889f7188c00444f389f600221f6c4f30011007600e84a709fd0d1e3bd85348673009434740b78bbe02da02fc05f07d9012e19c83468047008c025435586da0d52219c3fd0f7d029621980a4855b0e1c15642af8d660aba3e9c3c90fa520167dd863e8fef3dcc31f46c18d821fda3ffc3791609037601280dc8ff31b0466e47f3a0be2202316c0270c59109e35484268bc700a42f145d5804e17522c7c0290b1d103e2078eac8647133c19147f18d9a26aa0d6c0270359149604c888682df0dfc0b745178a2e1492264c6cf1c190b561c782d483b31b1c0ec42918b561322049c2910125017602e8ae4811b02342e047d58d5e0d623decf3902f51e9683585c08f1b298431f4747913a0f9a3a1c7430c3d1cfe80185488cd71cfc1f3435d9f6e0d6216fca3b02f5041e0838696846311bc6e640718eca) (ReplayFast.packedGroup 6 0x131c588853a858302641b68eb9135e349416f89a70582109405142c181320db475c89af1a4a0b7c4d38265078222bc6058cc501f21ec44cd83f106860ffc601876b0d0e164c159864d08fe0b6c059847109e21152101c16501320db475c89af1a4a09941e080750eca0c0410182c108ca028c1448a4f1335119604c836d1d7226bc69282df134e10967c483e986861ec21b5c3ed00f507de01c81f684cb02641b6826509b626b2132c09906da3ae44d788af0f3a179c2f482651342159455f879b17762f94388817c84cb1e742ef85db030e1d940e085ad0bde19042a982650d361e742f485e702ca02641b68eb9135e22bc123879b17761c24388873f0b161b1c692877484cb1e742f485df0bce176c0c3876501320db40e081651d7226bc3ca88af06ce1e6c7708bbb0e22083c1ab87a50b5a17bc13286410b9e0fb46dc43579c762f9415c4265838216c462787591d72127c132811d057e3e7a196c2bf023901d603a818683e3198c3348649054e17520c3c0991d7a12c40bd40778c32109203ac075030e1bdc03b873f0df607c43bc86e50cc507c603b8075030e1bdc30f817b0e7e1bec372832d19ed06263cc863e830f1d943e5816500ee01d43b283670fa2061c371407780ea02643b2816506ce0db475c807709b63e7c0c3c49f009e07042d887591b022a640d58189030e314c3f741898d9a1904052856118a61cb2070c15b08da062407084f3001101de26d874301320db445781651d7226bc03a873f0df6091c4d6807716fa17a406140778e86059404c836d1d7226bc39e89ad115e01d43de873f0df6091c3cc879b02f201dc3bb86fb01320db475c89af135a01d43cd87990e761d9439f87bd01720a9c67b40b98a16154c0bc85db038226bc457853b07ee2cfc2fe83e90c8101de151858b018a2d1423288390c9207c4334407581320dac1b68eb9135e01dc1ab8d250e761c644d68ebd1a161c6c45780750df602e42d689a10f322af45f285db0396266c319850887d326b445789af0f6616b44d081bb8c16072a05cc09906da26b40b28eb90eca3af40dd88af135e0d9c118856307d20fc41a587b3133617f404780b88463013c6278e5309d63db424d823087d302641b689ad02ca1d9475e81bb06ce158c3cd8abd078202e421d861105fe004a1abc07701320dac1b68eb91a450d1655e85d280ef02641b5836d115e059475c89af1d7a01d437d82470eca0d9c03b871b1a161c640b481bb135a030c3a1804f0d9e04744d0851b07e20d141fb842f13363bd41ab83d18916004a03bc4dd02ca01dc3a186cf0ab901de1b5809906da3ae44d7876507ee0ff41a286fb00ee1aec4d087af18260fa43e888491dc21dc471e82a307a101de04c836b06da3ae405189af1d7a1bec3b286bb038216b403b876f0f5e154c2fe87d11f1619022aec36b0eca059475e84c9009e16c44d287d10e55137604c836b06da146a08ec5af009e047426e813f002609940c183568a373ae43d889ae86d71e1c31f809902f60dac2bc80750df605943b283670382146c00982ff010a1e6c1f383c1081210ea28dc7870c7e1bec5fe876502f601d43c3863f0a361bec29e455589160f9a29ec17b010a0f9c55e848a8a370d2c283c08507cd1376086811d8b5e394a03ac7650f9601d2089c04f013a127c24e85af023a137417885530ee501d63b2809900ea0db43e889ad0df6044c0518799157a176c21a450389f2173a15fc04f0d9e157c2d88c4f191a30b2061c6bb0f360bbc06187708227026403a836d0eca05943e889ad1d7a07041ae88af048e1b6c39988c9022601dc03d8f8b0a06157444587430d762c8c2f48c292106030e5dd82a30b1501de1ae873302ca1d941b38301057e2ecc21d407580ea0d7468586610eca02640bd836b0af207040b2836700ee01e418080c30f6101de68580a30e461d9404c817b06d615e40e0835d00f63e2c2ae851b022619042d685c1001e173a03ac7650df601dc03a87d10a0e1caa106c55b198a17b42f884f90419141e3b287d10c7e2af426b42b58d8e12a4337420d8ba2056c1f340c387e20fdc21d8ef507cd02663b2820d056a026432880c31d7a059445a87b10f66028c39787350bfa26f4363832b0f4a1804283452380f614260ad85d28a0f04f447c84bf0b9d0cae36385ad0c42381c11786c2856b030c3c3865113860fc44cc8ebd0eca05941b381c1056a02144d8832b18a610ec3e582ff06ba2d6c3d7804301461cbc39d865b0316004c07a84d7897e10d627c840b8be2173a195c9c30eca0f0477a879b0df63fbc72e829507da2ddc1ae43298c82158c29e840b0de90ad63b2820d138626646d08085033a059412382b51b5603142008827106d0ad63d687ab1386266404289b1033a17f43288ebd0eca07041f880990e861aec1b387710eea1bec7f785550cb60b0c16982b508760f0477a879d0bb6397426f42b59386266404289b10ca23af43b280990e861aec0618165086a0ad44de868708fe12243d285ad0b410ad63638c03056a004c3a8850707710ad63e78195003e122a0cac5ad0679030e04c87430ca2266475e876506ce1cfc35a84d7089e0d740e0852307e210ec3e882f113861c246f280c30f5a1dc2061c9c30e12194435a88b30eee155c15a804306560ca418e83cf08be19940e1819503321de406185088a47))) (q (ReplayFast.packedGroup 6 0x142e2fb85ef05ca174c1f6850982b601ea278c7530ea213c4283c6110025132605684c88a031ee43ba44858a6a13c42a0848489e31d4c3a884eb802605842e944dd8ace334226dc46714da131482485570bd5134682485ea89930e8c58d44b582da1712053c71f014d12c62a084850c2217c4252c013051e10645fa448b869e1dfc62d8853048e150a242c5350a9a0fb42798ef100f614640ad846c88eb1ebc554853717950c4e3bd83090626189434e4305860a279220ac3a30efd0f7e67b8b1b1b161dec6bb83a287a305142e1438b8d8e417c26882ed09490cae2b38605066e178428043058f0e2d32172c5ef0a99079e52c81ef03ce08ae5ad88b50e6637b40ce822a85af26d42ba89be859b01b47bf40ef8a8a3ca2067c0cf01de048a15fc30d05ad0aee1c5830484f326bc116c791134108ae13c8a7c83533bf44fd8a09090a17fc618418f971a1be20c4c4f50815061e15d83de8307055c3a7813c816308b405841658c861cdc54a411d833a1652089c23b016102960c7834e8147407c3b182e71c8d02661ea841480eb00c41e8404f89e61bc201bc0eb0771006e26d801b006e0d6414a863f0bbe05ec1728e58806f006c0c38165006e136c3d580990dc6127c2e086cd00ea028c027876506ce003c0e085b106561b646c080a50915026600d80750cc20b34051818702ca00dc04c876506ce1b3c264804f0226170400781c10b6226941188c4f1b0201ec2b48a99030633142aa41138382044c08e40758036136c31f818702ca00dc02780750eca0d9c0c485fd0352176c11585df077607042d887591a82174a115c1a90bb606242fe801b09b61eac0c38165006e1d94371849f0b8218043ac8f650ba506a600d84db0c7e08ac26d8037003601d40c381650eca0d9c118863f02f60d9c2b48b2507ce1b3c264804f038216c44d283bb00f6156c15f811d0b81062600d8037030e05940c4849f08e9062600d84db0c7e1eac0c38165006e013c3b28367038216c43ac8d8103520624258873f0dc61c2436680a50a7912c601b81870036136c31f8075013205943b28367046215a42ef8cc507760f9a0c4c037030e05941b387650036136c31f81890e121524118847596e615a20c4c01b09b60622232c28910060d2a139c5af009e09ca01bc7650fa200da227c28920020d2c2e58c76882b080c018875107a30d2c1e8435d89f20d2a136c28f0eae1bca01bc44f006d088e60582230c9a0b6a111cc0b0d061a04111841480ef18fc283817a806f006c31f809902f601d40c381650eca0d74136872f0cc21cd42b482710e7e00dc2d680770a0e11762d6803103ed00de31f87090b8200dc1018e3107cd10de2d681f684e31b1c37884750cee07ec6338425027909b61ae801b0c3e01d404c816504da09c434d86a70dee15a43d8863f07ee0f9c55885db0bbe173c2e9847502c219dc0fd8b430a3109c6136801b0c7e05ec1388da106ba061c3b2801b0c7e2b9403a809902ca0d9c5dd8a4f07ce179c21b83e90bd2083a21bc5e715ca091c22e85e50ede0eec166427186ba006c31f809902f61cfc384876f0c7e1c2430f8ae50aae09c43cd83cf041e0fa65dd87af086e1ec2138cda10c7d09b600d863f0c3e09c4115801b0c7e09b43b6879884db006c1ae84b1013205ec0c3876500ea05941b3826d08ca0fa42b384b50d0d11962b486c708c909b600d826d0c7d12c600d817b0c7e2c941f381870eca01d40b28367077609b2138c01b013205ec31f835d030e1d9430f807502ca0d9c138869b0d4e1bdc232826d9646028a117c1fb045e09b2232c5690c7e2c941f383bb08f611943d7447b83f611c61178ff8884b16b401c842488cb17f430085c10b5a10960ca86c284e32c941f382470ede0b34384854907762eec3d786070c0a09c2057c30107ae0a2405743bb83820d0c1a5836d07ae314a1b6c1c1097e0d141f68ef501c201ea1a2d043002618442e7434389f2175c26b42718ede1c44045847a84cb0224306424582c206ba101c03112721bc427c84f307da0d2c0098ef50f9d06f639e878481731d44122401b830e1d940e0801b0e8602641b680b91336059475c84db135a080c13283c100ea091c13887a50b5a0bc438487070e7e00c403b86c70696004c19e81bc85e32af43cc85ef0bb616842e7864109521d82138c9af05de266c1e088af1c7a01ac29d80c3157a0a643978d23097e0384053c36b0de1006e04c836d0172266c0b284db135a080c13283c1030e1d941b3804f0d9a127c0e085b10eb208c4627832b1b023d9439f81ab07761c2447e8271014e006c31e8344817302641b6818702ca080c05c8743093e26840278eb9135e136c4d688af0eca0d9c0e085b11b02062c160ce3b039502e61a182f101320db426d89ad04ca0f2475c89af07ee061c3b286bb05821ecc3cb87771bda02e21a1c26501320db426d89ad07960f240b28eb9135e080c1e088af030e091c3b283670582179c3cb81c108760cac3a186bb01861cf439d858b01721dda195c04f093e16c454c8d80846307042d882308583099404c836d09b626b41e583c902ca3ae44d783f7040622bc0c387b316fa17f439f82ef0f622eec107872f06ae0cac3d2420381320db475c876504061f447cf420381320db43c389ad04060b0403d81691d7226bc69282df134e099445782ef198a) (q (ReplayFast.packedGroup 6 0xc3418782bf057a085c1e6804b0f35123e6a387b2891b15dc1a342778b3609da242c56516e238ec2cd820f05720d544d944838bde168a23ac5cf09e61462234c4f30985114e2f78d18889b00cc323444993d200ce3e8803288571f2c50443c5878a26a2135c567163a17842ee851f14ee0a9c13543ab87561b342508613029510561bb8d8687e7133c29743e38bb6404a1f0c44f09f2175a1a6c0e50699063e0c783df899e294a0c7c9451006063c10243c586ee25da1e1c37307450efe50b873507e5075e6628bbf195e0c441fb81d68757149c68f80451bb23ad41d3c4f30bb10e8e28184ea86d3273c58d89c8867b13cc229845486570e8c3314107974a041a182c2b305720b6c10785dd19f108c61ca823085db0b4c360422984520bb45df42f98e6616cc59a88dd116a2d6c53e8ca703920b3c14d83a504c10b9e1a086010b362aec02183f10cb62fbc63641a7870a08d47998bef081e069c267854b0a050b1e427877b063223a416e846109a22d72150c565134109f63928c0707ee2cfc5278caf0cfe06f407d858d082909a607d842e81e3011c3ff8125036603c417c410185ba202c15c81010fc5099e20b827d0efd00ce3e1803283df123477b405d80ba22ba0f6c5670bc237e20f3cb3713b106460b086110ba502a662589a6814f3b5420c8748812f38fc3dc40638ac211cc0f740338f0e1364182803280bf260c3c18968806702a4019809704d216ac2c488bb13d627840f3834103be278c67a864315ba2b6402f847f0322271c392908f0f620d6c2fe83fb0b4e1474053810f00c60cac4b54191873a064477e87b10f5e058e0ce816283cf27844f580a90066025c13489b304ce293c4e381911dfa159c5dd87b10f5e067415c82b303ce278c3218ef715b1079e432819111761624259867903ce1e242498985133a07b415082c684cf26cc4f089eb117602a401980970e5e33d41338d1d130a0b8c37987890df626740b581ed1c3206f4150c6cb074508ae2f785a083bf08ac0ef87530071077e11581df1a3d08ae2508d6b045509a62d5869b04d214fa0c8c50b0e42064204bc9eb09b2025c05482e7117627844ee89c70aca1abc71d8a690f624244392859b07e2097415089e30c862b6c1f283190ce10a863f387890016422c259824705763c7c594804d12d60a844ce42e785ce2782176c1d3044d0b9e3978097015227744e38cf50aca166c0de82ed13660b9c182c78900150bb6446878921150b9e4ee88bb062232bc2248670812f025c26c42e582161402053c2b904ba083c05684691785025e1ce803313c22774357809711c2029c3c489e3133a190c7b08f810aca1ec42cd847702c5025e2b288bb073a33d439d873d014e180455d859b012e196a163c5670efe0afc230844d0cce16e421541ef87da14a2019c0a9006613640f789ea84cf128434a822b807234620f7c9e10d5e33c44f28267138e12cc45a872507f60b1a0c3c4610d5500ce4f582670152061c3c4822b073a13644f2853f17ae278431489e3133a00cc2b381ee858f1dbc59a8aa908d20eaa115c48f03cf12842d58d190a4e1b3430e8039067a169434a907d022a0b9c63483be830f061c133839d03ce13620f7cde10ebe08aa0f3c9eb03de280c4ff8cef13421abc0f341ef93ca27844ce8565194e1e7c357830d03de08aa150c0db1ad1061e4f58cf113ca278415083f1030d0a8667887b0815302a426c41918a6a0b9428585ef0ba6140c27983e10512058400980eb076e0bb480a40a78a6a121427886110be21504053801307c6056c7a240a9815227aa0b2c5570a261dda060c6431bd612243da40a9860a276c3c386bb11761e544f08467032202a424189c70e4a0fec0b287af058e030426e85670c0a412412e82a1066d03064ee80c1138d0b1e39284670d76159471d8b5d11c218d4824825d109e17ac0568d2682cb0fec39283f108ce1aec45d8cf50e761eb40de825d01ca277406084dd0ace15cc19b83c50d62267478f89848183119c35d88bb0f2a17bc63c878912d6002c4ce8ae919d20f0c06040e58aca365c6758d0514d20392054c9e103220fc4233839d02ca0d047808789133a02a43d784750bfa06741b4865b13ba0b4c2858ad90ace278c82682c681530d041ce83f10e5e33d439d873d0cb612c45fa80a90ace0a3c4ee904d00720b1e099896a82cb064423386bb117626cc1fe83ff058e1ebc2fe836902ca13742b38605209209740e182a1815a1dc41508cf682cb17f428e848502ca278a1b4c8e11bd612144f142c793660ffc1fe88bb0e5e1cec3d6825d0a82025c4ee850b0f1213742b3899d20920f1204bc565012d064623386bb11760f7c3d88ac30f661cf41b489c7058e064426e85670c0e29b4824825d0b76070c05683c50d622c6c67b81f10ef60a6c1d341918f6617f44ee867f18f2066c0c8878912d6002c6d8899c858f1ecc5618467117626cc18884c909ba159c3038a6d209209742dd82c7038513264d9867f02d61e244ce43698f6617f43d8873d19ea2b0c1ef89dd08ce22ec1b484850266159c303896b1a0a412415c825d01a213221b4c9b307be277445d872f0e761cf42a087890a1626742b3816b06d22cbc68282b9016a0e8a1efc4670d7622ec36d85651c762aec68290490f621ecc2cd8cf50e7a06f42fe825d105e121405683df138d) (ReplayFast.packedGroup 6 0x24e3688da10a6a1f2c226809311be271410b83090a01024e12386d11b421a9429a839d0cae1cd454f8efd0f5e181c04988b30cb6083c26e887d09d5024e6d086ac806706dc2c48125052a033c46789bd144e0c24054898f0d7a1bac2198c3902d619fc1f8803305de0a3465f81bd07d214ac41486fb215a0fb477a83b701260ee2061c3d7089e300c28c4033852a289c5108d7d006610c2054c1b7019e26f41848295144e233c2c48247018625d405480db079e0f3423983ff07fa0bbc14687e9103606f4741854102521aec02640c3848e06dc06789bd052a289c4678125089a0cb43148a2104e600cc49480c313e5033e2f78125052a06dc1ce86a51b4203cc37a88df132e2714211821d06123fac61c80ed033205045b58d9f0d0e193423f82ef051a169c0e1881b0b5a0af40af80cf12f91bd62c4839d0cdb2a7c35287350f5e06746d082ef12520fe418483fd1526147433686ee81e7368435285ef024a0a540db844d0cae091c37a88df138a0c2461c86fd065a25f428f82ef051a08fc0798a5c8dfb0a5448a8fc10d6628b237ac2471b4216241ce8735153e1ebc177892907f21ab61848a930ddd0fe645983bb851a09920dbc1251cea06dc4ba8e771cea25d43e58a27119e036c1dd8929051a263c40d8e830762048c4f980ed0b56120a0dbc1251cea11343e58341073a195c6d081b707f21b4429a84e10a3739dc4be44e18d4a1cd454f8dc70f5e181c32d821f05a61dac3bd864d1526070c41386f10442258a1fcc125036e368473a87cb0bde0fe446f899712fa036c177892916c2070c1d48b1d0bb6173c27082811f8231cc51642818bde174c0ad83c309be10d414043f99cea0d042c4839d0e6a2a7c3d7826500020a366d082ef1252083a132c19d10a221f41328400836f36843528e75080e11347e48b0b0cf610f41088a6305de24a40008217057e14041dd8343036d049628d88af1d72269c4d7899b1a4a2a7c3d783fb024a268430481ca824b146c4d38eb9135e000c4d482df1a4a1ebc2fe88af1336023c54f83f907f60fc435685890a3a31e42958aa91bda0d6c2c989650eea1bec326864f215a13cc7e4828d12fe03b412583f50f920492378c6a50e6a2a7c3d786070802028410d84dd170a12e434346ef8d4a1cd45dd85408d9f1f2c4ec43e3832210d400943d9873a0b0c73e865b173d0eee1c2840701a619ec27a818909460f8c22a432d872a07041dd871d1a1612fc1ec80e084e70e540e08272850b182c1fd87b284e71b3c1968272844308fc10b882503e60a1416d40f38442302c1a980f307d51b8e25c87748dc314d41848c371b42085c280c5df19f2140236fca710afe196436ec44309c91506107858b0a811ab64d38999198a266a284c4890d590d8e28488e684172e941b1817a82570edc1058ef502c204ac075449d810a276224cc499093a133c7e446d98ace15744d0896f0bbe2c72361cabb0ab91b064d880851331008620d802082bb045c5f4815c8b07036c2c18c4516d91ae672c85a48d6f1854263409193a2272c04889c88d6b266c5ec899907ee38a43f2447382d60d5433f42b1856212fc0c8446f88e611bc77a88e7119a056c7fb80ea8b1f15943258cad156a2c7c370830d061e143c220858e8d67192c0b3c7990dc2176c0b343d189fe0f8425f42819dea01ec14087c685fb0bf41e841639a2e30140b18b468d5708cc3a98409051e38d2354c0850b4919ee398840f1e8500ce019867a89d300cc274414f8066053a18fc033063d1a8601986de8d2b00cc7e7452d806614b201ec03300791a26019891683ff00cc0ff457b806615ea341c0330e8919de01988ec8b3b00cc2ce41d180660742338c0331ed119a6019901c8ccf00cc344442d806610b223cc03308f110e601984388c9300cc7f342c580660b12323c033160518fe0198f788c7b00cc808463b8066201231bc0331c9918d601987f68c6700cc350462380661e3230ec0331f59184e0198f9e8bef00cc40f45f380663fb22f0c0330dc5177601986228b9700cc7cb45c3806631aa2dec033206516e60198fc48b6f00cc46d44d5806613522d9c033145516be01989c28b4b00cc31f4595806626b22c6c03312f515ce0198a248ac700cc5194561806627e22aec033140d1556019872c8a9b00cc50e454580661c9a298c033132901de0198076884339d44be402f88420f2c017442181761a7c321835b124218dc19b802c87cb1df418c859b07ca096415c8c3310de139c16e42918d9a01142108290894b12943c08770894b08fc4478c3d0b1614c43a6419f846a067c3db8109094914ce0198cab11b639d44e18309180e22f457182b902ea083c1c48da48a0b00cc50e8a2b0c4615ec46e8b5b116a0b3c2998505033a1bba2a0c3e90ee914f64e5838d136d14d63878b2088bf36ac22f42f98066287451588dd16b616f417c45298c022e1a293c191035f02e454b419f82c2045c309841b033e06ba28dc0850029144e3cb86588a170ae40de8aa9184d14062b3826689e300cc3c944eb8f6206740448dab05a61dd43b58687091218ec42c44dd811236ac17244d18aca38ec04b8cab04ed13265dd879b17ca38ec13b825d054621c42f944c38b36196a258c03313ae0e344e1449396962d1c68b82d307c9043e08786dd0e91012e1bb892910ee2c74826877f08b2))))) (q (q (q (ReplayFast.packedGroup 6 0x26bc00189a90112017c4d08d2500362dcc116860b0c12024c3d8405f8036101c73a80cf020e3f2402f867a8113001c75c89af133602244d088af014f34a40dd8b7280af1a94038841f00ad02260038eb9135e22bc0478589000e3ae44d78003135234943528005003603740838b730f62107c1f883fb1f921474279852b1bda1bec85640338b5612641154007800a006c3188377000e00cc04480a70f9625f4504856d01e6287c2a389fb172203b439840f38c861c243cd831d0efd029e3e584208113001400d8033000e0ddc31880030112029c079855b12dd03ce1a085470ab61b446d088c313da377439a839d0d4a1ebc3d88dc70c0e196c6d5810b038621ec27540a7800a18c400380330006022439a88e10c6d0226002801b080e39d433d8fc9078a017e25184f708aa159c2ef8b98806700cc04286ce8067001c002837706ea006c019805f0111024615280c50ee902263188085029e151c048405f810a017a019c7ab0065001e00283770c62006c14a8007011225f405380f3065a151c36940f38112001435285990c861d52044c0050036001c1bb86310682000c079844d0e6a02243d840f3880e0a5473a8977019e1672003c295000e127206ec5ef18f1001e14a80050d4a006c39a8007006603745b9860b0c1218c41a08085029e151c3d889c90a12196a06ec085139500ce04284cc800f006c2f78c79029d00160928005115e3ae416f89a7135e34940018a9f0f5e067401982790a6a3bf406e899901f2302c15c82b3090e20c45958007041e2dac2f2864d0f3a139425a400781f209744388837057220c41598c0b090e14d400186ef018a17943ba879d0ab205b411185c5000e139206ecefd0a6a2a7c1ce83411cea196c4b2821f0dda159c2ef8e590e2218542bf80d1067100ce00289a71d7226bc54f82df1a4a1ebc0ce8003135222bc092844d006618241cf8093133203e460582b905660b74015857101f60b82049c3f1073a0d041ec865b0dda1bec0494033953e1ebc0ce83f1000626a422689a1006625fc067899901f21ff2067c281097e13fc09883e080672a7c00189a90f5e2684177819d115e1134123832d12ca00cc4cc80f90a3a2aa41ad82a50ef218542a04033868619ea002c005006612aa054cd9704a203ec3164087917a06b43cd4033810e00cc0028a010c021ebc0028033010e2804300872f01ea18a2043c033000a28043428087137a0c2449480a9131e1bac2198e3b17ca2dc465f40a9889a001404389bd12521a140198a01024a02a43d7860b0c122eec5b88da1197d02a61848685140218a4196897514de0fc40134087800a1a140928295006628041ce844d0682101c0138087131e1af43d78e3b0f62182c32d82c905861dc484186fb1442024e1a190ad00260fb40b088e6810f113409280050d0a101c013803314021ebc3058b711b4224a412388cf0482083c40e88390366021c66b86bb0a8e016c7978974810f091c3428407004e0a5406290830ee2288437d8343015e42b41f68362804f1cbc3148e7d17ea0f8c14484be800b00cc092844d0cae1a946d080930a6a1b440028025042e021c013856d073e0afc3bf80a908521f2c00f40a9804a033a013c39d015210aa012c025004e2b8c459408781260494019844d0cae0e74054842b0da214d46d0820f0f960372002c44d0cae0e7405486d10d4a14d46d083410f96282446f856d041e070c10b8851101221a4002899701ba0e7c6cf82bf05b632b413f8087080603cc2ff82b905ea086c16c40f391be1a941128a8b016b0ae417a82e4810f15b40438603028e35c2002c6d11b421a9429a844d0f96237c11f8825042e083c2b68657048e03741cf82bf04ce00140f98221066a25f405a8547172227ea06ec72f0f4e0fac30180f481531b4435285351b42000c39a8a9f0ab63bf43d7819d1186083c0e1823f042e214415c881110d220945dd86ed043e0b4c37884870ed607cc3bd864d06620cd42728512812700cc092839d052a024c05489971412237c06e89c508460c242a880fd02823faa06ec2950152237c0198a090126265c6d086a5024a113432b8407092224a4177828d0386019c10b885f01e6367c1cf82bf05b6037467c8207066611ac3cb8b6319aa066c14140f3852a1cbc3d383eb1cfa062c5fa80130512135a054c093006604941ce844d0cae1cd454f80f306820c2454980a90aa219b2079c39d15e21a944948da1051a1cd43d7819d10a2099420082d320aa1372054cda10d4a22ac4c4892905de0e7c0674093852a36840198125089a195c12380931412237c05489c518720bbc23b864d019d02a614a844d024a00cc04988df1412091c6d086a50cae101c17780a9073e2ae4067c23f042e209415f8b8f0c9e03740f9833481530a5439787a71cfa0cb41f185db07dd024e1238da10d4a1cd454f8089061203e461c8a9305de1502044c7350f5e06741238da10d4a0e7432b8af1051a20e4428887d04ca0314200860909d62ae41724033806602240db89bd0f96289c18485351dfa30dc6d08bbb02d632fa044c1250f9600cc0db8589073a1a9429a8da10da2024c05489970846237c4e2821d041e0c241a7885110c6066420281410112307c5c286870dc60632054c6d11b4214d439a8efd0f5e181c054830901f22a4c0be40a99166260410788510de1) (ReplayFast.packedGroup 6 0x115c009833d0f9d057e001872f1a46388c10183c30e3a12fa09ccbbb1656150201bc003089a032c229809300ba17bc32b8589010a368409c897d13f627144ec80db14ee147c1848c39051a0bbc1e0881b042e057c0798823024607cc07681c5038e16a41a784a707e200da09cc08500ba000c226812920a204e40b58bbb18720a34003881b037a0ae474187af07d237b43ba86fb0dfe06340cc80f312ee0f44293419992da1f6459d851e831b25a407989c88317011c0a7820f02db1c3c2ab87990a1e1fe20a7c1bd0572336c3d74139851a04e2094cda100ba091c0a786bb136a25b43ec830918760a34177881b00b63a0c094414f848e0a34494813902d62eec00341399252206c741887d010a259c06d812301aa0fe40cd8ac30c1904be4d8816b177630e400340cb829e032c45789af0a6a023c2b385df157a397409784c68197053c04980cb11be27141848535186e02146d08067048221bc40b85670bbe15fc59185810886196425780b68197000c226813918da14d477e80ca804f2eec0b5802681971b440128da10482205c033886f0ace177c72e85810afe2c8c065413982da04e20bfc5ad056a10da0bec28d157a2eec0b587671b860ae20b6c5df0ace3bf43ee8151851a2eec0b582b88273127c1ca85ad0ace177c2c08b230f3203344df86fb02720424138414f8b5a070408f8093000611342c484530456120c25384a9021a20fc0fb8147029e26bc4bf8999042a266c85882f10cea06bc383414f8006024c0a7808513b203f44e2414f8126000c229844d0b5a08ac2538483107e12a40fb814720a200940e082c3021a03b4636814f01fa05ac47289c913060a340de82b90f5e0fa466d824b0ee9053e11584a908a626c485882f10cea06bc7f74147872a1b1c17f822e82831b1c2fd8ba31c4618843e78f1c81fb16b41158483094e12a4086883f03ee0d2c14590b1076e07845de4093800611341a081e50122024c4b288af135e25fc07e8125811e14d42b38e5d0d6e2af207ec6bd115e259422686570b12114c4cf8047019e2c5c66d860d0a3a21f439e8e15042620846c681f4819f010c3d787b30e76351c0e5865a8127000c2268091012639dc06740f98c0e123a067c8a712fa021477e85670bbe14d43ce8799079e0f3437f8067048221bc40b86df1cb1032e32c83250db9024e001844d012207941a0858908a6021404980010196036c494828d103603cc4c18997080e03540678265116a2642079c0db0595035640d8e830f5e1ecc09181990379032e6d0905113f627244c3840701b624a417780cf16c2070c4fa8f0307521bfc5ad84dd209a37b419340939b4202441a088a712fa25a420380cf04c625dc494828d0f621ebc37f8b2310a2032a048c1e50e29022661e8e4280e3157433c84b309d235ec23b40579ac6371402b405f800615b4173405789421b145a8856b0b51009e77e853502f9001e6d0828d05de00160de854080071f2c013800300ae14c42b98595000a163422686a50b6e19dc2b187af0f62067402f85af000e15742ad8e3b00e1017e1bb8309043a111c2c9815111c9001e00185630ae61654002858d06ee19dc3d886a50f5e0674013839d00ae14c422686570682001c6e3865b1b561bb4169825102160aa40f684e0800f158c33b87b107e206742b986a5019e001c03840278006009c02bc7cb000600142c6805f0aba015c2b9859506ee113435285b70cee158c0e887af0ab638ec0ce80710b5e03dc1aa8c0b17ee19f418140718ac60e742b986a50682024c0b185b280bf015c12380030ae61654002858d0d4a16243e586770ac61ebc3d885fd033a017c2d78355181616bc3d885950b1a1ebc0ce844d0cae16dc3388a7704d60a9c28e81f31552208c41d809080bf1f2c2b187b107e20e743528341070a19ec1af8b0b0a5603b4108865b082a1a1c02f80a10972158202bc7cb00061654002858d06ee15cc4808b2d048e113432b86a50cee158c3d787b1149e107c0ce85c300e2157471d805704ba20dc438809102761562038c7b1033a17f412386a500be1584038825d0116206441b882d1d0602440bf8d3e80e316dc5548ded0a6e090c25e82a50a221c5a02fc5ab09321682002c7cb00e20e740018595000a18c422685310ae61a942db86770ac61ebc3d885fd033a02242ae86011c7615440b1805f0b5d02262d68e750b5e087461288e480e3000c00280278f9616e2002c7cb089a001400185730d4a16542db86770ac6009c2ae80710b5e2a7c3d78309033a0ff4304860105660cb41cf8c0b05b616cc2b88cac80e3000c013855d0ac6113400285730d4a151c2b08a9d00e2156c0e88e3b00bf024c2d940278006158c33b844d000a047c2b986a50b2a16dc2c4810f003616bc54f87af061206741fe8c0b004e105c77e81ed02020c1406a86cb054e0cca013c32d0a3a001e29b8646800b000c00280031202009c003855d0ae6017c2e18a9e80bf091c1a0854700ae1582013c003000e15743e585730a9a190c2ca830b0cee158c3bf85730d4a250431e4007800615cc08785af198a00163e585628007000c2558003000a006c4d3863106ee25d40878a01068211342a38cd713e6021471d89d1080e001c300856d1576010c2614007919e0cb40138a211afa195484187011852182c22f4003800e00143528eb90c26)) (q (ReplayFast.packedGroup 6 0x14012801f135e25f446f8a09132e02144ec8da109220fbc73b828d156a036c49482ef0bb6206c44d806701e606cc42f89fb024611ac00680ed087a35442038be90bfa146200fc025000a000c2268037003e22bc4d0896512fe1af4021899f0d8a2ae42688d8d12ba1fea021c169008e021c0b8879d02e605dc3ff401f804a001401b8043003e1b642b38abf00be01ca00fc043006e001401286d1000206a429a8da1003e083c02f896f131227b402380f90151010e0018037000a009402c844d0cae00046d0804d00b6010c039ce3b1b420004259815100e502365dd80c480b70004226896f136e2624046830902d62eec61c80c3051a036c28f82ef0d8a0ae406a83490b061bec6f6404d9b420004001844d0cae0d0405b805b008741442da80cb009a2ae400080870aca2dc413b859b03861cf40218dab01421ec414185fd2106154c16986fb12ee09540d784bb03721b9c5ae40879c76011c0b68087041e02a2065c963130e0c1c0258ab516e224a43bd844516da0734110405b9b42000425986c508de035c06586bd12c60a345b8881b00b63a0c79740cb8966134406540d7879e0e5c58740cb9c760c1c4948277012e028205bc00118da25bc14680db1252206c06a8e8304ca048c3d8819b037901667e18059016d030e6d0800112de26dc4f68989061238dc5dd8c39031502de0008c6d1f86260c4b489c91b4238ec023808702da02a410783cf01ae1e740b987fe815306f415c87b11b560bb2043c60b091d009601b8025010e26bc4d086010f5e1cbc07a8d22810f009401b808711be28242b680850a6a36843688067048221bc40b85df1cb239745918b5d0cb20c94049c44309ca17fc05b4087804a00dc043801f804e22cc00f4087800a00940e080371b42021c15683c11cb9021e3688c6d1f8622dc3008043019500960e080050006113401b8025115e26bc4d0897f0d7a38ec03c899917762f9412e82a115720fd413b899b05321c446c684bf0f361cbc69183c1018501e671d88af000600ac4cd805d850a072a012c1c1000a000c01b802511be28244cb86bd010a276401589c5061230e403c89fb0922017443b828d0aee0ae443e8dd3183e086430780a880f300144cb86bd18720c246d0808513b200dc50488df09660a342bb805d057230f405a405d806e28242488005132e1af4001852b114613bc1a580ed0df63f040d7861104890096002803718da01740438da1004a01e40b58bbb1872024c065cfc31f0609da03cd051004a36846368003089a26dc4da89b113023ecc43b859b051a24a413b81bd038636ac3d8828301960fc437d8343035e0db40b080790da9021e02e8005006e12cc6d0802500e605ac5dd80870127024c71d80c5851a0ae2061c20301c2342a049cbbb02d6023433f828d07e206f41f482b90f5e1dbc29585fd0df60c7c1b6900100f213cc061408780b23f0a039c9b713021af4026405d800a31b4001802b0029016663689831b421af445b84b3009b24a4268402b870e070456a8323055a3bbc77a823b09fe06242c84005806e021c00289af1342259471d88af000611341238679112626645dd8be501ee022c159882d009a267c6e8802b06a6089c0e98b8e809b2eec71d8be504ba20643f380f7096601340938ab91d0500160438003089a00dc002897d141202146d089d9071a00344e2839913f60c2407b8c3b0fc628242488877023a228c02c8414800b021c01b8003089a001403986d90ace01743008abf051a0ada039c341046a076403980ed010a10bc29e400580061134449809300ba00145dd8129051a0d5a002c003048e11343638893012603146d0805d136e26d44b386bb1f660a341778929163e09dc00285db05860f8a062cda1010a01745ec86c1139225a44e58fe11c52301c5ca86bb1c7630ec472808b0572084441e820f182e03140854093800611344498247096601746d0828d05de24a440d805b1d063cbc4b380d912dd021e001844d006e224c04388af135e26844cc8e3b17762f9412c886f012614d4047800f157609a418b4093810e000c01b844d0462224c4cc89af133e26845dd8e3b17ca094c40b82b310561aec457824703ae0a844cd887715720cb46918138810f000c01b844d0462224c123809311be27ec4e28a090d760c2461b80851b422764092856d0a6a06a46c28087041e019c0e1886f102212b415c8c3d1ba6307c07d8771210605343cb844b0b89049611889fb1412237c1968491145a21dc2bb82fc8127000c01b844d1126024c02e801f804e14d44db856d1b421b4400f859b041e06f2049c003089a08c44498247010a01740498da1051a24a419682ef000a1aec4da89ed01b32eec1ab400590720314065816b17760012065cfef052626fa049c9c90d7604ba01bc003006e006c0498631020e39d404886831335024e00181e5089900de0658037012626bc4b288af0249024e01b80cb0126146c06c8027861230dc6d08025004d036673b8966806f032c049800308a6017401b89af1332267c4b28bbb0d760bbc06c897f008e057c0a78169041e17a40b8879c82d31c4417b879b054e32120afce8111410366001844d0196114c2c48037012626bc4b286b505de267c35d899917760174123815f0f5e1ec409c819d07e205a42f480d90a3a3f8c3ce85870a5611ec3558d0b0782) (q (ReplayFast.packedGroup 6 0xc087802480a3000c3e585e0804b39d436b402384161a5a007c7cb00060d642d2802500461704300800f0d16017c3d7402d80060d642d2800f0d16180402f85c68047000c0168025089a008c0bd80650b4a0d6434b8ae500a2194418484330f5e181430380c480cb000c1ac802502f62b942d2866100be181c14681bc80bf1cbc07a40518b4a177c2b38091163a15e2016c01f004a1134011800306b205ec1c68651005a170402888e10b4a1cbc330805f1d4a09c202fc5c10c0215b4124857880a3169411882390af100b6001817b0046007c012844d0b4a00b414b8abc805b1b1c2d286ab08f6109402f402580060d640bd80250d1600b42e080650d2e38ec028830908662d6c305807480a3000c1ac80510c3e00b42e08e3b00ca1a5c35f80250cc2007c1ce868b0b4a0a5c5ad860b116a1b2432d40518006019434b802d0b82008c2268359004a007c0bd80770c1618240288651061210cc03a40518d8a101c015805100f208f41378fd280f311bc20386c5034204ac621851480ef000c1ac802516b61a2a032c003005a17040118359004a007c345817b071a0194328407595ca03142d2406596b6182c3048ae5011a1692016c023089a000c1ac8025003e1a2c2d2829702f61624229861f005a1a5c35f8065061210cc5ad88b507fe10c2032c589073a2b942d28b5b077622d2016c5ef0d8e0e34016809b1b823fd426980eb0bb100b63639005094e0b440b080eb002607ec2924025889a008c00f80711dea00941a18074804b01c477a871d1a1612fc016402380060d642b480230b82156c001817b06b2008c35483e70b8215a42f080250c3e0194039cb970d1501962e0861f09121a9c39a80050d2e01c40328651043a1a1a038c4ff00e100162e08b730bfa0cb400285b5097e01c41b1807b0ca206fc1068f1280e31c6c1f6834306890096001817b06b2008c35485c10ad21784012868b00e201ac3478e3b02c501c62b485c10aca0c24656406b80061a2c2d28297096617042b487350cae05ec32885470b1e15e2012c4b3000605ec1ac80230d520f9c2e085690e6a178457285a500c61a5c347802500ca1944184821d12520d3c1ff8d8d051a38ec05a40659dea0d8c14488cc804b13fc0124063800a12fc0128ef500f600b60ad8f4507c5009638d80628047000c1ac85690bc205ec00f80250d2e00b401185a50ca239d402fce770af1008e1ac8ae50b4a0c2410e8433069e0ffc0118605018900b600187350b4a17bc016805b806e016c1ae85d680b700dc02cc3d7188d009600f800306b215a439a85e102f616940128059052e1a2c3258abd0bde059a02cc57901b616940028e59006f17bc25f84df0a45009600f800306b215a439a85e102f616940878651004a17bc196802d852e1acc34540258b4a0d6457280230c0a181c046402396e60d6200fc00300ed001638e80ae80071f2c00180050b2a007c012801a803f00142b185950006007c2988c6d005a157471d80370b5e05ac5dd82b910621924011805b1576003c02c40238aba11dc71d816b17760acc43286790ac235ec598802280b71af4184805b1092017c03281d51c7e118c1e98777098a093c45e405f8d7a016c42785b7041e17ac17b81e916ba0e2412b84bb0eed008e35e855d0612016c71d816b17760acc43282b9109209742db8679096601c4011806503aa04ec1e9876f0eee22f43d680a480b738f4673402380460bdc1074037800a158c00f8531005a157471d859518da16e4001844d0b6e0d04203864900be166c015858d0b7a17dc06d850f0bb62d8401b8561160e11640b980f0806f115c35e865709661b1401b873d1b561ec43b882d30df632e412840378572196c42d87b3116a1ec423585fd0b661cbc21e8c090a3100b6002801f0a62158c2ca85b7005a16bc184816b177600dc77e856700b61634338904d03d2078c0f684430609016e002801f0a62158c01685af177616540b586bd006e3bf415c856718da16e4001844d0b6e07042d683b50ac2015426581ed041e0bdc0f4853315c6095c1288553019a12ec10881370afe167c3734037800a007c2988563005a16bc5dd859502d61af463685b90006114c07e85610b1a19c40238a7703d2053c0b8884907a500b60018005003e14c42b185950b72113404884070b1a015c2b08047076210540d880ed17d20d9411e87050072129c0ae8a84803f000c22680050ac616542db8679048e224c2d78309003e15745c78be51c762eec15c808b106220b41148901005a16cc01b8231065a158455d805984d2132c18b40378ce218ec0e68226805b0c240a2865305ba089c60d401f800a16540018563089a224c2d783090b6e21b42b086bb02d62eec00f8efd03da379c26582b904ba083c3f3802d0b1a19c41538b12805b21b42b085890d8e091c2db811f0b5a05fc0ca866f0092051c633847f098202cc2d984590ca6040200fc0050006113443685610ac6224c2d786bb177616540b5858906121b1c33f83f10b8603f42c68671162607841e081410e5e1ebc28e8aa91bda14dc5e984bc800b000c002801b003e26bc318838d0939007e002801b006e00b445789a1003e041c1778079157a3974047806a809b17c4021c55f1115007e00f8002805b001400d8003004b18c400fc893089900361fd802c800b00dc001844d0cae) (ReplayFast.packedGroup 6 0x15c3c5800105d2019c02f8027141228b44e2864503cd019e229800680af000c3c58007008a01342298001096624640ee8f9302f21fc43ad801500ae287c4cb8a2d09220abc18c8ca680af0f240bc805700cb1ccc5ad88b50742054a02bca0309a22642022c003009a015c02280670f16000402f808f00c9019e001800709421e2c03f800711b22bd4017406591be27645048a1f12fa27142b68b7d0a6a03dc1888b870b2e17946e983511b460eca031c02f011e2b1c657404580061e2c02680070002015c25980450eb6114c02f80271412287c248897d138a1c2403e8da309de185404b8311041e022418a4027804a009a022c04d00ae011202fc4b313b23a544d889cb139e3e0c5b88ab90d5e1322022c003000e0eac0228611002a01742ed85ed09fe0b54066858116aa009c248405d8006174c2e780c702aa0fb416a40578006001c026800100b61e2c02b405b80060dfc05c84cf02de2354846852f002208ec01fc013007e06ac1d3404d8006001c01a839117ba0f7c02d802d12322af40018035000e0e441ef89190f32176c026405b813a001c68681091de62bc405c8057957a3a54384808f143d01460f5853a80972af43c58918808f152c0a54007800e41fc001878b000e0a543ef87cb000d00f600289cf1f7e14ea003c0030f16001a019c00303820e4457d402f9166023a016c78b0005003e39a8b2a800f003c2a685730c86001c2ae8563120216dc324802b8efe29a434f86431f020c642cd88e9083e124c0c383e4804f007c4db400f800e003c50b8a1f139e27fc46580a6801f001c34a800f119e289c50080258aca2afc02e400f800a1a5400386430d3e2b3c7df8ddd14121244534877f151a36a418c81c30bc62a4417588690a1a2f2401288a880170fc426787b30bfa140a003c007001e16242b989010ac615342d7864306221dfc2b3801e800f003c2c4800b142e287c4e788cb1376001c00fc3f70622007c59f400b804e289c46f800a804f003c2c48ddd119e274404789d1137a0fdc1888083003f38a4561801e8047001411b8e5c803f301c28e400f801e1124001854d0ae6158c33b8f610f6208441f888d4801f003c4f58669001f000c2c4853f001e285c50f89cf1196107c52a808f153e1ebc1f883fb0f762352007c53f003e274451388cf068202ec011898f16fa023c39282ef0bd20374007820f12ea27cc2858047162e033a012c5670bbe396453480d109c5008e3848005048e1e6455e879b0bce17a4019841303e1007e34f8acf1bba002e4ec87090c861a7c546800a801f000c2d5862f190e08aa005c69f0c863efc3cd8edb079611840e188830a19001e006802f1b8e26ec3eb831107ee2efc05e84170235001618d800380061364001899d0006112400180051176001c35e86bb130a276c00589b3001e10b404289c702fa27ac591829113c9003e0058003125222ec14a89eb001e27746d08484801f000c00280070d76114c4ed400b8006113400280070d76276c35e8985001e417c51e8f41057611fc4ee896b0aca165c58980ed1a6617e4594400780060014005844d010a271c00f89b3000e10b40138799164627ac37d89e502ae09b43a784ed127203bc44840078006007c4d9800b11760a3440d8085138e003c61b844d000a0a544f58bbb02d60d5c00381bd057227741f4852b10da20a44ed86fb0dfe03cc4f2845d12d5007e00188bb001e002c61b8da105de090440b806710de02144e3801f085a39dc2b38799164625ac37d89e5004627745aa8b5d01261962011c00500621d2200fc003001602144e388bb051a36840078c37000a0a544f5801f13ba15942cd8277037a36ac3d890830ee20fc44f286fb035e0584158401f80060a544f5800b010a271c45d828d1036003c61b844d000a007c4ed802312d600940798984804b0a54002819f0715008e099849708320dca00fc00500ae113200dc29509a9003e0018005089a1df41858309138e26cc00786bd0d7626144ed905f046a28f47a085f906ca11fc04089dc801f000c185830f061a1df445d8da105de24a410b824105b6205c007842d1cba02fc19284410b09003e00188bb0ef624a46d082ef00ce21bc187830d042e0b6c146877d052a27ac00789dd1c76166c13b81bd1b56137484184590902139a007c0030ef60c244d988bb0efa001422980dd13b6012c4b540058006003c3b280051d720a5422489e311761b844d9400f8006001475c82950892278c45d85351b421b4410b800f13ba10b472e8b55064a1402007c00500063ae42248085138e00f420e82950c3639dc78a80c9086e25aa002c4d500071f2c002800f0036000c226801f0416224c34b401f889a000c00f85c1000a003c00d88930dae00b4015401f800a003c00d8003089a02440f28022800b1f2c02880030ad2003c0bd85a506b200941058697003e170402d861f0ab602141f3800500e5016e001802502f6003c1058697003e17042b483590e6a014400d83410d520f9c03580630c02171a00fc003001e009410586970af2014400d836702f6007c203867b01a6186425185a101b61ae4251861900b6062427a875d0c710096001835900a215a4007801b0b4a070401285c100be1b5c2ad82ad07823bd403882970f35017e001811f001e006c1a0817b15ca1694123837d051a210a012c00f0036)))) (q (q (ReplayFast.packedGroup 6 0x2c0004007805a000c003824700021a5430e8087020a022c042807d012102160428562812314fc5678da9013602445a4409b800a14fc50b82ef08ce1c24049c1f10f350246002808f149e2cfc1fb8da9083e295433f86431242066c1de869c8117199c4fd400780061e2c12386950a7e022c5678007058a159403e85730ac61534015c643005501f600285650a7e2ae40468a27143e2b04321807d1f7e29a42ea408d8a7e2b3c01240078682091c2078039000e026c29580ff011a15cc2b1854d0ac219dc350863303a2107c2fa819d070502367f4852b0a7e2b3c047805f03ba19547c985e70fa5017e001843509f217b427f805f0bb1022e001853f020a040c1628ab700de00942b9867703fe18f2037ca27143e03044fd406b80063c1423e804108d201bc03581850302359408840899e4a3d32043c61d06e21672042c5730b860742041c37113690206298836f0b5d01fe2d783710b1901ce1a687b280e314c41bc858c80cb26341bc897280c317c4283403b932e0de44be400b92d20dc44d8400780063d0c0b74001800241fc01680010076158c48085b7000e1534392800b0b5e170c1888ccf167e293c5df8caf180e2b0c397825301160acc40b882d106a018424585bf090e073c1d740618622064c0e7827b053a0184708400b800211240008563120200ec2b0872500163bf400682b905f215342db8007008a157430080e4808b01cc0d185428017001c000803b0ac21aec2b1854d0a0a10e4224800980060dfc02586fb0d1233dc72f892d03c203342ed833f1e0a0fb400583c7001100ee001878b0002158c4808007007601142d785c3149e2efc55d872f042234742ae4045807600042b18901000e159c02e84490006077c022855c80bb15342d9863f0af622d41d2877e808b097c55d403b800215342b189010b6e00ec03885ae8077000448080070892000c2a685630a0a1c9431184b30cf2114c2ae86491c760a1453482590572219c01d80ed02de00f63a884f911f2135a01dc6490aba16dc60982c71af62e3a013c1c10bde16b402e86410f42174200fc17900c9006e002879d087e161a000c02d00020a5400d803a8003006c0008045003624643cc85df0036000437b82cd1f2600f448c81490f32176c0bc8007003e01dc2a1802700fe011c26781431fea173a023c00306fe2a9c84680110ba61844023407f80060dfc1ef8ff5081501de001824700c6293c3d8807907e23c7a031c0050dee246467980771e05007e00182cd000e16242f7801f00f20dfc0318543015601ec08b81151686173a03dc00306fe0d8455385a908222a1203cc2d705d1018e0018f1f07e22e7c0314045923227944ed804513c1019e0368c6e80c73c943ed40458c8a2c6a01ec919029207743cd817913a6273c32286250079006e02287df0035011600d800700020114033854300c63a940c14063808a000400d806311b101d654d814880cf0114000801b048e016c3e5806395e2023c02740458002001c00d80670a8601cc031874f008a1a4a031c0070002019c2a180730036018c46c407380060dfc055886b154e14bc08a87510c41019e0038001048e068c02d87cb00c7006c031807e809f01b42e48a088037013c00d405b9d2a01e2027c29500021bdc003804f00b61bec0a4879b0f320f040bc85db00ea150c03d8067004e0f2450f806d14122714177807280f7000c1bf80ab040a0cfc19086e9027901d6002829500021bdc02d86fb0f32176c3cd81790292013c003824700ea01e40138a1f00da0bbc0f84079800a1e643cd81790dee27244e7807785de119c0f8407580063c7c20881a680b7013c14a80010dee001c0258af100b6019c0138a1f00da28244e28da305de1c246d480738cc60c442464071862209f2033c00115e227644e48e951362272c4e783691306027c1778ab90d620d1a02dc247052a013c003804b00021bdc57886db0cf200540138a1f13f627145be87091b4636a42f383130949013e00180010dee001c02786fb0d121e642ed801500ce17bc21a85d300b61ea40b7406780061bec3cc85db0f360f0434480410bde174c26f805f818e0b52027c0070b120a5400086f70096013c00a85ef00b6174c2ed805f003e2df450f405f96fa26ea02dc5ef00aa162414a805d1bb216a423f805b003e017a02ec003072216b40e08d410065013e001800700020e3c033804f0bb61e741e085ef09fe17b425f82d500d60c0410086731eda014c76b868d04e9013e05c806f0bde01742e984df0212013c379406f817217bc21b85ad0382174c26f8753009e0ca2035c0031e0a01ec16a83010ce6038a033c295067a145c23e404f809e019c03d902b050e185c0094067809e055480a815880bf27ec4cb806d1ade25f202dc9b5130226ec03789668097000c1bf805b01720f7a000c02d00960a5400087de80af127c1d5404d89fa000a025c4d500031f2c0004045957a0b8c394403b92322af2000c0451d4a011400080030f161512000c0030f16000c02286fb009600ec3cd8799000205e4033805f0792009c5048a1f092225f44e287d509de179c07b8311041e15dc6e982b88097000c0228689000e1bec1bf87f10f32176c3cd83c10096114c0898205067e38141908f6d09f205ba025c00306fe063c1ef833f09f20c82022c003008a012c0018045009a) (q (ReplayFast.packedGroup 6 0xa036c16f000501ae082800280cb3b34001405f9aca000a02ec0050a75016e78c800280a73c7c00140519da6000a027c005098d012e6fb800280870f74001404186fe000a01dca51000500d619f800280670f6c001402f87aa000a013c2010005007e0fc800280370e3c00140198702000a00bc391000500560038448801f001c216400b800a179c3cd817903e2220c228846708c215f417d82a7136a12dc3bf40098bde173a003c0030f16000c00083910012002c00385b70a6215342b1800f0ace07043fa80350b5e01542b084390996341482480cd0d622eec09f820f0b5a0d5c2ae400f80060004004800b000e1534298875b07220f540e087f5006a14b42b08439001e24f4680400f8ac21ac42db80010bb6003c2b781772092397c32486fb07c616b42f784df051e0ca2007c70b0aae25440b2400b80060e441ea8295155610347238945026a0cfc21d80e7036a0062003c003001200043fa8035002e0014001800900021fd43ad839d00ea001c50f82ef00161e743cc81dd0df6131c04c817516320efa005c0050012000400382ef143e1d6c03a839d0bd2002c7c98cf3165614ea005c0050006000400487f50bd2001c4dd8035143e2eec177898d06de27c43ad80750a860e74005879b0a76363400789610e5e2bbc50b400b80061bec3888099142e1e3c21383ff1f35001e00180090eb600043fa803500ea0704005875b000e17a40028fb108ce00041ce87090f3633dc02881f080171d6c4fd808b117e26d45be870905de17a444184c913da16b417840098f96000c0008105002a158421c854d0b6e1bdc123839107aa0e742b185dd0012159c26584792092033419f81e10c6633dc22d867909621c340568bbb041e150443083570e761da424a8bca8013000c2b181050ac21534004854f0ae619dc0058deb0be5005600a82950bbe00041ce8abd16fa1c3c38888cb004500560018105002a005e2ef856700020e745be857f119627c423180230e222af200ac003000a041437b8001048e0e7400a8067123207747c981490bd2179c29d806316550056001810500021bdc12380090a9e022c567800b058a15940378ab910ee026c66a80ed0e62187400786ee8017000c1c883d50b5a17bc01b820106020e4c13a812d0b45002600183d500820262003c79d0f320aac000839d0e26119c00d400180061e2c003844900021f7c14a40078f96000626a80030f16000c003800106ce002401d8071191201940058121002e2bc400a80bb0e122df43cd85db003e009c267816f211a0044015c0610ba5009e578852b03960a1421a8a02802f0fcc30c84530a86011403d80ab03ba04542ed81888013000c0038001023e00243358a79010200d400b806b06de22cc01289b6802f000c0038009006a150c02a8001010229e43358367002e07042d68195006604fc14f810d001a009c25486910e5e293c01740278006004c81287cd075a0cec21d400d800616b4013822b097e12a40fe83ad086d00260008367000e005c3ad83df013a00242b18a1f0e122af45be8061007a176c02180668013005c000836707be14ac0818679023e00242db89010a9a19242ae805d0e4a0a1401e860100e6037a004c01700020d9c1ef852b02062bc4004800d11b1002608180070eb62bc400b800106ce0f7c295802b05de00546d48da303960cdc14288b513da27fc5018467001100ae04e81c10b62157c01540498ea213e447c400d801a072a015c0610c82176c0ee87990df6012a00bc003000e000434a8017058a040c32e8a7901021874333836f0121005e3ad8ab70aca005c2b18a27132e287c6d480c11582190c4788709049a2a4404b8776802f1594046854d005615ca005c0711f5e0de407440078002091c02780070f8201fc005802d1fae005c3848b7d0d5e12cc3cd85e90bce0f240a487250b16083c3b8877710e61cec2ac4017800a01fc37b8fd70e122df43cd85e90bce07c42338083002d001e001804f048e047c082802d0dee001c02d89010ac616bc2e1854d0ac219242ae87b31c7618043058a4f177606f4159884f0fd6012426d400780060414003804f005a017c2db89010ac616bc2e1854d0872158418887b30bba2eec56180530ace00342658a6d209209742dd81c3075e0a745f6405b800a000437b805b00d6282450f849113f601b455c870910ee024a035c00515e21bdc6d18725011e0bbc6d4823f041e21141bd83f7167e0d5c33f89ed13fe065c233870903e22fb202fc0030f16000c0028105048e1bdc02f89d9143e01b4384879b16fa0f2c2f381f080bf000c08286f7009e001c123805b00ea023c02980791f2636a40318a4e80a717bc001810500d613fc26f404f8006001c3c58f1f07e21fc437b804f0ac6153421c85610bba01143618008809f000c003878b00fa1fc411a805318ba1bdc04a8f1f00020d9c04280b11d7e017c033804f09f21be202fc00300fa001c3f8878b0dee021478f8af1048e016c1f880950f6617f4047805f03ba3e4c2f48076810b000c78f83f11e661e2c0d18089173e019a03ec003000a001c04a852b1e3e0fc411a878b0682091c000811f020a040c1bd8841108621143f68049010a240403e8562810b1bdc578805b00fa282450f89fb15723ec46d1820e80fb1bdc3d8872f0d3211fc392825d050a27b469089fe8017) (ReplayFast.packedGroup 5 0xedc0ad8db48013002483f8009089200242b1854d00020e7400585b30c6a17742bd88dd16b622d4167829b03920982005c00b000200242b180070b1a008c00980150b5e003c5dd85291dfa097415c855d007234640048567000e16342a685b7087211e482480d1015a0caa00ac001005e0e3400a4013804601e41f18131097e01241a5400b801215342b986430ac616dc000839d0d4219dc0e88681033a14dc56c82f303de196a004c073002607742ef800b0052004c0ee8f93078200c4004817900ea00041ce85e700ba0a8c15380330e06008451640318012014c26a402b9e8a00aa004c0010bb6001c22985ef001206442a185d316861354075801502323fd48128483000630443514015800e000479888cd0082031c4a280348027005400580070052004c02c839b006e1e6c3cc83c10bb6000401883e3051e3d142e6862a8063000400385d30746173c063803107da01442aa40378016004c0038059073600a400086fb00f600c40b080370f3a0f040d28c4908da0a2423a80710bb206141b54059800201643cd87990782176c21a862707c5016600080290df601ec018816108360ee41e080370f39004e00080130051014e000802f000e01044a6400b80161352027c01f08e1002e005802900ea00041ce838d002a006448c8f9303ba05e42f3805d05460a9c01988831f7e33dc3818cef137e1324516403394323b0c84140219f260a9c0ee85e702f2246403a88831f7e33dc3818cef099226fa00cc0010027008c03c86fb006e1e62005c2470026006401081dd13c210b401481dd123201d4229800a8043006400a8029000200843cd87990782176c1e1875304660a3c03b8f451e6a03aa010c07d00010066123802900ea00041ce8015003224647c981dd02f2179c02e84530546019c0318770803300040148015004601e45c983c2802700a4000838d0032016c0298e8700420fc400984a9205e3d32014c073005200542788033058a0004011804f006f176c1f140338002016401b85ef00fa00cc14487990bb60cbc1e1800900d211d202cc00100460f0c2ed87990df600dc232805880e7005414a404f95722b3c000839d0f321e740ea804e802b177c00a879880532f5c48c8001073a1e642f485e7159e1e6c02e8fbf053a285c50f8a191eee3f6a011c409051e01ca00ac5670bbe00041ce879d0afe0aac01485110045003e30383ff0f65001e00a807f001e00b4003400f801e1e62003c0071d1d01fe14a800709a901f614a86fb0b9600dc1448033065d01ee37d81af0b95001600281f08007028c00140798132000a03bc539000501ce723800280e30824001406f853e))) (q (ReplayFast.packedGroup 4 0x3426c4017800200841f3400d801e010401e84cf07be011a005c00109b2000400780070a92187c2f780050a8601543728697008a0074006800b0ba6176c53687791711003600785ad0382005c006806e8023000400385490e12135455e800107ce0d6400c85c100220086328800700122f941604011801e010401e84cf07be01b48468113002200fa00cc453001d001600084d90f9600b40038005002a2af2002c005001e000400984d8800b000400c83e700021b9437b8001000e152400a824705de36a4002879a803300041ac800109b2003c0098001001e0134328805707ce293c00085c10e76001c0048be50395005600380010e1200b42a4400f800213643e58001005a1782005c0010af237642d4847f09f500260008ae4800f1694000c009000200b43114001805a00043ad8008800300b400087cb000d00060168009000240a2003d029001100060048007002a002c37b869b000200bc0ee85db0bbe064401580c700be03ac24d81891ff5002e00486f7001e002c55e85df1b32197c4f0400b800e00540268001009e015c6fd85fd08ea176c27f84bf0f32012c0058289004e1bec7cc81a4801f00041ce80191cb2177c5438e5d001e1e6200cc019002b00b429f8009805a0022005c04b0015003e6cc82ab02ea144402e400b8772) (q (ReplayFast.packedGroup 3 0x15245e38f930bd20172001c001001600441f38549001a003c002802f0026009c00f81db097e03ac0c4849b0006096a009c00f000a006c03586cd005e019401a8061018e176401d82d109ea0d2a008c001001600443288ccf06b10046016800109b200540038abd001e01040088eef0476101c021802f071a23347988135128a03ac7348e050069004600a8007157a00b400083e700220004003800906b200942e040118002002c2a48019001b15d430f400b800a00043454005805a00042908007000200140908548800b135400780130002001c2a48709157a00042a480110c3e00142a18359001617044ac85db002e) (ReplayFast.packedGroup 1 0xc0008520800700540038abd005a000426c80050002001c00a80110e96152400186970eb62a3433281eb0002002c00280070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475950 : (runProg 6 (evenMask 217) (s2475950,get4 s2475950 0) p2475950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h42 h44 h56 h58 h59 h61 h112 h122 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u64 := (R u128 Z3264 128)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475950 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3386,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z882,Z4126,Z882,Z882⟩,(R Z1555 u32 32),Z2394⟩,⟨⟨(R u7 Z287 7),Z3756,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1032,Z1748,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z496,(R Z3954 u32 32),Z496,Z496⟩,Z1200,(R Z1902 u69 69),(R u56 Z2756 56)⟩,⟨⟨(R u70 Z668 70),Z4033,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1403,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨Z35,Z3489,Z35,Z35⟩,⟨Z913,Z4153,Z913,Z913⟩,Z1576,(R u112 Z2418 112)⟩,⟨⟨Z315,Z3900,Z315,Z315⟩,(R u6 Z1069 6),Z1780,Z2650⟩,⟨⟨Z529,Z3976,Z529,Z529⟩,Z1272,(R u70 Z1947 70),Z2788⟩,⟨⟨(R u71 Z720 71),Z4053,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1430,(R (R Z2217 u105 105) u123 123),(R u128 (R u122 Z3196 122) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3581,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z947,(R u1 Z1647 1),(R u112 Z2483 112)⟩,⟨⟨(R u1 Z386 1),Z3916,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1105,(R (R Z1823 u44 44) u164 164),Z2667⟩,⟨⟨Z580,Z3992,Z580,Z580⟩,Z1322,(R u71 Z1993 71),Z2818⟩,⟨⟨(R u112 Z784 112),Z4074,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1481,(R (R Z2297 u61 61) u173 173),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3642,(R u6 Z261 6),(R u6 Z261 6)⟩,Z987,(R u42 Z1701 42),Z2560⟩,⟨⟨Z448,Z3938,Z448,Z448⟩,(R u71 Z1146 71),Z1852,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z622,Z4014,Z622,Z622⟩,(R (R Z1372 u89 89) u123 123),(R u112 Z2048 112),(R Z2855 u120 120)⟩,⟨⟨Z845,(R Z4095 u32 32),Z845,Z845⟩,Z1516,(R u42 Z2336 42),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3422,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z894,Z4131,Z894,Z894⟩,Z1562,Z2399⟩,⟨⟨(R u7 Z297 7),Z3816,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1039,Z1754,Z2626⟩,⟨⟨Z504,Z3960,Z504,Z504⟩,(R u57 Z1220 57),(R u6 Z1918 6),(R u56 Z2764 56)⟩,⟨⟨Z682,Z4038,Z682,Z682⟩,Z1408,Z2170,(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3500,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z924,Z4159,Z924,Z924⟩,Z1584,Z2422⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3904,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1076 6),Z1789,(R u56 Z2654 56)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3980,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1280,Z1952,(R Z2801 u120 120)⟩,⟨⟨(R u71 Z729 71),Z4058,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1450 u61 61) u157 157),(R (R Z2222 u105 105) u123 123),(R u122 Z3201 122)⟩⟩,⟨⟨⟨Z162,Z3599,Z162,Z162⟩,Z952,(R u1 Z1656 1),(R u57 Z2497 57)⟩,⟨⟨(R u65 Z405 65),Z3922,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1118 7),Z1831,Z2681⟩,⟨⟨Z596,Z3998,Z596,Z596⟩,Z1334,(R u71 Z2000 71),Z2823⟩,⟨⟨(R u1 Z798 1),Z4078,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1490,Z2304,(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3661,(R u70 Z271 70),(R u70 Z271 70)⟩,Z996,(R u42 Z1710 42),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R Z469 u106 106),Z3942,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u71 Z1153 71),Z1879,Z2729⟩,⟨⟨Z633,Z4018,Z633,Z633⟩,Z1377,(R u57 (R u42 Z2072 42) 57),(R u56 Z2862 56)⟩,⟨⟨Z856,(R Z4100 u32 32),Z856,Z856⟩,Z1528,(R u42 Z2348 42),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3441,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z4137,Z898,Z898⟩,Z1566,(R u112 Z2409 112)⟩,⟨⟨(R u71 Z303 71),Z3854,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1048,Z1769,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z512,Z3966,Z512,Z512⟩,(R u57 Z1229 57),(R u6 Z1924 6),(R u56 Z2768 56)⟩,⟨⟨(R u7 Z695 7),Z4043,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1413,Z2188,(R u128 (R u122 Z3089 122) 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3519,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z929,Z4166,Z929,Z929⟩,Z1616,(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3908,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1091 70),Z1798,(R u56 Z2659 56)⟩,⟨⟨Z568,Z3984,Z568,Z568⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1968 7),(R u56 Z2807 56)⟩,⟨⟨Z739,Z4063,Z739,Z739⟩,Z1456,(R u112 Z2267 112),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨Z188,Z3608,Z188,Z188⟩,(R Z973 u148 148),(R u65 Z1673 65),(R u57 Z2505 57)⟩,⟨⟨(R u42 Z425 42),Z3928,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u7 Z1126 7),Z1837,Z2693⟩,⟨⟨(R Z604 u5 5),Z4004,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1345 u59 59) u155 155),Z2005,Z2844⟩,⟨⟨(R u1 Z806 1),Z4084,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1502 u32 32),(R Z2324 u105 105),(R u128 (R u112 Z3306 112) 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3689,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1001,Z1725,(R u122 Z2582 122)⟩,⟨⟨Z478,Z3946,Z478,Z478⟩,Z1163,Z1884,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u6 Z647 6),Z4023,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1385,(R u57 Z2080 57),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨Z866,Z4106,Z866,Z866⟩,Z1534,(R u112 Z2359 112),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3469,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z903,Z4148,Z903,Z903⟩,Z1571,(R u112 Z2413 112)⟩,⟨⟨(R u71 Z311 71),Z3896,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1057,Z1774,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z521,Z3970,Z521,Z521⟩,(R u57 Z1235 57),(R u70 Z1940 70),Z2784⟩,⟨⟨(R u7 Z703 7),Z4048,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1421,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3546,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z937,(R u128 Z1633 128),(R u112 Z2472 112)⟩,⟨⟨(R u1 Z379 1),Z3912,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1099 70),Z1806,Z2663⟩,⟨⟨Z576,Z3988,Z576,Z576⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1977 7),(R u56 Z2813 56)⟩,⟨⟨(R u112 Z775 112),Z4068,(R u112 Z775 112),(R u112 Z775 112)⟩,(R (R Z1477 u89 89) u125 125),Z2278,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3632,(R u6 Z256 6),(R u6 Z256 6)⟩,Z978,(R u42 Z1695 42),Z2547⟩,⟨⟨(R u42 Z434 42),Z3934,(R u42 Z434 42),(R u42 Z434 42)⟩,(R Z1132 u151 151),Z1848,(R Z2699 u120 120)⟩,⟨⟨Z613,Z4010,Z613,Z613⟩,Z1356,(R Z2033 u48 48),Z2849⟩,⟨⟨(R u65 Z821 65),Z4089,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1510,(R (R Z2328 u105 105) u125 125),Z3318⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3749,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1025 u5 5),(R Z1743 u106 106),Z2594⟩,⟨⟨Z487,Z3950,Z487,Z487⟩,(R Z1184 u32 32),Z1892,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z653 6),Z4029,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1395,(R u42 Z2124 42),(R u57 Z2926 57)⟩,⟨⟨Z873,Z4111,Z873,Z873⟩,Z1549,(R u112 Z2371 112),Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3388,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z884,Z4127,Z884,Z884⟩,(R Z1557 u32 32),Z2395⟩,⟨⟨(R u7 Z292 7),Z3757,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1034,Z1749,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z500,Z3955,Z500,Z500⟩,(R Z1212 u120 120),Z1905,Z2758⟩,⟨⟨(R u70 Z676 70),Z4034,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1404,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3491,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z916,Z4155,Z916,Z916⟩,Z1578,Z2419⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3901,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1071 6),Z1783,Z2651⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3977,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1274,(R u70 Z1949 70),Z2796⟩,⟨⟨(R u71 Z723 71),Z4054,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1431,(R (R Z2219 u105 105) u123 123),(R u128 (R u122 Z3197 122) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3582,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z949,(R u1 Z1649 1),(R u57 Z2490 57)⟩,⟨⟨(R Z391 u137 137),Z3919,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1110,(R (R Z1824 u44 44) u164 164),Z2675⟩,⟨⟨Z586,Z3995,Z586,Z586⟩,Z1327,(R u71 Z1994 71),Z2819⟩,⟨⟨Z786,Z4075,Z786,Z786⟩,Z1486,(R (R Z2299 u61 61) u173 173),(R u128 (R u112 Z3293 112) 128)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3644,(R u6 Z262 6),(R u6 Z262 6)⟩,Z989,(R u42 Z1704 42),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z450,Z3939,Z450,Z450⟩,(R u71 Z1148 71),(R Z1874 u5 5),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z625,Z4015,Z625,Z625⟩,(R Z1373 u123 123),(R Z2060 u120 120),(R Z2856 u120 120)⟩,⟨⟨Z847,(R Z4096 u32 32),Z847,Z847⟩,Z1517,Z2337,Z3327⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3424,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z895,Z4133,Z895,Z895⟩,Z1563,Z2401⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3818,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1041,Z1760,Z2627⟩,⟨⟨Z506,Z3961,Z506,Z506⟩,(R u57 Z1223 57),(R u6 Z1920 6),(R u56 Z2765 56)⟩,⟨⟨Z686,Z4039,Z686,Z686⟩,Z1409,Z2181,(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3501,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z925,Z4160,Z925,Z925⟩,Z1585,Z2424⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3905,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1077 6),Z1794,Z2655⟩,⟨⟨Z554,Z3981,Z554,Z554⟩,Z1281,Z1958,(R Z2803 u120 120)⟩,⟨⟨(R u71 Z730 71),Z4060,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1451 u61 61) u157 157),(R u112 Z2254 112),Z3211⟩⟩,⟨⟨⟨Z163,Z3602,Z163,Z163⟩,Z957,(R u1 Z1659 1),(R u57 Z2499 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3925,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1120 7),Z1832,Z2682⟩,⟨⟨Z599,Z4001,Z599,Z599⟩,Z1336,(R u71 Z2002 71),Z2824⟩,⟨⟨(R u1 Z800 1),Z4080,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1491,Z2311,(R u128 (R u112 Z3300 112) 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3663,(R u70 Z272 70),(R u70 Z272 70)⟩,Z998,Z1716,(R u122 Z2578 122)⟩,⟨⟨(R Z472 u106 106),Z3943,(R Z472 u106 106),(R Z472 u106 106)⟩,(R u71 Z1155 71),Z1880,Z2730⟩,⟨⟨(R u6 Z638 6),(R Z4019 u32 32),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1378,(R u57 (R u42 Z2074 42) 57),(R u56 Z2863 56)⟩,⟨⟨Z858,(R Z4101 u32 32),Z858,Z858⟩,Z1529,(R Z2353 u48 48),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3443,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,Z4138,Z899,Z899⟩,Z1567,(R u112 Z2410 112)⟩,⟨⟨(R u71 Z308 71),Z3866,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1051 u69 69),Z1771,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z513,Z3967,Z513,Z513⟩,(R u57 Z1231 57),(R u6 Z1925 6),Z2770⟩,⟨⟨(R u7 Z697 7),Z4045,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1415,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u128 Z3096 128)⟩⟩,⟨⟨⟨Z88,Z3521,Z88,Z88⟩,⟨Z931,Z4167,Z931,Z931⟩,(R u128 Z1626 128),(R u128 (R u112 Z2467 112) 128)⟩,⟨⟨Z368,Z3909,Z368,Z368⟩,(R u70 Z1093 70),Z1799,(R u56 Z2660 56)⟩,⟨⟨Z569,Z3985,Z569,Z569⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1973 7),(R u56 Z2808 56)⟩,⟨⟨(R (R Z763 u32 32) u48 48),(R Z4064 u32 32),(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,Z1462,(R u112 Z2268 112),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨Z189,Z3609,Z189,Z189⟩,(R Z975 u148 148),(R u65 Z1679 65),(R u57 Z2506 57)⟩,⟨⟨(R u42 Z428 42),Z3929,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u7 Z1127 7),Z1839,(R Z2694 u120 120)⟩,⟨⟨Z609,Z4005,Z609,Z609⟩,(R (R Z1346 u59 59) u155 155),Z2011,Z2845⟩,⟨⟨(R u1 Z808 1),Z4085,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1505 u32 32),(R (R Z2325 u105 105) u125 125),(R u128 (R u112 Z3309 112) 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3690,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1002,Z1731,Z2583⟩,⟨⟨Z480,Z3947,Z480,Z480⟩,(R u56 Z1167 56),Z1886,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u6 Z648 6),Z4025,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1389,(R u57 Z2081 57),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨⟨Z868,Z4107,Z868,Z868⟩,Z1545,Z2363,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3470,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,Z4150,Z905,Z905⟩,Z1572,(R u112 Z2414 112)⟩,⟨⟨(R u71 Z312 71),Z3897,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1063 6),Z1775,Z2647⟩,⟨⟨Z522,Z3973,Z522,Z522⟩,Z1269,(R u70 Z1941 70),Z2785⟩,⟨⟨(R u7 Z704 7),Z4049,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1426,(R (R Z2196 u59 59) u171 171),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3547,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z939,Z1634,(R u128 (R u112 Z2473 112) 128)⟩,⟨⟨(R u1 Z382 1),(R Z3913 u32 32),(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1100 70),Z1812,(R u56 Z2664 56)⟩,⟨⟨Z577,(R Z3989 u32 32),Z577,Z577⟩,Z1312,(R u7 Z1978 7),(R u56 Z2814 56)⟩,⟨⟨Z777,Z4070,Z777,Z777⟩,(R Z1478 u125 125),Z2280,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3633,(R u6 Z257 6),(R u6 Z257 6)⟩,Z981,Z1696,Z2548⟩,⟨⟨(R u42 Z437 42),Z3935,(R u42 Z437 42),(R u42 Z437 42)⟩,(R u71 Z1139 71),Z1849,Z2700⟩,⟨⟨Z616,Z4011,Z616,Z616⟩,Z1365,Z2038,Z2850⟩,⟨⟨(R u65 Z824 65),(R Z4090 u32 32),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1512,Z2329,Z3319⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3750,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1027 u5 5),(R Z1744 u106 106),Z2606⟩,⟨⟨Z490,Z3951,Z490,Z490⟩,Z1190,Z1895,Z2753⟩,⟨⟨(R u70 Z661 70),Z4030,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1396 u32 32),(R u42 Z2126 42),(R u57 Z2927 57)⟩,⟨⟨Z875,Z4112,Z875,Z875⟩,Z1550,(R Z2380 u106 106),Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3390,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z886,Z4129,Z886,Z886⟩,(R Z1558 u32 32),Z2396⟩,⟨⟨(R u7 Z295 7),Z3767,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1035,Z1751,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z501,Z3956,Z501,Z501⟩,(R Z1213 u120 120),(R u6 Z1912 6),Z2759⟩,⟨⟨(R u70 Z677 70),(R Z4035 u32 32),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1406,(R (R (R u42 Z2142 42) u58 58) u170 170),(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3495,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z919,Z4156,Z919,Z919⟩,Z1579,Z2420⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3902,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1073 6),Z1784,(R u56 Z2652 56)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3978,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1275,(R u70 Z1950 70),Z2797⟩,⟨⟨(R u71 Z726 71),Z4056,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1439,(R (R Z2220 u105 105) u123 123),(R u128 Z3198 128)⟩⟩,⟨⟨⟨Z141,Z3586,Z141,Z141⟩,Z950,(R u1 Z1650 1),(R u57 Z2493 57)⟩,⟨⟨(R u65 Z396 65),Z3920,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1113 7),(R (R Z1825 u44 44) u164 164),Z2676⟩,⟨⟨Z592,Z3996,Z592,Z592⟩,Z1328,(R u71 Z1997 71),Z2820⟩,⟨⟨Z792,Z4076,Z792,Z792⟩,Z1487,(R (R Z2301 u61 61) u173 173),(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3645,(R u6 Z263 6),(R u6 Z263 6)⟩,Z990,Z1705,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z453,Z3940,Z453,Z453⟩,(R u71 Z1150 71),(R Z1875 u5 5),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R Z627 u69 69),Z4016,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1374 u89 89) u123 123),(R u57 (R u42 Z2067 42) 57),(R Z2857 u120 120)⟩,⟨⟨Z849,(R Z4097 u32 32),Z849,Z849⟩,Z1518,Z2339,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3425,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z896,Z4134,Z896,Z896⟩,Z1564,(R Z2404 u48 48)⟩,⟨⟨(R u71 Z301 71),Z3823,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1043,Z1763,Z2630⟩,⟨⟨Z507,Z3962,Z507,Z507⟩,(R u57 Z1225 57),(R u6 Z1921 6),(R u56 Z2766 56)⟩,⟨⟨(R u7 Z691 7),Z4041,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1410,Z2183,(R u122 (R Z2998 u106 106) 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3505,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z926,Z4161,Z926,Z926⟩,Z1586,Z2425⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3906,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1086 70),Z1795,Z2656⟩,⟨⟨Z555,Z3982,Z555,Z555⟩,Z1283,(R u7 Z1965 7),(R Z2805 u120 120)⟩,⟨⟨(R u71 Z732 71),Z4061,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1453 u61 61) u157 157),(R u112 Z2256 112),Z3231⟩⟩,⟨⟨⟨Z164,Z3603,Z164,Z164⟩,Z962,(R Z1661 u161 161),(R u57 Z2502 57)⟩,⟨⟨Z421,Z3926,Z421,Z421⟩,(R u7 Z1122 7),Z1833,Z2683⟩,⟨⟨(R Z601 u5 5),Z4002,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1339,(R u71 Z2003 71),Z2832⟩,⟨⟨(R u1 Z802 1),Z4081,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1499,Z2317,(R u128 (R u112 Z3302 112) 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3668,(R u70 Z273 70),(R u70 Z273 70)⟩,Z999,Z1720,Z2579⟩,⟨⟨Z474,Z3944,Z474,Z474⟩,(R u71 Z1156 71),Z1881,Z2736⟩,⟨⟨(R u6 Z641 6),Z4020,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1379,(R u57 Z2076 57),(R u56 Z2871 56)⟩,⟨⟨Z860,Z4103,Z860,Z860⟩,Z1530,(R u112 Z2357 112),Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3445,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z900,Z4139,Z900,Z900⟩,Z1569,(R u112 Z2411 112)⟩,⟨⟨(R u71 Z309 71),Z3868,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1053 u69 69),Z1772,(R Z2643 u113 113)⟩,⟨⟨Z516,Z3968,Z516,Z516⟩,(R u57 Z1232 57),(R u70 Z1935 70),Z2771⟩,⟨⟨(R u7 Z700 7),Z4046,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1418,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3158⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3524,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z933,(R u128 Z1628 128),(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨(R u1 Z370 1),Z3910,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1095 70),Z1800,Z2661⟩,⟨⟨Z574,Z3986,Z574,Z574⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1974 7),(R u56 Z2811 56)⟩,⟨⟨Z771,Z4065,Z771,Z771⟩,Z1468,(R Z2273 u106 106),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z190,Z3610,Z190,Z190⟩,(R Z976 u148 148),(R (R Z1687 u105 105) u113 113),Z2511⟩,⟨⟨(R u42 Z431 42),Z3930,(R u42 Z431 42),(R u42 Z431 42)⟩,(R u7 Z1129 7),Z1846,(R Z2695 u120 120)⟩,⟨⟨Z610,Z4006,Z610,Z610⟩,(R (R Z1347 u59 59) u155 155),(R u56 Z2017 56),Z2846⟩,⟨⟨(R u1 Z811 1),Z4087,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1508,(R Z2326 u125 125),(R u128 (R Z3312 u120 120) 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3696,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1003,(R Z1741 u106 106),(R u122 Z2585 122)⟩,⟨⟨Z481,Z3948,Z481,Z481⟩,(R u56 Z1170 56),Z1889,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z650 6),Z4026,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1390,(R u57 Z2083 57),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨Z870,Z4108,Z870,Z870⟩,Z1546,Z2365,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3472,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z907,Z4151,Z907,Z907⟩,Z1573,(R u112 Z2415 112)⟩,⟨⟨(R u71 Z313 71),Z3898,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1065 6),Z1777,(R u56 Z2648 56)⟩,⟨⟨Z526,Z3974,Z526,Z526⟩,Z1270,(R u70 Z1944 70),Z2786⟩,⟨⟨(R u7 Z706 7),(R Z4050 u32 32),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1428,Z2205,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3550,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z942,Z1640,(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨(R u1 Z383 1),(R Z3914 u32 32),(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1102 70),(R (R Z1820 u44 44) u164 164),(R u56 Z2665 56)⟩,⟨⟨Z578,(R Z3990 u32 32),Z578,Z578⟩,(R u122 Z1315 122),(R u71 Z1988 71),(R u56 Z2815 56)⟩,⟨⟨(R u112 Z778 112),Z4071,(R u112 Z778 112),(R u112 Z778 112)⟩,(R (R Z1479 u89 89) u125 125),Z2287,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3635,(R u6 Z258 6),(R u6 Z258 6)⟩,Z984,(R u42 Z1698 42),Z2551⟩,⟨⟨(R u42 Z440 42),Z3936,(R u42 Z440 42),(R u42 Z440 42)⟩,(R u71 Z1142 71),Z1850,Z2707⟩,⟨⟨Z618,Z4012,Z618,Z618⟩,(R (R Z1370 u89 89) u123 123),(R u112 Z2039 112),(R Z2853 u120 120)⟩,⟨⟨(R u65 Z830 65),(R Z4092 u32 32),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1513,(R u42 Z2334 42),Z3320⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3752,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1028 u5 5),(R Z1745 u106 106),Z2610⟩,⟨⟨Z493,Z3952,Z493,Z493⟩,Z1191,(R Z1900 u69 69),(R u56 Z2754 56)⟩,⟨⟨(R u70 Z664 70),Z4031,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1400 u32 32),(R u42 Z2135 42),(R u57 Z2928 57)⟩,⟨⟨Z876,Z4123,Z876,Z876⟩,Z1552,Z2382,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3415,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z892,Z4130,Z892,Z892⟩,Z1561,Z2398⟩,⟨⟨(R u7 Z296 7),Z3769,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1037,Z1752,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z503,Z3959,Z503,Z503⟩,(R Z1214 u120 120),(R u6 Z1914 6),Z2760⟩,⟨⟨(R u70 Z679 70),Z4036,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1407,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3498,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z921,Z4157,Z921,Z921⟩,Z1581,Z2421⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3903,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1074 6),Z1786,(R u56 Z2653 56)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3979,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1277,(R u70 Z1951 70),(R Z2800 u120 120)⟩,⟨⟨(R u71 Z727 71),Z4057,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1449 u157 157),(R Z2221 u123 123),(R u128 Z3200 128)⟩⟩,⟨⟨⟨Z161,Z3598,Z161,Z161⟩,Z951,(R u1 Z1653 1),(R u57 Z2496 57)⟩,⟨⟨(R u65 Z399 65),Z3921,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1116 7),Z1828,Z2677⟩,⟨⟨Z593,Z3997,Z593,Z593⟩,Z1333,(R u71 Z1999 71),Z2821⟩,⟨⟨(R u1 Z795 1),(R Z4077 u32 32),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1488,(R (R Z2302 u61 61) u173 173),(R u128 (R u112 Z3296 112) 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3651,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z992,(R u42 Z1707 42),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z459,Z3941,Z459,Z459⟩,(R u71 Z1152 71),(R Z1876 u5 5),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R Z628 u69 69),Z4017,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1375,(R u57 (R u42 Z2070 42) 57),(R u56 Z2860 56)⟩,⟨⟨Z854,(R Z4099 u32 32),Z854,Z854⟩,Z1519,(R u42 Z2346 42),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,Z4135,Z897,Z897⟩,Z1565,(R Z2406 u48 48)⟩,⟨⟨(R u71 Z302 71),Z3824,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1045,Z1768,Z2639⟩,⟨⟨Z510,Z3965,Z510,Z510⟩,(R u57 Z1226 57),(R u6 Z1923 6),(R u56 Z2767 56)⟩,⟨⟨(R u7 Z694 7),Z4042,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1412,Z2185,Z3052⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3517,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z928,Z4165,Z928,Z928⟩,Z1614,Z2427⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3907,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1089 70),Z1797,(R u56 Z2658 56)⟩,⟨⟨Z564,Z3983,Z564,Z564⟩,Z1286,(R u7 Z1967 7),Z2806⟩,⟨⟨Z735,Z4062,Z735,Z735⟩,(R (R Z1454 u61 61) u157 157),Z2258,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨Z187,Z3606,Z187,Z187⟩,Z963,(R u65 Z1670 65),(R u57 Z2503 57)⟩,⟨⟨Z424,Z3927,Z424,Z424⟩,(R u7 Z1124 7),Z1835,Z2689⟩,⟨⟨(R Z602 u5 5),Z4003,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z2004 71),Z2843⟩,⟨⟨(R u1 Z804 1),Z4083,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1500,(R (R Z2323 u105 105) u125 125),(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3670,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1000,Z1722,(R u122 Z2581 122)⟩,⟨⟨Z477,Z3945,Z477,Z477⟩,Z1158,Z1883,Z2742⟩,⟨⟨(R u6 Z642 6),Z4022,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1384,(R u57 Z2078 57),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨Z863,Z4104,Z863,Z863⟩,Z1533,(R u112 Z2358 112),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3446,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z902,Z4147,Z902,Z902⟩,Z1570,(R u112 Z2412 112)⟩,⟨⟨(R u71 Z310 71),Z3895,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1054 u69 69),Z1773,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z519,Z3969,Z519,Z519⟩,(R u57 Z1234 57),(R u70 Z1938 70),Z2778⟩,⟨⟨(R u7 Z701 7),Z4047,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1420,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3178⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3545,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z935,(R u128 Z1629 128),(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨(R u1 Z373 1),Z3911,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1097 70),Z1803,Z2662⟩,⟨⟨Z575,Z3987,Z575,Z575⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1976 7),(R u56 Z2812 56)⟩,⟨⟨(R u112 Z772 112),Z4067,(R u112 Z772 112),(R u112 Z772 112)⟩,(R (R Z1476 u89 89) u125 125),Z2276,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3613,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z977 u148 148),Z1693,Z2541⟩,⟨⟨Z433,Z3933,Z433,Z433⟩,(R u7 Z1130 7),Z1847,(R Z2698 u120 120)⟩,⟨⟨Z612,Z4009,Z612,Z612⟩,(R (R Z1348 u59 59) u155 155),(R u56 Z2023 56),Z2847⟩,⟨⟨(R Z814 u145 145),Z4088,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1509,(R (R Z2327 u105 105) u125 125),Z3317⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3743,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1004,Z1742,(R Z2590 u113 113)⟩,⟨⟨Z484,Z3949,Z484,Z484⟩,(R u56 Z1176 56),Z1890,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z651 6),Z4027,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1391,(R u42 Z2122 42),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨Z872,Z4110,Z872,Z872⟩,Z1547,(R u112 Z2369 112),Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3488,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z911,Z4152,Z911,Z911⟩,Z1575,(R u112 Z2416 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3899,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1067 6),Z1778,Z2649⟩,⟨⟨Z527,Z3975,Z527,Z527⟩,Z1271,(R u70 Z1946 70),Z2787⟩,⟨⟨(R u71 Z717 71),Z4051,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1429,Z2214,(R u128 (R u122 Z3195 122) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3551,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z945,(R u1 Z1644 1),(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨(R u1 Z385 1),Z3915,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1103 70),(R (R Z1821 u44 44) u164 164),(R u56 Z2666 56)⟩,⟨⟨Z579,Z3991,Z579,Z579⟩,(R Z1316 u89 89),(R u71 Z1991 71),Z2817⟩,⟨⟨(R u112 Z781 112),Z4072,(R u112 Z781 112),(R u112 Z781 112)⟩,(R (R Z1480 u89 89) u125 125),Z2289,Z3257⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3641,(R u6 Z259 6),(R u6 Z259 6)⟩,Z986,Z1699,Z2553⟩,⟨⟨Z442,Z3937,Z442,Z442⟩,(R u71 Z1144 71),Z1851,Z2713⟩,⟨⟨Z619,Z4013,Z619,Z619⟩,(R (R Z1371 u89 89) u123 123),(R u112 Z2042 112),(R Z2854 u120 120)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4093 u32 32),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1514,(R u42 Z2335 42),Z3321⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3754,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1029 u5 5),Z1746,Z2613⟩,⟨⟨Z495,(R Z3953 u32 32),Z495,Z495⟩,Z1194,(R Z1901 u69 69),(R u56 Z2755 56)⟩,⟨⟨(R u70 Z667 70),Z4032,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1402,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨Z878,Z4125,Z878,Z878⟩,Z1553,Z2393,Z3385⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475950 ok2475950)
