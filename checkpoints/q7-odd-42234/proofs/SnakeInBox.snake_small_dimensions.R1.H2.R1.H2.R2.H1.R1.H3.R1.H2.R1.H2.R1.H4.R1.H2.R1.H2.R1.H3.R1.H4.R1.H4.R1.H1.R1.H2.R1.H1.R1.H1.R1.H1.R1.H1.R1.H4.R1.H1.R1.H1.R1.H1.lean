import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2457882 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 59930565189677) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 3490135) (lf 11476967587) (lf 11476967587)) (node (lf 11658900734477227884572) (lf 128658162139236) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 119311307415701)) (node (node (lf 253959) (lf 679987) (lf 253959) (lf 253959)) (node (lf 6789194545579406164104) (lf 57349) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624713411) (lf 121510733373595)) (node (node (lf 6641530511650192507012) (lf 3547567) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8781505959783715651750) (lf 15704580202) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1477220814650114056) (lf 8265145767599913156766)) (node (node (lf 1286173) (lf 3244337) (lf 1286173) (lf 1286173)) (node (lf 104465954128022) (lf 102266661453876) (lf 104465954128022) (lf 104465954128022)) (lf 7449731147) (lf 1062977070778040484))) (node (node (node (lf 1597603) (lf 139104127639725) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 3424613) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971869) (lf 119311441748119)) (node (node (lf 927837191354318982) (lf 16711876792) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167038635) (lf 13422362629) (lf 129205167038635) (lf 129205167038635)) (lf 55531042054213) (lf 121510733455517)) (node (node (lf 118208171532435) (lf 3326223) (lf 118208171532435) (lf 118208171532435)) (node (lf 3557187603) (lf 13422960712) (lf 3557187603) (lf 3557187603)) (lf 8560262142083443753096) (lf 123710025179345)) (node (node (lf 14832607389) (lf 3178813) (lf 14832607389) (lf 14832607389)) (node (lf 1515673) (lf 123157785346106) (lf 1515673) (lf 1515673)) (lf 53331750412365) (lf 1071984270166769830))) (node (node (node (lf 1237127) (lf 16040943791) (lf 1237127) (lf 1237127)) (node (lf 8412526037914533249156) (lf 3342703) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12819325103) (lf 123709622509769)) (node (node (lf 3422740499) (lf 139104060407996) (lf 3422740499) (lf 3422740499)) (node (lf 90673421238059478307651620) (lf 16643981317) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8412634141899923931268) (lf 53332690034767)) (node (node (lf 119307280507029) (lf 3522841) (lf 119307280507029) (lf 119307280507029)) (node (lf 33538661834789) (lf 16644186232) (lf 33538661834789) (lf 33538661834789)) (lf 129206509461699) (lf 6778806307)) (node (node (lf 14966595743) (lf 3342661) (lf 14966595743) (lf 14966595743)) (node (lf 34638710399027) (lf 139651399532616) (lf 34638710399027) (lf 34638710399027)) (lf 1728595) (lf 136904835899561))) (node (node (node (lf 368669) (lf 16040960177) (lf 368669) (lf 368669)) (node (lf 15503581351) (lf 3187075) (lf 15503581351) (lf 15503581351)) (lf 855787295642878112) (lf 9150593986187843240136)) (node (node (lf 29139004497941) (lf 70927023841377) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 12483354682) (lf 4228243499) (lf 4228243499)) (lf 127007486173379) (lf 123710025195727)) (node (node (lf 50031738707987) (lf 3211559) (lf 50031738707987) (lf 50031738707987)) (node (lf 103915996881045) (lf 136349643374616) (lf 103915996881045) (lf 103915996881045)) (lf 14832738507) (lf 59930162520101)) (node (node (lf 15100813471) (lf 3211601) (lf 15100813471) (lf 15100813471)) (node (lf 105015911211163) (lf 138552827412566) (lf 105015911211163) (lf 105015911211163)) (lf 14430134467) (lf 13355938164705535475786)))) (node (node (node (node (lf 286739) (lf 68726792429613) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 3490139) (lf 12013854883) (lf 12013854883)) (node (lf 16980091067) (lf 15705358442) (lf 16980091067) (lf 16980091067)) (lf 990910679573217428)) (node (node (lf 647199) (lf 1728691) (lf 647199) (lf 647199)) (node (lf 8560118009301034123400) (lf 139269) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14161600707) (lf 999920078253867210)) (node (node (lf 7822230220957885309060) (lf 3227913) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702701) (lf 16912539772) (lf 11879702701) (lf 11879702701)) (lf 128106595147973) (lf 9371950412022486253726)) (node (node (lf 2214830101) (lf 3391797) (lf 2214830101) (lf 2214830101)) (node (lf 1515577) (lf 119858847760436) (lf 1515577) (lf 1515577)) (lf 14027448523) (lf 131407277777123))) (node (node (node (lf 172037) (lf 16980484301) (lf 172037) (lf 172037)) (node (lf 95119098552483) (lf 3359083) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705567) (lf 122609976631447)) (node (node (lf 401425) (lf 2072701) (lf 401425) (lf 401425)) (node (lf 129205167022243) (lf 14362001413) (lf 129205167022243) (lf 129205167022243)) (lf 97926681115941660810297348) (lf 139103322218709)) (node (node (lf 1253401) (lf 3178773) (lf 1253401) (lf 1253401)) (node (lf 1482931) (lf 14362484822) (lf 1482931) (lf 1482931)) (lf 58829979639883) (lf 123709890961569)) (node (node (lf 2214846487) (lf 3162431) (lf 2214846487) (lf 2214846487)) (node (lf 16711622809) (lf 136351925076026) (lf 16711622809) (lf 16711622809)) (lf 12396644407632502292496) (lf 128108608659657))) (node (node (node (lf 40134926082057) (lf 17114718415) (lf 40134926082057) (lf 40134926082057)) (node (lf 25841275035683) (lf 3424627) (lf 25841275035683) (lf 25841275035683)) (lf 140200551866527) (lf 119311441666201)) (node (node (lf 10403094675) (lf 1720445434923434078) (lf 10403094675) (lf 10403094675)) (node (lf 15906218155) (lf 17046683653) (lf 15906218155) (lf 15906218155)) (lf 1630279) (lf 69825498701911)) (node (node (lf 119307817394325) (lf 3277083) (lf 119307817394325) (lf 119307817394325)) (node (lf 31339638464533) (lf 17046839422) (lf 31339638464533) (lf 31339638464533)) (lf 1053955576194228418) (lf 15504023779)) (node (node (lf 12819095703) (lf 3342663) (lf 12819095703) (lf 12819095703)) (node (lf 34638576115739) (lf 125358553464916) (lf 34638576115739) (lf 34638576115739)) (lf 5704933395) (lf 15638012073))) (node (node (node (lf 1417361) (lf 15906709713) (lf 1417361) (lf 1417361)) (node (lf 10920724719606218145828) (lf 3416479) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 104465954111648) (lf 9150593986187843141784)) (node (node (lf 83417800140907063963435012) (lf 3187075) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449600047) (lf 14228185172) (lf 7449600047) (lf 7449600047)) (lf 8486430125394151096454) (lf 140202833862871)) (node (node (lf 87421711769747) (lf 3424553) (lf 87421711769747) (lf 87421711769747)) (node (lf 828761849185206420) (lf 102265856147496) (lf 828761849185206420) (lf 828761849185206420)) (lf 15906513101) (lf 1603340847750594596)) (node (node (lf 15100813465) (lf 3195219) (lf 15100813465) (lf 15100813465)) (node (lf 855787295844155546) (lf 15436824666) (lf 855787295844155546) (lf 855787295844155546)) (lf 8043744303020015894674) (lf 13355938164155175485482)))) (node (node (node (node (lf 1204357) (lf 15906726117) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 3440993) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139100906021037) (lf 136355146301546) (lf 139100906021037) (lf 139100906021037)) (lf 1761367)) (node (node (lf 1433745) (lf 206716776947768) (lf 1433745) (lf 1433745)) (node (lf 58827831894059) (lf 10200743941) (lf 58827831894059) (lf 58827831894059)) (lf 8338874188302428700867) (lf 990912328639266970)) (node (node (lf 10256524826167014998022) (lf 3260685) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1450159) (lf 10201735192) (lf 1450159) (lf 1450159)) (lf 128107132035269) (lf 1585320401457250336)) (node (node (lf 10537361557) (lf 3522869) (lf 10537361557) (lf 10537361557)) (node (lf 66524279021593) (lf 128654940913716) (lf 66524279021593) (lf 66524279021593)) (lf 13893198023) (lf 131407277777063))) (node (node (node (lf 1220741) (lf 9298226494919463764140) (lf 1220741) (lf 1220741)) (node (lf 125905692565667) (lf 3195245) (lf 125905692565667) (lf 125905692565667)) (lf 12819325103) (lf 999917878962176150)) (node (node (lf 1450129) (lf 208915800236092) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 15033171973) (lf 1417261) (lf 1417261)) (lf 117111747289283) (lf 139103053717709)) (node (node (lf 31338296188951) (lf 3162391) (lf 31338296188951) (lf 31338296188951)) (node (lf 1532083) (lf 15033573472) (lf 1532083) (lf 1532083)) (lf 12175328519692063694914) (lf 8302034753247350751392)) (node (node (lf 4228112411) (lf 3350935) (lf 4228112411) (lf 4228112411)) (node (lf 101716973658265) (lf 117661166649416) (lf 101716973658265) (lf 101716973658265)) (lf 123709085573321) (lf 15638257833))) (node (node (node (lf 6198790635083801870468) (lf 131407411994799) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11342766243) (lf 3252619) (lf 11342766243) (lf 11342766243)) (lf 12819341473) (lf 123709622493337)) (node (node (lf 14161207443) (lf 1720444884026638398) (lf 14161207443) (lf 14161207443)) (node (lf 12684992677) (lf 1187975) (lf 12684992677) (lf 12684992677)) (lf 12027664488512300269574) (lf 52232909938767)) (node (node (lf 7969714099905612644488) (lf 3277089) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363446580124630417428) (lf 109961363914776) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5167996997) (lf 15772475619)) (node (node (lf 1318945) (lf 3457353) (lf 1318945) (lf 1318945)) (node (lf 11584834533905444192282) (lf 138552693194836) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 6107586627) (lf 61030211084387))) (node (node (node (lf 1679493) (lf 130857723298000) (lf 1679493) (lf 1679493)) (node (lf 10920724719606218129416) (lf 3539325) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 5033730115) (lf 1558297154224275530)) (node (node (lf 117108257235091) (lf 3260675) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819243183) (lf 14630838362) (lf 12819243183) (lf 12819243183)) (lf 1646665) (lf 122610245099727)) (node (node (lf 120407060603027) (lf 3195179) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416606375) (lf 119858042454056) (lf 12416606375) (lf 12416606375)) (lf 8707854109071898132676) (lf 128108474425541)) (node (node (lf 2885984291) (lf 3391829) (lf 2885984291) (lf 2885984291)) (node (lf 33539064504365) (lf 139652607492186) (lf 33539064504365) (lf 33539064504365)) (lf 186922681647124) (lf 1071986469458690250)))) (node (node (node (node (lf 1335431) (lf 139104127639781) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 3228003) (lf 55528894275619) (lf 55528894275619)) (node (lf 16980091061) (lf 139654620758136) (lf 16980091061) (lf 16980091061)) (lf 12617996332616565440534)) (node (node (lf 1695879) (lf 206716776947768) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 12080021509) (lf 102816082665643) (lf 102816082665643)) (lf 46734412128323) (lf 139103322218715)) (node (node (lf 10671562903) (lf 3211535) (lf 10671562903) (lf 10671562903)) (node (lf 1450153) (lf 12080783412) (lf 1450153) (lf 1450153)) (lf 7969930299079227113608) (lf 1585337444088807456)) (node (node (lf 12684894365) (lf 3359035) (lf 12684894365) (lf 12684894365)) (node (lf 12416622761) (lf 109963645616186) (lf 12416622761) (lf 12416622761)) (lf 16040714439) (lf 131407143297191))) (node (node (node (lf 188423) (lf 1648378493627121710) (lf 188423) (lf 188423)) (node (lf 125906229469349) (lf 3162479) (lf 125906229469349) (lf 125906229469349)) (lf 1564831) (lf 123709622509781)) (node (node (lf 1812111379) (lf 16980476124) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 1884165) (lf 7315267629) (lf 7315267629)) (lf 125907840344261) (lf 9298154428528259072156)) (node (node (lf 10330428896601853558792) (lf 3375385) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12550824083) (lf 1884305) (lf 12550824083) (lf 12550824083)) (lf 120410282221763) (lf 1013430876934635680)) (node (node (lf 6375858207) (lf 3178821) (lf 6375858207) (lf 6375858207)) (node (lf 16711622825) (lf 15436677192) (lf 16711622825) (lf 16711622825)) (lf 14027432137) (lf 16712016101))) (node (node (node (lf 368657) (lf 140203773452463) (lf 368657) (lf 368657)) (node (lf 15503532199) (lf 3449251) (lf 15503532199) (lf 15503532199)) (lf 12685090993) (lf 136904298930377)) (node (node (lf 1220629) (lf 17114579134) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 11275395112) (lf 1433647) (lf 1433647)) (lf 118211393167559) (lf 69825364451359)) (node (node (lf 7969822190145161560200) (lf 3457315) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103915996995733) (lf 123155503644696) (lf 103915996995733) (lf 103915996995733)) (lf 7315497029) (lf 15772442787)) (node (node (lf 10625756950164884652048) (lf 3260747) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 103916399648923) (lf 125358687682646) (lf 103916399648923) (lf 103916399648923)) (lf 14698586323) (lf 59930565173291))) (node (node (node (lf 918828892453732484) (lf 130857454665904) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160359) (lf 3441023) (lf 128105521160359) (lf 128105521160359)) (lf 6644359235) (lf 12765570287405265141786)) (node (node (lf 99516339658901) (lf 3416479) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 15301927012) (lf 16040452267) (lf 16040452267)) (lf 44535120437257) (lf 140202699612319)) (node (node (lf 120409073901723) (lf 3522861) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819259543) (lf 128654135607336) (lf 12819259543) (lf 12819259543)) (lf 6376005711) (lf 130307766132933)) (node (node (lf 6644097059) (lf 3539285) (lf 6644097059) (lf 6644097059)) (node (lf 68723570860061) (lf 136354475212896) (lf 68723570860061) (lf 68723570860061)) (lf 119311307530389) (lf 1071985919098699946))))) (node (node (node (node (node (lf 286725) (lf 68726792478797) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 3359067) (lf 12013838499) (lf 12013838499)) (node (lf 12685107381) (lf 136354743648356) (lf 12685107381) (lf 12685107381)) (lf 121510330671253)) (node (node (lf 385031) (lf 203416228479026) (lf 385031) (lf 385031)) (node (lf 8560118009301034123428) (lf 1105925) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14161584323) (lf 122610245066955)) (node (node (lf 7822122132367603810436) (lf 3383707) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 16643981319) (lf 1450033) (lf 1450033)) (lf 1477224663142154248) (lf 9371954918371161194654)) (node (node (lf 2214830107) (lf 3309873) (lf 2214830107) (lf 2214830107)) (node (lf 101167016493206) (lf 109963242962996) (lf 101167016493206) (lf 101167016493206)) (lf 6375989319) (lf 1044961022799544484))) (node (node (node (lf 873787397950718084) (lf 16980484325) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 3457381) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298010295745849426076) (lf 122610110881991)) (node (node (lf 1187857) (lf 136904768684216) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 13422862408) (lf 102816082649251) (lf 102816082649251)) (lf 55531042086981) (lf 139103053766861)) (node (node (lf 14429642899) (lf 3358995) (lf 14429642899) (lf 14429642899)) (node (lf 3959840803) (lf 14227767313) (lf 3959840803) (lf 3959840803)) (lf 1663051) (lf 123710025179297)) (node (node (lf 8117414157133615939732) (lf 3195197) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 2039993) (lf 125356808634426) (lf 2039993) (lf 2039993)) (lf 53331750412361) (lf 1071983720075411622))) (node (node (node (lf 1368199) (lf 17114718439) (lf 1368199) (lf 1368199)) (node (lf 8412526040113556504708) (lf 3482023) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12819325087) (lf 136904298930391)) (node (node (lf 5570224147) (lf 139104060407996) (lf 5570224147) (lf 5570224147)) (node (lf 11879686315) (lf 16644087928) (lf 11879686315) (lf 11879686315)) (lf 8412670170696942895236) (lf 69825498701915)) (node (node (lf 119307817394327) (lf 3162395) (lf 119307817394327) (lf 119307817394327)) (node (lf 33538661834773) (lf 16912449553) (lf 33538661834773) (lf 33538661834773)) (lf 129207314800843) (lf 7181459523)) (node (node (lf 10671579287) (lf 3162439) (lf 10671579287) (lf 10671579287)) (node (lf 34638710399019) (lf 117661971955796) (lf 34638710399019) (lf 34638710399019)) (lf 5839167571) (lf 128108474212521))) (node (node (node (lf 630813) (lf 16040927441) (lf 630813) (lf 630813)) (node (lf 8486285992611741450374) (lf 3219847) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 104466222612656) (lf 8265118743802991411352)) (node (node (lf 46731190542357) (lf 70927023808609) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468971) (lf 13422362631) (lf 7449468971) (lf 7449468971)) (lf 127008023044291) (lf 140202833862875)) (node (node (lf 10404224882845128286226) (lf 3227943) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 6936804533563976614036) (lf 138548666662936) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 15906480331) (lf 55531981545509)) (node (node (lf 10805813401) (lf 3244369) (lf 10805813401) (lf 10805813401)) (node (lf 102816351084699) (lf 139652339056726) (lf 102816351084699) (lf 102816351084699)) (lf 14430134419) (lf 13355938164705535475754)))) (node (node (node (node (lf 548883) (lf 13429788191944845590572) (lf 548883) (lf 548883)) (node (lf 15235080355) (lf 3318163) (lf 15235080355) (lf 15235080355)) (node (lf 103916399665325) (lf 16644882552) (lf 103916399665325) (lf 103916399665325)) (lf 972894631594852500)) (node (node (lf 647215) (lf 15168323762) (lf 647215) (lf 647215)) (node (lf 8560118009301034107016) (lf 1187845) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15235342531) (lf 8191345281055680184474)) (node (node (lf 1237015) (lf 3178765) (lf 1237015) (lf 1237015)) (node (lf 11879702701) (lf 17046683655) (lf 11879702701) (lf 11879702701)) (lf 114912455614601) (lf 1843297)) (node (node (lf 4093911069) (lf 3424565) (lf 4093911069) (lf 4093911069)) (node (lf 31339638497305) (lf 123157382692916) (lf 31339638497305) (lf 31339638497305)) (lf 14027448519) (lf 128108608643271))) (node (node (node (lf 303109) (lf 16980484269) (lf 303109) (lf 303109)) (node (lf 99517145063587) (lf 3391851) (lf 99517145063587) (lf 99517145063587)) (lf 1432179320012783646) (lf 118211661586583)) (node (node (lf 663569) (lf 70926889492541) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 14362386518) (lf 837765199746654370) (lf 837765199746654370)) (lf 112713432342723) (lf 123709890928797)) (node (node (lf 18143619768341) (lf 3195157) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550840499) (lf 14630469649) (lf 12550840499) (lf 12550840499)) (lf 58829979607107) (lf 123709890896033)) (node (node (lf 4228128799) (lf 3244351) (lf 4228128799) (lf 4228128799)) (node (lf 12416622761) (lf 138550948364346) (lf 12416622761) (lf 12416622761)) (lf 12396644407632502259728) (lf 128108608659625))) (node (node (node (lf 79790579942186610048679940) (lf 17114718383) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1324083581899038726) (lf 3473779) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 17114325167) (lf 136903762043033)) (node (node (lf 12013707411) (lf 1720445434923434046) (lf 12013707411) (lf 12013707411)) (node (lf 11879686309) (lf 17046741118) (lf 11879686309) (lf 11879686309)) (lf 47833655337027) (lf 53332690001951)) (node (node (lf 119309428007061) (lf 3178785) (lf 119309428007061) (lf 119309428007061)) (node (lf 33538661720085) (lf 92369177608216) (lf 33538661720085) (lf 33538661720085)) (lf 1053962173398221003) (lf 15772459235)) (node (node (lf 14966579351) (lf 3375433) (lf 14966579351) (lf 14966579351)) (node (lf 11584834534455804051498) (lf 15436775508) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 6107619411) (lf 136904835670185))) (node (node (node (lf 1679505) (lf 15906709681) (lf 1679505) (lf 1679505)) (node (lf 10920688686960707141640) (lf 3441021) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 103366442483872) (lf 9150593986187708924056)) (node (node (lf 83418980732527781374738436) (lf 3195139) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 91277957943850287122169894) (lf 14362001415) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8486466154191170060422) (lf 123710025162911)) (node (node (lf 102815008792731) (lf 3457321) (lf 102815008792731) (lf 102815008792731)) (node (lf 846776247694688404) (lf 109962437656616) (lf 846776247694688404) (lf 846776247694688404)) (lf 14832738501) (lf 1603336999258325028)) (node (node (lf 8264866511433774596240) (lf 3227987) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 846779546229620890) (lf 128657491050586) (lf 846779546229620890) (lf 846779546229620890)) (lf 1744981) (lf 131407546245323)))) (node (node (node (node (lf 1335429) (lf 16980484331) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 3490145) (lf 1351717) (lf 1351717)) (node (lf 139100906021021) (lf 138554169589866) (lf 139100906021021) (lf 139100906021021)) (lf 47834326425623)) (node (node (lf 1695889) (lf 206716776947768) (lf 1695889) (lf 1695889)) (node (lf 58827831861283) (lf 10201636888) (lf 58827831861283) (lf 58827831861283)) (lf 1613893) (lf 999919527894007962)) (node (node (lf 10256777031044682629126) (lf 3293453) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11879686313) (lf 11274616849) (lf 11879686313) (lf 11879686313)) (lf 128107668906181) (lf 1585337444088922144)) (node (node (lf 12684861595) (lf 3178809) (lf 12684861595) (lf 12684861595)) (node (lf 1405154423310975000) (lf 136351522422836) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 14966972619) (lf 128108608413863))) (node (node (node (lf 1351813) (lf 1957999) (lf 1351813) (lf 1351813)) (node (lf 125906229436579) (lf 3244397) (lf 125906229436579) (lf 125906229436579)) (lf 12819325087) (lf 972895731106496662)) (node (node (lf 1712273) (lf 208915598770236) (lf 1712273) (lf 1712273)) (node (lf 7315234859) (lf 15033475168) (lf 7315234859) (lf 7315234859)) (lf 125907840311491) (lf 139103053717661)) (node (node (lf 18143619751945) (lf 3211543) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466531) (lf 15301640209) (lf 1466531) (lf 1466531)) (lf 113813212455107) (lf 1013431976714764448)) (node (node (lf 6375596059) (lf 3547567) (lf 6375596059) (lf 6375596059)) (node (lf 136901614280873) (lf 119860189937736) (lf 136901614280873) (lf 136901614280873)) (lf 14027448521) (lf 136904835915977))) (node (node (node (lf 7379382255801213173892) (lf 140203773485263) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127004935774371) (lf 3375481) (lf 127004935774371) (lf 127004935774371)) (lf 12819308721) (lf 136903762026697)) (node (node (lf 12013756563) (lf 140203773386943) (lf 12013756563) (lf 12013756563)) (node (lf 15906218149) (lf 10200743943) (lf 15906218149) (lf 15906218149)) (lf 113812943986883) (lf 69825364451415)) (node (node (lf 7969822190145161576596) (lf 3293473) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11363464594523139899412) (lf 116558433779736) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315497035) (lf 15504007363)) (node (node (lf 53328528793625) (lf 3162443) (lf 53328528793625) (lf 53328528793625)) (node (lf 105016045559987) (lf 139652204838996) (lf 105016045559987) (lf 105016045559987)) (lf 6107586579) (lf 61030211084363))) (node (node (node (lf 1417373) (lf 130857723297968) (lf 1417373) (lf 1417373)) (node (lf 97318121824421) (lf 3359103) (lf 97318121824421) (lf 97318121824421)) (lf 5570601027) (lf 1558297154224275482)) (node (node (lf 99516339626131) (lf 3293443) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040468655) (lf 15033171975) (lf 16040468655) (lf 16040468655)) (lf 44535120453701) (lf 140202699612375)) (node (node (lf 120409073885339) (lf 3260715) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819308711) (lf 123156577386536) (lf 12819308711) (lf 12819308711)) (lf 1695823) (lf 128108474425509)) (node (node (lf 3422855203) (lf 3424597) (lf 3422855203) (lf 3422855203)) (node (lf 33539064504349) (lf 125359358771296) (lf 33539064504349) (lf 33539064504349)) (lf 1531270608053633044) (lf 1071986469458690218)))) (node (node (node (node (lf 1597575) (lf 130307900350669) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 3309923) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091053) (lf 139654889193596) (lf 16980091053) (lf 16980091053)) (lf 1540282755446358038)) (node (node (lf 1433759) (lf 136904835801273) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 12080685108) (lf 129204361732267) (lf 129204361732267)) (lf 55531042021443) (lf 123709890977949)) (node (node (lf 118208171548823) (lf 3244303) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466419) (lf 12482723857) (lf 1466419) (lf 1466419)) (lf 8560226109437932765320) (lf 123710025212121)) (node (node (lf 14832378013) (lf 3391803) (lf 14832378013) (lf 14832378013)) (node (lf 12416622745) (lf 116560715481146) (lf 12416622745) (lf 12416622745)) (lf 16040845519) (lf 1071984270166999238))) (node (node (node (lf 319495) (lf 16040943847) (lf 319495) (lf 319495)) (node (lf 125906229502117) (lf 3211631) (lf 125906229502117) (lf 125906229502117)) (lf 2089151) (lf 119311441764553)) (node (node (lf 3422724115) (lf 16980476092) (lf 3422724115) (lf 3422724115)) (node (lf 4094009381) (lf 1884293) (lf 4094009381) (lf 4094009381)) (lf 125908377215173) (lf 9298167940976408625308)) (node (node (lf 10330428900450345598984) (lf 3408153) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1482805) (lf 15704342545) (lf 1482805) (lf 1482805)) (lf 129206375243971) (lf 1859683)) (node (node (lf 10805829787) (lf 3195205) (lf 10805829787) (lf 10805829787)) (node (lf 16711622809) (lf 128656283091016) (lf 16711622809) (lf 16711622809)) (lf 15101206733) (lf 15638241481))) (node (node (node (lf 630801) (lf 9372022478413690945710) (lf 630801) (lf 630801)) (node (lf 11745419427) (lf 3473785) (lf 11745419427) (lf 11745419427)) (lf 12685090977) (lf 123709622395033)) (node (node (lf 29138736029715) (lf 140203706269886) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719399) (lf 12080021511) (lf 3288719399) (lf 3288719399)) (lf 127007486189767) (lf 69825364418639)) (node (node (lf 1269787) (lf 3178789) (lf 1269787) (lf 1269787)) (node (lf 99517816152213) (lf 125354526933016) (lf 99517816152213) (lf 99517816152213)) (lf 12249124497688531386436) (lf 8634112179769926238370)) (node (node (lf 10805829789) (lf 3342667) (lf 10805829789) (lf 10805829789)) (node (lf 103916399583387) (lf 15436791894) (lf 103916399583387) (lf 103916399583387)) (lf 14295916739) (lf 61030076801099))) (node (node (node (lf 253969) (lf 129757943038128) (lf 253969) (lf 253969)) (node (lf 128104984289445) (lf 3473791) (lf 128104984289445) (lf 128104984289445)) (lf 6644392003) (lf 122610379350227)) (node (node (lf 117108525703317) (lf 3449251) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 1884167) (lf 12819226791) (lf 12819226791)) (lf 1477224663142154308) (lf 140202699579599)) (node (node (lf 120409073868947) (lf 3457327) (lf 120409073868947) (lf 120409073868947)) (node (lf 12013854871) (lf 136350717116456) (lf 12013854871) (lf 12013854871)) (lf 7449747535) (lf 128108474179749)) (node (node (lf 6644129827) (lf 3359063) (lf 6644129827) (lf 6644129827)) (node (lf 68723570810925) (lf 138553498501216) (lf 68723570810925) (lf 68723570810925)) (lf 121510330785941) (lf 1941613))))) (node (node (node (node (node (lf 548869) (lf 68726792478765) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 3391835) (lf 15235063971) (lf 15235063971)) (node (lf 12685107373) (lf 138553766936676) (lf 12685107373) (lf 12685107373)) (lf 990910679573217476)) (node (node (lf 647175) (lf 1859795) (lf 647175) (lf 647175)) (node (lf 8560081976655523119240) (lf 1089543) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15235326147) (lf 122610245066907)) (node (node (lf 7822230218758660702340) (lf 3178761) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 26941189365801) (lf 16644104312) (lf 26941189365801) (lf 26941189365801)) (lf 1477224663142137864) (lf 9371954918371161129118)) (node (node (lf 1946378261) (lf 3277107) (lf 1946378261) (lf 1946378261)) (node (lf 104465954029718) (lf 116560312827956) (lf 104465954029718) (lf 104465954029718)) (lf 7449731143) (lf 1062975421309026468))) (node (node (node (lf 1089541) (lf 15906676941) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 3506533) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1564735) (lf 122610110881943)) (node (node (lf 139273) (lf 136904768684216) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 14227767301) (lf 129204361715875) (lf 129204361715875)) (lf 97926090784102505085681668) (lf 139103053766813)) (node (node (lf 14429708439) (lf 3391763) (lf 14429708439) (lf 14429708439)) (node (lf 3959840787) (lf 14228267092) (lf 3959840787) (lf 3959840787)) (lf 58829040083011) (lf 123710025113761)) (node (node (lf 1302559) (lf 3277117) (lf 1302559) (lf 1302559)) (node (lf 12416524441) (lf 15436562490) (lf 12416524441) (lf 12416524441)) (lf 53331750395977) (lf 15638257893))) (node (node (node (lf 1630343) (lf 16040911055) (lf 1630343) (lf 1630343)) (node (lf 8412526040113757855876) (lf 3359091) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 17114325179) (lf 123709622509721)) (node (node (lf 82814444134824463330082835) (lf 2089087) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11611234469) (lf 16912449541) (lf 11611234469) (lf 11611234469)) (lf 8412670172895966150788) (lf 53332690034719)) (node (node (lf 119307280507017) (lf 3195163) (lf 119307280507017) (lf 119307280507017)) (node (lf 29140480991253) (lf 16912621692) (lf 29140480991253) (lf 29140480991253)) (lf 129207314768067) (lf 7181459491)) (node (node (lf 12819095707) (lf 3211591) (lf 12819095707) (lf 12819095707)) (node (lf 34638710399003) (lf 119860995244116) (lf 34638710399003) (lf 34638710399003)) (lf 6107603027) (lf 16712016073))) (node (node (node (lf 9887797121271134814212) (lf 16040927409) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1384489) (lf 3375485) (lf 1384489) (lf 1384489)) (lf 104466222612640) (lf 9150593986187843240088)) (node (node (lf 46732801155093) (lf 70926889590881) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243495) (lf 13422878792) (lf 4228243495) (lf 4228243495)) (lf 127008023109831) (lf 123710025195679)) (node (node (lf 10404368998033204142098) (lf 3309863) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 846777897163571364) (lf 139648178307096) (lf 846777897163571364) (lf 846777897163571364)) (lf 14027432133) (lf 59930162274341)) (node (node (lf 123705863938201) (lf 3342673) (lf 123705863938201) (lf 123705863938201)) (node (lf 855787295844221098) (lf 123159932829786) (lf 855787295844221098) (lf 855787295844221098)) (lf 14698569923) (lf 13355938164705535279146)))) (node (node (node (node (lf 548899) (lf 13429720636300764741676) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 3375457) (lf 12013887651) (lf 12013887651)) (node (lf 103916399665309) (lf 16913318012) (lf 103916399665309) (lf 103916399665309)) (lf 990909030104334484)) (node (node (lf 9961593105864873607174) (lf 2039929) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 1089553) (lf 1400875) (lf 1400875)) (lf 14161633475) (lf 999920078253867162)) (node (node (lf 47830433718291) (lf 3195149) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702697) (lf 17046757502) (lf 11879702697) (lf 11879702697)) (lf 128107668906183) (lf 53332689952801)) (node (node (lf 4093878293) (lf 3473717) (lf 4093878293) (lf 4093878293)) (node (lf 66524279119913) (lf 125356405981236) (lf 66524279119913) (lf 66524279119913)) (lf 14966989007) (lf 128108608643239))) (node (node (node (lf 565253) (lf 139104127590605) (lf 565253) (lf 565253)) (node (lf 125905424130211) (lf 3441003) (lf 125905424130211) (lf 125905424130211)) (lf 1432213954964602910) (lf 122609976533143)) (node (node (lf 1187977) (lf 208915800236140) (lf 1187977) (lf 1187977)) (node (lf 1053937981860438178) (lf 14630469637) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111478853827) (lf 139103322218701)) (node (node (lf 13745439023113) (lf 3227925) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148170915) (lf 14630920282) (lf 12148170915) (lf 12148170915)) (lf 12175256455500821782594) (lf 123709622460577)) (node (node (lf 6375612447) (lf 3277119) (lf 6375612447) (lf 6375612447)) (node (lf 12416622745) (lf 139650460008506) (lf 12416622745) (lf 12416622745)) (lf 114912858317001) (lf 16712016103))) (node (node (node (lf 79791760533807327459983364) (lf 140203773485287) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1324083581831888902) (lf 3506547) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 17114325151) (lf 123709622493385)) (node (node (lf 14161191059) (lf 1720445434923302974) (lf 14161191059) (lf 14161191059)) (node (lf 12685025453) (lf 139271) (lf 12685025453) (lf 12685025453)) (lf 47834058006599) (lf 69825498701903)) (node (node (lf 119309428072601) (lf 3211553) (lf 119309428072601) (lf 119309428072601)) (node (lf 11363464596172608782372) (lf 98966247473176) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1679437) (lf 15369789635)) (node (node (lf 14966841503) (lf 3408201) (lf 14966841503) (lf 14966841503)) (node (lf 11584834534455804051482) (lf 128657088397396) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 5839151171) (lf 9150634525732254580904))) (node (node (node (lf 1286277) (lf 15906513073) (lf 1286277) (lf 1286277)) (node (lf 10920724715757726105608) (lf 3473789) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1597507) (lf 1794139)) (node (node (lf 86321931657363) (lf 3219847) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702699) (lf 14362402902) (lf 11879702699) (lf 11879702699)) (lf 8486466157489772093574) (lf 140202833862863)) (node (node (lf 120407194837147) (lf 3522857) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163456660) (lf 116559507521576) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906480325) (lf 13134568224772871192612)) (node (node (lf 1335331) (lf 3277139) (lf 1335331) (lf 1335331)) (node (lf 855786745484361882) (lf 136354072559706) (lf 855786745484361882) (lf 855786745484361882)) (lf 46734814781461) (lf 131407411765419)))) (node (node (node (node (lf 1597573) (lf 15906726093) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 3514795) (lf 29139809902627) (lf 29139809902627)) (node (lf 12685058221) (lf 139653681234026) (lf 12685058221) (lf 12685058221)) (lf 52232641372183)) (node (node (lf 1302663) (lf 25233924152) (lf 1302663) (lf 1302663)) (node (lf 10994736874783114616866) (lf 11274616837) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 46734143692867) (lf 123709890978005)) (node (node (lf 10268893331) (lf 3326221) (lf 10268893331) (lf 10268893331)) (node (lf 11879686313) (lf 11275477032) (lf 11879686313) (lf 11879686313)) (lf 128107668971721) (lf 12987084341976450596896)) (node (node (lf 14832345243) (lf 3211577) (lf 14832345243) (lf 14832345243)) (node (lf 1405189058262794264) (lf 138550545711156) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 16040714443) (lf 131407143526599))) (node (node (node (lf 1613957) (lf 69826438324303) (lf 1613957) (lf 1613957)) (node (lf 99517413531813) (lf 3309933) (lf 99517413531813) (lf 99517413531813)) (lf 17114325179) (lf 999917878962077846)) (node (node (lf 1204243) (lf 1711438235534458940) (lf 1204243) (lf 1204243)) (node (lf 3288703013) (lf 15301640197) (lf 3288703013) (lf 3288703013)) (lf 125908377182403) (lf 8265136760400524181660)) (node (node (lf 10330320810210796666888) (lf 3227927) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1466515) (lf 15302008932) (lf 1466515) (lf 1466515)) (lf 120410416455883) (lf 1013431976714698912)) (node (node (lf 4228112407) (lf 3424579) (lf 4228112407) (lf 4228112407)) (node (lf 136901614280857) (lf 123158724870216) (lf 136901614280857) (lf 136901614280857)) (lf 15101206735) (lf 136904835915945))) (node (node (node (lf 7379454313395251101828) (lf 140203773485231) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11745435815) (lf 3408249) (lf 11745435815) (lf 11745435815)) (lf 12819308705) (lf 119311307448473)) (node (node (lf 14161240211) (lf 17114710238) (lf 14161240211) (lf 14161240211)) (node (lf 15906349229) (lf 10201653272) (lf 15906349229) (lf 15906349229)) (lf 118210990497987) (lf 52232909938719)) (node (node (lf 7969822186296669536392) (lf 3359011) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11363464596172608667668) (lf 117657945423896) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436448837) (lf 15504007331)) (node (node (lf 53328528777241) (lf 3195211) (lf 53328528777241) (lf 53328528777241)) (node (lf 105016045559979) (lf 119861129461846) (lf 105016045559979) (lf 105016045559979)) (lf 102157552558725185994768402) (lf 61030211084331))) (node (node (node (lf 1679517) (lf 1071986469257216176) (lf 1679517) (lf 1679517)) (node (lf 128104447402149) (lf 3383707) (lf 128104447402149) (lf 128104447402149)) (lf 6644342851) (lf 1558297154224209946)) (node (node (lf 117108525670547) (lf 3326211) (lf 117108525670547) (lf 117108525670547)) (node (lf 11745452199) (lf 15033491552) (lf 11745452199) (lf 11745452199)) (lf 40136939708425) (lf 122610245099679)) (node (node (lf 102815008776339) (lf 3309867) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416508055) (lf 125355600674856) (lf 12416508055) (lf 12416508055)) (lf 5436465227) (lf 130307497681093)) (node (node (lf 6644080675) (lf 3473749) (lf 6644080675) (lf 6644080675)) (node (lf 68723570860085) (lf 15436873824) (lf 68723570860085) (lf 68723570860085)) (lf 1531270608053633044) (lf 1071986469458493610)))) (node (node (node (node (lf 1335443) (lf 130307900350637) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 3375461) (lf 55528357437477) (lf 55528357437477)) (lf 16980091037) (lf 1540278906820018198)) (node (node (lf 1695903) (lf 16712007896) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 12482723845) (lf 102815948431523) (lf 102815948431523)) (lf 46734412161093) (lf 121510733455565)) (node (node (lf 14429659287) (lf 3260687) (lf 14429659287) (lf 14429659287)) (node (lf 3959857203) (lf 12483436602) (lf 3959857203) (lf 3959857203)) (lf 8560262138234951729288) (lf 123710025212113)) (node (node (lf 12684861589) (lf 3440955) (lf 12684861589) (lf 12684861589)) (node (lf 16711622837) (lf 117660227125306) (lf 16711622837) (lf 16711622837)) (lf 8781650092566125297862) (lf 1071984270166999206))) (node (node (node (lf 581639) (lf 17114718443) (lf 581639) (lf 581639)) (node (lf 6641602578041397330052) (lf 3285391) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17114325167) (lf 136903762043093)) (node (node (lf 5570207763) (lf 16980345020) (lf 5570207763) (lf 5570207763)) (node (lf 7315234853) (lf 15704342533) (lf 7315234853) (lf 7315234853)) (lf 125908377247941) (lf 1826911)) (node (node (lf 10330428900450345582600) (lf 3424537) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33538930286643) (lf 15704662122) (lf 33538930286643) (lf 33538930286643)) (lf 129207314784459) (lf 7181475939)) (node (node (lf 10805829783) (lf 3227973) (lf 10805829783) (lf 10805829783)) (node (lf 136901614182553) (lf 136352864600136) (lf 136901614182553) (lf 136901614182553)) (lf 15101206729) (lf 15638241449))) (node (node (node (lf 237573) (lf 16040960233) (lf 237573) (lf 237573)) (node (lf 127005338427555) (lf 3506553) (lf 127005338427555) (lf 127005338427555)) (lf 12685025441) (lf 136904298930329)) (node (node (lf 46730922074131) (lf 140203706269886) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228259887) (lf 12080701492) (lf 4228259887) (lf 4228259887)) (lf 127008023060679) (lf 69825364418591)) (node (node (lf 50031738724379) (lf 3227941) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916265447589) (lf 15436283928) (lf 103916265447589) (lf 103916265447589)) (lf 14027432139) (lf 1876069)) (node (node (lf 10805829785) (lf 3457357) (lf 10805829785) (lf 10805829785)) (node (lf 105015911276715) (lf 128657222615126) (lf 105015911276715) (lf 105015911276715)) (lf 14295916691) (lf 61030076801067))) (node (node (node (lf 385041) (lf 811091) (lf 385041) (lf 385041)) (node (lf 128105521160357) (lf 3506559) (lf 128105521160357) (lf 128105521160357)) (lf 97322144410151951708749891) (lf 122610379350219)) (node (node (lf 117110136316053) (lf 3482023) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 1884295) (lf 16040452263) (lf 16040452263)) (lf 12101424440460528091144) (lf 140202699579551)) (node (node (lf 837756402579759250) (lf 3178801) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819161239) (lf 138549740404776) (lf 12819161239) (lf 12819161239)) (lf 5302214727) (lf 130307497435301)) (node (node (lf 87650737709102135901454371) (lf 3408215) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 68723570810909) (lf 139653010145376) (lf 68723570810909) (lf 68723570810909)) (lf 121510599237829) (lf 68726792478821))))) (node (node (node (node (node (lf 548871) (lf 68726792429645) (lf 548871) (lf 548871)) (node (lf 11476983971) (lf 3440987) (lf 11476983971) (lf 11476983971)) (node (lf 12685107357) (lf 139653278580836) (lf 12685107357) (lf 12685107357)) (lf 8117540287063797563540)) (node (node (lf 385055) (lf 1859763) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 1106053) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624729795) (lf 122610245001371)) (node (node (lf 7822230220957683957892) (lf 3211529) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1369121227842879504) (lf 16912449543) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 114912455614661) (lf 9371954918370892693662)) (node (node (lf 4093878299) (lf 3375413) (lf 4093878299) (lf 4093878299)) (node (lf 104465551376534) (lf 117659824472116) (lf 104465551376534) (lf 104465551376534)) (lf 7449862223) (lf 1062977070777794724))) (node (node (node (lf 73733) (lf 15906676909) (lf 73733) (lf 73733)) (node (lf 88255274414894044026257412) (lf 3539301) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 69823216705583) (lf 119311441649815)) (node (node (lf 270353) (lf 136904768684216) (lf 270353) (lf 270353)) (node (lf 129205167055019) (lf 14228168788) (lf 129205167055019) (lf 129205167055019)) (lf 97926681079912863791333380) (lf 123709890928845)) (node (node (lf 7895918115861830975622) (lf 3522835) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11289668610479358230546) (lf 14362001425) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 58829979623499) (lf 123709890961617)) (node (node (lf 2214846491) (lf 3309885) (lf 2214846491) (lf 2214846491)) (node (lf 16711622825) (lf 128655343566906) (lf 16711622825) (lf 16711622825)) (lf 12396576851988690042896) (lf 136904835916005))) (node (node (node (lf 1122313) (lf 16040911023) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 3391859) (lf 1368103) (lf 1368103)) (lf 140200551866543) (lf 136903762043081)) (node (node (lf 10134659219) (lf 69826438225983) (lf 10134659219) (lf 10134659219)) (node (lf 12684992683) (lf 16912523388) (lf 12684992683) (lf 12684992683)) (lf 8412670172896167501956) (lf 53332690001999)) (node (node (lf 101715631349909) (lf 3244315) (lf 101715631349909) (lf 101715631349909)) (node (lf 33538930286629) (lf 17046683665) (lf 33538930286629) (lf 33538930286629)) (lf 981897982156300482) (lf 13060772240729089523746)) (node (node (lf 14966579355) (lf 3227975) (lf 14966579355) (lf 14966579355)) (node (lf 33539064487963) (lf 123159530176596) (lf 33539064487963) (lf 33539064487963)) (lf 5704933443) (lf 16712016041))) (node (node (node (lf 1286289) (lf 16040730801) (lf 1286289) (lf 1286289)) (node (lf 89462576903014139050622984) (lf 3391869) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 104466222547104) (lf 9150562459341049888920)) (node (node (lf 46732801187861) (lf 3162371) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468967) (lf 14227767303) (lf 7449468967) (lf 7449468967)) (lf 7896134315035445444742) (lf 123710025162959)) (node (node (lf 10404369013426501156891) (lf 3408169) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 846777897163571348) (lf 98967321215016) (lf 846777897163571348) (lf 846777897163571348)) (lf 14832771277) (lf 1603340847750594628)) (node (node (lf 15100813469) (lf 3162451) (lf 15100813469) (lf 15100813469)) (node (lf 855787295844221082) (lf 125358956118106) (lf 855787295844221082) (lf 855787295844221082)) (lf 14698569875) (lf 13355929156955920744490)))) (node (node (node (node (lf 9518817198302440767492) (lf 13429788191944845393964) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235113123) (lf 3408225) (lf 15235113123) (lf 15235113123)) (node (lf 139100906021045) (lf 17047535742) (lf 139100906021045) (lf 139100906021045)) (lf 990910679573102740)) (node (node (lf 1302673) (lf 25233981561) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 1187973) (lf 58827831877675) (lf 58827831877675)) (lf 15235375299) (lf 999920078253801626)) (node (node (lf 47830836387863) (lf 3244301) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702697) (lf 10200743953) (lf 11879702697) (lf 11879702697)) (lf 119311039013061) (lf 1585337444088922192)) (node (node (lf 10805813403) (lf 3506485) (lf 10805813403) (lf 10805813403)) (node (lf 66524279119897) (lf 15436513332) (lf 66524279119897) (lf 66524279119897)) (lf 16040730831) (lf 131407277777095))) (node (node (node (lf 1122437) (lf 139104127590573) (lf 1122437) (lf 1122437)) (node (lf 99517413499043) (lf 3457387) (lf 99517413499043) (lf 99517413499043)) (lf 1564859) (lf 999917878962176198)) (node (node (lf 1319057) (lf 1711438235534458940) (lf 1319057) (lf 1319057)) (node (lf 1053944579064422562) (lf 14630821978) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125907571876035) (lf 139103322218653)) (node (node (lf 18143619768329) (lf 3277077) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170899) (lf 15033171985) (lf 12148170899) (lf 12148170899)) (lf 12175328513094859710530) (lf 1013431976714764496)) (node (node (lf 2080595991) (lf 3309887) (lf 2080595991) (lf 2080595991)) (node (lf 16711622837) (lf 116561655005256) (lf 16711622837) (lf 16711622837)) (lf 14027448525) (lf 15638257865))) (node (node (node (lf 110512261243017) (lf 131407411994831) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218610196643) (lf 3539315) (lf 96218610196643) (lf 96218610196643)) (lf 12819341489) (lf 136904298930389)) (node (node (lf 10403111059) (lf 14093889002892771967038) (lf 10403111059) (lf 10403111059)) (node (lf 15906250925) (lf 1187847) (lf 15906250925) (lf 15906250925)) (lf 12027628456416746422278) (lf 69825498701855)) (node (node (lf 6789122479188201341064) (lf 3244321) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464596172608782356) (lf 102264782405656) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436448843) (lf 15369789603)) (node (node (lf 8191210140627843104918) (lf 3424585) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11584825526706189451290) (lf 136353669906516) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 5839151123) (lf 1925227))) (node (node (node (lf 1417349) (lf 15638077617) (lf 1417349) (lf 1417349)) (node (lf 10920724719606218145800) (lf 3506557) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 4765294659) (lf 52232909905947)) (node (node (lf 99516071190675) (lf 3227907) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 14630469639) (lf 11879702695) (lf 11879702695)) (lf 8486466157489704943750) (lf 140202833862815)) (node (node (lf 102814874558611) (lf 3162411) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819308723) (lf 117659019165736) (lf 12819308723) (lf 12819308723)) (lf 15906611405) (lf 1603340847750348836)) (node (node (lf 2617548835) (lf 3375445) (lf 2617548835) (lf 2617548835)) (node (lf 1548349) (lf 138553095848026) (lf 1548349) (lf 1548349)) (lf 186922681647172) (lf 129207851638955)))) (node (node (node (node (lf 1204359) (lf 15906726061) (lf 1204359) (lf 1204359)) (node (lf 55528088969251) (lf 3195235) (lf 55528088969251) (lf 55528088969251)) (node (lf 12685058205) (lf 138555109113976) (lf 12685058205) (lf 12685058205)) (lf 1540282755446358086)) (node (node (lf 1433735) (lf 206716776947768) (lf 1433735) (lf 1433735)) (node (lf 96218878664867) (lf 11275378728) (lf 96218878664867) (lf 96218878664867)) (lf 55530236715075) (lf 123709890977997)) (node (node (lf 118207768879251) (lf 3162383) (lf 118207768879251) (lf 118207768879251)) (node (lf 1450157) (lf 12080021521) (lf 1450157) (lf 1450157)) (lf 8560262142083443769540) (lf 12987084341976450596896)) (node (node (lf 10805813397) (lf 3309881) (lf 10805813397) (lf 10805813397)) (node (lf 1515701) (lf 139650057355316) (lf 1515701) (lf 1515701)) (lf 14966972615) (lf 127008828350631))) (node (node (node (lf 73735) (lf 69826438324271) (lf 73735) (lf 73735)) (node (lf 125905692598437) (lf 3342701) (lf 125905692598437) (lf 125905692598437)) (lf 1564847) (lf 999917328870719638)) (node (node (lf 1543675923) (lf 139104127525053) (lf 1543675923) (lf 1543675923)) (node (lf 4094042157) (lf 15301910628) (lf 4094042157) (lf 4094042157)) (lf 117111747322053) (lf 9298167940976811278492)) (node (node (lf 10330428900450345598996) (lf 3277079) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12550824099) (lf 1884177) (lf 12550824099) (lf 12550824099)) (lf 129206509478091) (lf 1013431976446263456)) (node (node (lf 6375596055) (lf 3490115) (lf 6375596055) (lf 6375596055)) (node (lf 12416524441) (lf 125357748158536) (lf 12416524441) (lf 12416524441)) (lf 123709085556937) (lf 128108608430249))) (node (node (node (lf 237585) (lf 140203773452495) (lf 237585) (lf 237585)) (node (lf 127005338443943) (lf 3424633) (lf 127005338443943) (lf 127005338443943)) (lf 12819243169) (lf 136903762026649)) (node (node (lf 7748434236364146507923) (lf 17114710206) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8707709976289488486564) (lf 11274616839) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127007083520195) (lf 69825364451407)) (node (node (lf 7969822190145161576584) (lf 3391779) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103916265447603) (lf 119856968712216) (lf 103916265447603) (lf 103916265447603)) (lf 7315529805) (lf 15772442819)) (node (node (lf 10625473221738958618640) (lf 3244363) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 105016045559963) (lf 123159664394326) (lf 105016045559963) (lf 105016045559963)) (lf 14430150867) (lf 59930565173323))) (node (node (node (lf 1679533) (lf 130857723101360) (lf 1679533) (lf 1679533)) (node (lf 128104984289447) (lf 3408255) (lf 128104984289447) (lf 128104984289447)) (lf 5033746499) (lf 1558295504352788506)) (node (node (lf 117110136283283) (lf 3350935) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 15301640199) (lf 12819226795) (lf 12819226795)) (lf 44535120453641) (lf 140202699612367)) (node (node (lf 120407194820755) (lf 3457325) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819259559) (lf 15436415016) (lf 12819259559) (lf 12819259559)) (lf 5436465223) (lf 125909316706469)) (node (node (lf 2886000675) (lf 3490133) (lf 2886000675) (lf 2886000675)) (node (lf 68723570860077) (lf 128657893703776) (lf 68723570860077) (lf 68723570860077)) (lf 186922681532436) (lf 1062978719843958954)))) (node (node (node (node (lf 1597587) (lf 139104127639757) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 3391845) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971885) (lf 1540282755446259734)) (node (node (lf 1695919) (lf 16712007864) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 12483338298) (lf 129204227498147) (lf 129204227498147)) (lf 55530505183301) (lf 139103053766869)) (node (node (lf 10671546515) (lf 3293455) (lf 10671546515) (lf 10671546515)) (node (lf 3557187619) (lf 13422362641) (lf 3557187619) (lf 3557187619)) (lf 8560262142083443769480) (lf 123710025212065)) (node (node (lf 14832345237) (lf 3522875) (lf 14832345237) (lf 14832345237)) (node (lf 1515689) (lf 119859250413626) (lf 1515689) (lf 1515689)) (lf 1712209) (lf 1044962122311188646))) (node (node (node (lf 1122439) (lf 16040943823) (lf 1122439) (lf 1122439)) (node (lf 8412490009117514285188) (lf 3309935) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 17114325151) (lf 119311441764505)) (node (node (lf 1812127763) (lf 139104060407996) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 15704563818) (lf 7315365933) (lf 7315365933)) (lf 7822338331541218279556) (lf 53332690034775)) (node (node (lf 88520954929301) (lf 3490073) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339638579221) (lf 16643981329) (lf 31339638579221) (lf 31339638579221)) (lf 120410416439491) (lf 6778806339)) (node (node (lf 12819112095) (lf 3293509) (lf 12819112095) (lf 12819112095)) (node (lf 1531963) (lf 138551887888456) (lf 1531963) (lf 1531963)) (lf 8265082710607389065360) (lf 136904835899593))) (node (node (node (lf 368645) (lf 16040960209) (lf 368645) (lf 368645)) (node (lf 15503515811) (lf 3539321) (lf 15503515811) (lf 15503515811)) (lf 12416589985) (lf 136903761928345)) (node (node (lf 46732801122323) (lf 70927023841401) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449485359) (lf 12482723847) (lf 7449485359) (lf 7449485359)) (lf 118211393151171) (lf 123710025195735)) (node (node (lf 50031738740763) (lf 3309861) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916265447573) (lf 128653061865496) (lf 103916265447573) (lf 103916265447573)) (lf 13758980293) (lf 59930162520133)) (node (node (lf 123705863954585) (lf 3178833) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015911276699) (lf 136353804124246) (lf 105015911276699) (lf 105015911276699)) (lf 14698602707) (lf 58830516477995))) (node (node (node (lf 647185) (lf 811059) (lf 647185) (lf 647185)) (node (lf 128105521225897) (lf 3539327) (lf 128105521225897) (lf 128105521225897)) (lf 13356277955) (lf 122610379350171)) (node (node (lf 117110136348821) (lf 3514795) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 15704342535) (lf 16040583343) (lf 16040583343)) (lf 12101424440460528091144) (lf 9371954918371161194702)) (node (node (lf 981871590655615122) (lf 3211569) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 104465954128038) (lf 139649252048936) (lf 104465954128038) (lf 104465954128038)) (lf 6375989323) (lf 1062977070778040516)) (node (node (lf 11208532131) (lf 3424599) (lf 11208532131) (lf 11208532131)) (node (lf 11658617006051033448476) (lf 15436906596) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 121510599237781) (lf 59930565189709))))))
set_option maxRecDepth 524288 in
private def p2457882 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a645548d2f08762b2401480270e1a237c4718df3158a2ac409e81d104e51c366f78ac102162a645548d2f08762b24212805d151200a401380011502224c5298a5514b6297448188f911fa23fc53989f113a224fc466813d036e1c346fdc11303b237e64988a611295367e2bc8d9e9bef0eac6954df58756348a6f9c02d005224ec49f88f911fe27c452e889311be238c5628ab1083237cc2fb8aa49be72a2c01285d70c721aa430488c301fe370a6a3c02d005217da550c32b08060d92490c3ab1a8d1c360168029004e1af438686c30bee2ab455285df0c6218dc31d84c9154123de04688f7124137c61fa83cc9a07170c6814def8746360a6f6c5cb0d7e19ca6f5c8870fe537a60bd86929b37177c6cd4de793e229a45074de591fa288c3b64de3885e11926f0c47f09d1377e412807892db106445e4901920225b26eec81110e925a652c89689bb733d450e4dd99b7e22c26ebcd07194937563fd88ae9ba712ec3bf4d6f87220e3c54a8d6f15313746414887a9b9f209443d4dcd848e09b26e5c13d1b9324fc6e3c8ff14ba22526e2c42f07cd370e4148c3e9b8310ec6974dbf9852262a6decc2913e5360e6c1889e9aeb10bc6ba4dbb84b21e726dcc331088a0f9a6dbc6c9119936d66cc89669adf35bc6854db38b3221e26d8c6fb10ae2352550c4fd154136be26e879a9b5b29cc4818a53111d36ae67a8a0c9a2f235c68b88d89b530bec0504da791f628426d2c9f7116223fc5374c5798ae29ca6d1c6e911b134565458a831a29368647186cd0e2e367e2bd88c89b3b29a44c44d9b8dbe18c26ccca69143d365e09e8d9594ba364e50a893e9b231f1444e4d8f88fe18126c6c4b70c09362e47d8a56928729844a14d89919a161c4654d87811a059448c8d8594c625126c1c7ad1571345646b88d90dfa1bec68a4d8191920ba42154d7f805600a41a8898911f2295444988e31592235c4218ab8992333dc466427395162a0c21b84390142009420c8329072e11ac1b28383059607fc139823f04c6208c2da87a5192221c26bec6170b0a23226bdc8f91af3295444a4d7784ce2a526bac331070135ce01680291acd35c654a8d6f84b22ae26b6c6ed18e535ae3dc889c9ad312f403c4d678b8617ca6b2c329073a0e026b1c8fd12d53586441898714ea29126afc8d911ae1bb43778d149abb1bc42a186929ab710246acc33107cd355e25886049aab20bc03c4d538f6a35461dc889e9a9f210c46b4d4d89c618da6a5c39f1a55352635888b89a8f0c642304d459162350e52a8d4194d2299a69fccf5130d34f631e88a29a7718f44504d39873a2282660c02d0052330269bc7ad113934d62eb86329a6710d461c4d3191c61b0c4664d2f86520e5c1c04d2d887634ae18c84689a5300ac0138d27997609b2674cce912d5349637a86369a470c642354d1d8bb23472690c8f91a3f29544494d1d8d2a1a324c8c9011321346e1dc8cee9a33210c46a4d178dfa345642580a09a27208c43d4d11883601e2687c7c719b5343652a8a6913120d42685c32907320e0a684c8ff13ed341e2f98d059446290c4fa4d038be634061a88cff93ee33f650a898e99f729a44f84cf998ce263267bca5319eb29d45394cf386320a0a678cc71112933be18c828899db296c44c4ceb93a233a65218a5a99cf16d439a4ce588720e1a671c8cb19c329cc4818cdf94a6224a66ec3350666008a4b1ca5112c5336e1d1889e99b31ee444f49999206266266bc8231175335618e8cd3805600a41a84cd187462282667c4dd197d32ee65d896a999b1eec665c4bb0a41332640c88ba998f27fc52c8a78998b0ebc44f4cc389ba1e7a657c397195d33062e285f2997f175c31d8632997b274465dc8fd14b6225265cc823118532de5298894996b210c43c4cb3912a31be63789889963023448b88e912fa0c1a657c41908d532b6194839d070532ae20c88ba92e728f44b94ca9863a0fd41a64ca791be2242652c4a10ed5328e07b8608994312f4300836b082e327e20a8078993b17144414c7f8ac231fa64dc4710aa214b425389d314c226e264cc7830f0215b44138078992f1e0c3c0856d097d32262cc8c88992b21642cc80a099270aa43fc4c9185fe21140504c8f90761fe2646c8df1195322e39e87fd0fc128a653a8a2899130bfc0504c878eaa008a642c73d0fd1320e41488b899030a8c1f64c7f8ac622e263ec449088e028263dc5ef099231e6249849098ef20ac45d4c758e9e222a639c84911a931c650f8c6f94d22952617cc2f001d31b606c85f098d705ec3464c6989361d9a633c8fd1445319610f8b7298c712842f74c618c3617c462fcc5713f5317640987f098b71d444454c5991d6003a62bc90313dd310e007822118853156351807898a70cdc19c802298a31fcc3fc82d50ac601e2627c81f1175313648c8c4b80ca23b448648e791ce003a624c7570a8a1fda623c7570eb2008a622c00f188701944738a611215310653088e69043208448b4c3f905601e261ec82900f1208653089de903f208440f80789877150c37b868898730cac20183e6986f221c6104c3589ba18ba619c4a1176930c629f8490985f02344758a63123130b648c808c985722b4614c8fb14d5309e5228a7514a5309624284810fe1308e129879e984309643cf4c1f81fa182a60ec031019206440be808f00f1) (ReplayFast.packedGroup 6 0x2c4056828104b22ce2735c0b1015e087c58c84191cd53ab61cb846a9cff39fc5a24ea79d4e2c54762821f1d593b3624f87669d97125c26585009d9317344734ec59d4e2c5410f8b1904263af47538b1514ce2cf41f78ec5168a3b1e3fe88b29d8b087c7504ec386520da2760c8d310ed3aae7538b15043e2ca47568eaa9d7f1fec4614eb78ffa22ba756c39716313aae7538b151d562d0410f8b1914ce287c1098b3d0e7a3adc5a287fd1d5a18e459888e5115e0fbc75ec32906c93ab675c8ead07de22ca75cc6490c7e2c847438b249d6f3a9c58a821f163227c41098eb71622192431f8b21164a128475c80d90bed3aee2e385c918893ae620c836c9d6f3a9c58a821f1632084c75b841906da17fc45e4eb78252087c58c821308323ab2758c73d0ffe128c3b34ead80ce2a3c1b2836d065e040a755cea7162a087c58c8217043a291c50f89f104262cf439e8ead073a3aac594864b0c7a2c4459287670ffe17dc2f785c71d613aae59e8eb7164a2cf439e87670ff61ff45a288b90d3e17fc59683690b963aaa75bc73d0b863aac2f98eb581b20da2756cea7162a085c10e89f11d522ca47568b210ca6197c5928b110946126c2e18eb10be13ace1ce83689d632b3c54580a301ba038c6224ead9d521d942498ea7162a087c58c8a67148e084c2508b25075e2ca43ae8093011e01ac03480671d6217042e58ead165a20c434f88bd0c1a103c1ac80f702fa1a442a4848f11153ac632b8b3d0e7a02440478ad11d560da42fc80f7024e0e0c44f888b0f5a082c1314eaf8f5a32d2756c5cb165a3ab45a2869f11713ab605880af1cfa22ca755c31b11053aa6323863d164212845924e7b90661e6a62cc0b3016239ea475ca6311d523b6476849b18b13136626808c9d4f084c752cb39016202b43d8825905093a8e3f487e30aa614b2750c41916313a7e05880af1cdd3a76070834e9acf03946b34e9b8876235a65ac0b3016232d274cc84310ed3a5e35e868c9d2b242c0324e938d7a1cd2748c38f112530ae6158a569d1f10d42334e8d8b863a2e07285f09d131edc1c88b149d0f12843b34e8594aa223a741cd070ecd239e47488e69d0310941f784669cff02c4057888f112a237c1c48e709cfb0fbc2354e779cee297273dc7fb10f539e60588e369cef34242f84e7594d639ce47d8a57112539c65a48e6f887611a2736c0e5069d39ae44a838908d539a668285ee9abb177c6ae4e67811a20e448f8a0b147d399614782930ce619c40ae81610a56149c6224e6399f21da24e9ca6113a53986240855f0989397e0ff837506d139762ec868c9a93396c68888291a91396e45e88bb0d66370a72cc73d181620ec6084dcf8b76373a72bc39f1cab09641444d11883a3442729c5690aca1dfa728c5df0bae1ae2727c84704ba1e72726c39f06fd391e7238e4b8d5a20b445c4e479aaa391a724c1e70d5e1cca723c8b911761abc6884d2189ca3482722c56f00f21abc4184e438ad612fa720c5e109c61e6c31b8847108a04940504e3f8ad6131271ec84710f138ee05780b316522cc432187369c730104022863715d938de034806b016620c443d4e319c5a20b44178e309c6b1d243c14e339c5a20ac4148e3198aa01e4717c41d117938b645c88bb08363152715c38b1c53012409e4e2797c618f45e94e258bbe1a4c3448637019e1a940be4e23837a07242334c558d4a3152710c43b11b1387e1db81e902ad387632d87369c3710641b34e1989b61e6a69ac63f1a69385e42188709c2b1b9c3974e138f5e1e724b5c26d12d623f46764e118f6221ea707ccc1154930fe0cd856f187d383618c84629c1731c44474e098b7a147a703c87b05e621c2702c23506260a2a701c2510705380644483809bff362c44749d1948627426fec6e709b218d2690c8450f35262669089889bf71fec3bf4df3848e1e8a6f7c25f0705379667d8a549b070b4403c43b5876a22826bfcd73155135de12383829ae3240c4fd86169adf0e2444f4d5f88760e02694ccf514c930f6560800115220eec6c14a89907a2352541cd3f119127fe4818a731b6d26b652c89fe9347317c30b493f94ea27ea000c10b1bde2b046b780008e1b0234215891d147a26b202ec2390f7a1e02000c0011bde2b04087810b15162a0c02e8ac908761c346af8ab08e1b10ec6978a991afe0c6c386838080bf0c0c233405d80be0174544802b0052009c49f88e311be2ac45628c3d153234a45528d7313e227dc47c88ff1276263c09e835519aa0764200894d14c6268a694cac51ae22ac249fc02b0052009c4498a5514ba23e447f8989127e04f46bb8d29153135de4498a5b11fa25ac529890314e60174544802b004e2a041948d2f072e10941c188cd119636dc12386db03b2252c4748917011a2ae416f82591aed35c661e8a99005a00ac01486a9117a22e41f787fb1046204c1aa8ab5157a263439e8de4987b2a2c0128c3d0d5a1abc03c8d159056107c45d4c3d9516009445e88b90842107c61e48bf8e96222a139c8130d3222fa000caa900022b2421d8d148003042c6f78ac104e60e3c02e8a890052009c0008a811ae223e449d8a55027a224c0d488e31bf535c60158029131234a666a8351153a0c6c6ba842f0e1b0e7c1c38a95048e34a2139cdef1582042c54c8329072e0e0c13983911ae109ce6f78ac10216)) (q (ReplayFast.packedGroup 6 0x3184380867d164a2ca476087891ce20ccc5a088870d7a2b44547833500463c4c2e18a5314aa240c47c89fb13e231ec30b4f1590461e023c4cec10f122ce2788c01d003e1d6a3c4c88b196a1e2474d4f0d93fa29a45234c8795a22a3c3a98c8698c31c6c6304eff865239fe3a4888a98c33c345928b2919a22d046308eff16223c4473f8f139e0a225273fc093011e1c2434c8e7e9e2302c40578a5511f227c45338ef301ca2c641cb8dc108d62d241f78419168a3c3e46f88b09e1b2c945948cd116823184049808f0e0e3bfc5888f05112a295447c89f11e133bcc0728dc116313c1605880af071239ba781c8b708cd3bfe05780ad02ae05441c480d91dfb3bcc6bdcd7b13e1369e6d38a5691ff0d444c788ff13ee3bca4d1c9a31de53a2610f835498c3042c5928b290b861af405780ad1d122c646308b410c363bf44fd80d901ca240c5888a531e0a0562630cb250d7a3a2458c810b1652170c77f8b1101ca318277fc0af015a019c54781150752041c0ac4e899dfe3a2469c8b409d13042c59485c30c3627ec48189ef14a617bc2498f03065e007c08a8b111e0a3a2459084a1166a0da411c8b151e0f0e4444a4e89816602b40498ad10a4214642778e8911293c161c488949e0702bc056808f15a23c140934eff82162ca406c8efd8b863182760cb251652170c35e80af015a024c047806b00ce19ec35c87090d6a3bf438d8ec11dfe042c7848f030736056406c8c609e072c942e180af015a3c0c78381589e1724fc5294eff964a3bfc1c480af015a3c2c588815101b23c0c77983b513e235ec5a04f0b964a222477f8f0b1de603640728b1906d622ec0348a8f0732208c11f4f0b9dfe3c2c05880af08cd3c2e4f7890313f61af44698885164a170c30b84c906e61e8c59c4eff816202bc2354ec18cf63c3403580670d6a1c6c35c808f01261c2477e8889164a2ca435e80b1015e22dc7608eff16223c2423488d707de02445688f0b16320e1c1cc884304c53c2e0728ef319fe3c2a786c08f00ce03540bf4f0b812201a41c4834f063a2c741f682ad109a2ce2784c08f15a203440934eff964a2ca42e180af015a3bfc781815102b2042c783c38907522d0430d8dc79b8e280277fcb29015e02b477f8f058736056277fc5c3015e02b406c8efe9d8302cc0588ec09dff3bcc1af89ef02ae240c0858efe9e07019c54780cd020d3c064818eff93f6186a77ec021003a19ec03580670d6a1ba42f44efb816602c441e881310ed3be665a8b389def10940858d649de320cc43a4edf87de0d3276dc5c30bdd3ae605980b11dae21ea738c3a31dae227a2ffc3a70705042675e8b3d0e7a03640848b110bfe2c94738864b0cbe3ae2738cb3d1d7a042458885ff164a036439e8e711662191432d8eb996522c842e184a11bad39c65a08b3d1d7a042458885ff164a052c39e8e71165219245908ca5143e23e452a8eb89ce32d040848b11029602c40578edb11c639c276dcb3d1d7a042458885ff01b22c9471bc88f14aa23e44f88ef28bff036471b8b4502961cf432b86510bfe2d045988eb914aa23e450f87691da31fec45c4ec7906621da75cc88f11c63a7c5a44e378e7a1ff471b8b250cae19445a08b3111ca3aba71bce3716823ae459886450cb62ca459085c31db93ae647288ad14d623ec4f98a211de63ae45944e379db6197c5948ed11641042675e875d1d8e3b7c0848ef11c6e2d0277ac3b3113d3bce2e185f09db718f47548edb164938de05880af08d6226c71b4ef1967a1cf405880af0ed211ac50f83891af53bbe05880ad07123952772c73d1d5f382c3b448fd98e21da2084c75d02523b1c47e8eaf00ce2a3c45e85ff0212040c00e801f019a0cbc772888a984f220c61388949dcb1d6c65a88430f5e235438d866a9d5f019c54788bd0bfe0424081801d003e0334197888b1d5e1d6a47ecb3d1d7a3b7c39e8ec711fa3b9477388bc9ddb097c3d14eeb84be1e7a773c06b00ce3b9a772cb3d0e7a3af40948ec71dbe23f406c8093011e01ac0338a8f117a17fc5928103003e033406485490d261c1c7728b411d523b6a772cb311692238c77248fd91fa2cb4774c699117923f605980af0126023c33688fd0bfe18e4384873491fb036459285c50be223f44fa4ee78bfe1ad2772ce0b1dbe3af459e8ee38e7a1da2770c5490d253b7e76387fb167a1ff445d8b449d8f2cf476f87fd168a10647638b4107de036475e8b19071e32cc1aa4edf9d8e2d041f780d91d7a2cf439e8edf16320e3c731835491fb23f451187689dbf0fbc59e873d0ed2288447d8a6b083222cc5a24edd9d0e12846834edb8eda3b5651188fd13ea17da763c3ef02521d7405980b100ce2a3c7638ed50ff621ec45c87ad0bfe04240818359003a007c0668ed98eb6222a76aced51daf1eb459c4ed59d7a2cf439e8769144623f44c6889f07de03641c4835f06aa2c62763cebd167a1cf45a287fd1d8e29ac47d8a210ed13b4e36488c89da3170c2508d070ed93af67358b411d7a0ee41d78b15043e2c6275ece6b1682227c1098e6b16823af458a821f16321d7405880af00d601a42358469083220c43d680b30162024c04888770876216a75ec0b1015a1f1c1454c2998522882753c39d1d7939ae75388f914aa39aa752c0b1015a09641404e6b842639fc7358ea516293b3e2048b1c9d8b) (ReplayFast.packedGroup 6 0x47409188970d3e1a6444685df0f1218bc3358b39190e1ebc3cf837b11153dce5478ad10046337463a4ee1803e033c7704f718fde0fb27b7c08f00ce3d8266eca8f15a233727b6c08f00ce0cc47b0c33502f93d7e194888a9e070edc2304ed594d23d7a44bc789016602bc033806b112e3b5439b86b49dab3b545a08f610d522cc45968789167234645a488e30d863c0a7b5c21f06a13c0e4478a5714b23c0a78dc0b3016202440498eab1e3621ea76ac8971da93cde05880af1e6d3da60a88b109ecf02cc05887fb0ffa21d441d8b3c9ecb094c3ce4f618f12225c033806b1ec13d8e1f78d449ec302cc05787370d6d3d7e53388ac9ebb20443f84f5b87120562665c0b3015a332a7acc4c90c2d3d5e0ac8b109eab223c7a9cde50bdd3d46197888a9e8f1eec6e94f418d86238c773cdad119133f62eb862e91d3208c6554897965a1e24033806b112e1c2c4748b291c7618e4320864516822c9435c8b211622171450f8ee71e822cd24fbc9f719fa0d3a7a0c5c51e813d0e24985ee9e83287c41188bb1e2e3a82798c823016602c443b4ee7894235ec2f748e991d23d2a2f4c01d004217a263dc7bb10f5246e48d808c91d32cb447486d31e8d2516615888e91f3350c44748e9912e2cb42e58acf01463cfc5a488e918f6224c52a8a5714a629a452c8a7513e228145238a7913f619c433988c9119a185c30d82e90b0a06d423b80bf011a2464531894513aa3b9c59286a911f22d12773cef30bde06142a881630a5e0f243ed888298f7237c5a286a9164a3b9c32d8b111e2e31ea773cb251642225452a8a6913e217bc24984a1166a2ce43a488231cd71e943bf48e99e7e2d2405980b1015e0e24474846b116e106443d8b19071a2c543d88b38943f0e3c63d48e987122d1446f8f30912f2cb43c480af015a019c0358b310d6a1adc7738f431e82053c1c48897169223a446a48978cae2d0431f8b290caa2c842e586bf1672238c05980b11ea21e9444b8b3514aa295c5298a6914b229d450f8a1114f227ec38788c90c2e13cc41988770ff6204c735876e9ea302cc05888791e9f20cc7a6cce111913d067a08f4b9ce22d027a4c7ad19b53d067a08f479e7e2d227a0cb1116621b0c7a04f0391c602cc05880af1e053d0e0858f3f16923d0c3618acf014604a431f865716522d042e588e30c3627f44fd8a0114d229d450a8a05141a29f433987130e1e36dc4648183034e367c1748f45811a247451e895103ad3d0e79f8b490d86042c05980b1015e2c447a18b290b96186c4fd8a0114ea28545298a7d1e8a2d041d1846908d6109445b8ec711a13cde2128f369e8b02c405788e31b6e3a442128b1908320e5c2304f438c7a2d245a08b111e833d0463dcc7b16313d0647180b3016202bc7488a5714b23c0e53c88c9119a20cc2128f0310ed36ae6d587129e7f1e247104eef87223bbc58a4a13942a284a79ec5d7186922d66a188b487c722242a28c4907c61a4a79dc7fb0f013cde1d184689e6b0fbc4584a7387ea22c23c4c7891e6e29cc79a4e9f888a235a539cb45016202bc21d846908ce0e241d183ef1682240e6a288928f133cdc5a28f3514e62ca43c486bd016202bc03480671ce22d044728b310d2a2cb42e58e9f1e76240c4fd8a030ce6056c21d84670c36042c79e839708453cf604880690662235c1f6883d070e081c1564f3b871232da79cc7af16713cde53987890126023c34f86a90e0131060078c4112953cd653987890126023c38386950e1123e605980b111f22242799c32b07cd3cb61f784609e4703f40ac4a7391f62d247918b451e5a2d0446f8a73111d3cc605880af08d211ac21283ef119a34a669488b09e5f22b469488c894e723ec7918b451e5a2d045a488df0d7a02cc05888f994a6295448188f914e6299c46488ad10661fec43b4f2d8f123cae31e8cd09e5310bc58e4f279a82283a791c7890126023c34f86a90e093b066d3888e9a270cc41f24c6181b23182657c11d1a693186249860a98b33c4444548fb9d3623a64218b388f1301ac033878911d21ba437986b491d331843c48b250d7a32bc59888e9102602cc058887710762ce21dac64b076923a659e88e9169202cc05888e3168223ec44f889d10f60ee432387fb10462c545908ec1166923ee05980b1015e024c04887c50f8e1eb43dc8b21162a216c59a88770ff622dc760846a91d32d245678a8b0146316446488cd10660ba441a8b391a262d044478a5514ae23e447d89f1143e284438981ab011a245c474890b1d561e943d78b3516421cf475884a1194a3a1c2fb82bd03120192755c0b3016221e2689c0b301621eb443c4c59816602c45398a77120623e450e8a53111e2d0462c8b350f72344a62cc7cf016602c404980910e7a31643e287ad1642216c2508f2310ed316639e87cf0c22316444e8eab1d521db2792c83311913c8e3fd87669e43191c4514f1f81ca0d42657c71b195e3c765a08ed59a6e2ce2760c4a1075e0eec58c8b11043e039476a876e995f1e2436f8b2d164a171438d8ec1195e2c6278dc81310b532be6578f1b1e2e2c4278dc0af015a3c6608e83a102ad3c5e0728e77112932be05780ad07120e3c6574f138ea21fc2760cc7b18c132be588811d02ad31ee05880af195d31863c4806b00ce1aec36f86b88f13024c047878918c21c1a3c4c08f0126))) (q (q (ReplayFast.packedGroup 6 0x24660c78464921b401c41a808d1232298c48688ad100a200c0325015895e1242809c1c707cd40462e58bc2a01f16ec39a4c3f917630fc45e500d902a205c03c4917922e0232805c2c90559402627b861ea00f0ff445850058d9e2332801c0e107fa0d3a489c0651416244a800c6d31fff172c30b4ffd90fa1d9a7fdc72d10f53fe60e084689fef35044fe4ff583ce119a475c8eb001d26fe50589be9bd737ac1f249bd94a226f27f9c3ef07c926ee53189ba9fe3102445d4fef8402090a7f6c04f029d0826104820707c93fae264879a9fd3013c32f81569fcf0b141f24fe585ea0fb2410c5a7104202327f1c2a907c93f8635e88c89fbf0fbc109834c9fbb1bcc46e4fdb8376063c0f54fd986321ef44394fd78f82227a7eac3ef115d3f4e13b84689fa3137c3174fcf8a8212427e6c5cb17893f2e1cf833106fe09645e54fc98b7a21e27e3c4b90efd295e52b8a5914f223227e2c24702160e127e1c3ed07ca064c6284ddf904e377a62cc0d518b1270e53089c29f831da43b7873f09493efe12c837e9f7b097c1c34fbb8bb21a7c45e8e5d1f731a2416a819318fe01e27dbc74909b61e7a7dac8931e16187a7d9ca6b14223c6c4584eeb8eaa3baa7d8c4e70b16166443a4faf888632227d6c6b30d6201e27d5c6ad0d5e01e2363c6c70e2e15dc30b4fa986d20d940ce81029f4f10e408c8380992f325c311c0350f0515a62b485be86e70dcc3118041008632b456e4d178f8e3bd2311cf9d1ce2345c2258622948f291c4414f8d89422eca311ce711f3a188a71cc22d0f010dce7ce8e710c220dcc37985df11b2235471c884b0c47113405043738c460dcc7c688bb10462ffa311cf9d1ce2210c68c8d370f5a235c37e86230f4236a60218da89f43212c7cfc44711ad3e7637d8c7298fb0c3c425887886e73e7431e8f951f1a22ec40987fb1ce231f44218d190f5a235c311889f06e61e8263ecf7f1f4a3e8446c8c7318fa10fc7cf4fa590963e8e22588d69f431bf437d8f7f18fa3e7e0508ae515e2288c5744f9d9f1a22ec7388d37113a217446a88d70df61bf42258f929f3700c401a860a9f332e6c5cc8b9f1f2f17146314f958c8e36427c6cf8d109621244218e711c421bf47c9cafd01413e4610f84a11a093e3e3dc878698fb0c6c18e8c7c9f1b39c446b88d50df61bf47c64c9d8bae18f43044a238942288c64e4f8d887a106c20e844f01422a1c6e1807911723e2e2b388769f0b102445e4c7d9f0a31f402080431e7d31f60508c7d1f153e165708f849f171bf446c4f89960a02827c3c1c90c6d3e160508f838dfa3e0622688d8891b1a34347848d0a913dfe39e8c089efb064c348491794c2245a511ca4b1486288c3b34f6789021522786c031033a370a533c8831e1a185a51cc031006a1832485cb391efa2ce44e38b451ce22d0459a837b112e237c4858b310d2a2c942e1888f1eaa29542508a691642299c45689fb8f5e3d9a485c9c7168a39c45a088df166a0dec0518a8b0d92223c52a8a5714d229645338a1114f222c4456870f0e263b4c6db818b057e1ff44038d9f05d2019441c890b13e3298451c49c7966a1e247388b41112e1a645988b3913e20dec34f8b250b86184405980ad1eaa271c24984a10cca2c843d7852093e3238c68c8b48938f2ce41bd88970d3e2c942e18e710d322cc45a0888f1eaa295452b8a530942126c5348a5914ea27c450889fb0be2271c3648f7d9efa2d227b6c4c91ed9271e0948acf0146185c30d870f0e2615dc0d48189099e271c528894f03ad3df63c48d189ef30234088891d147a24da7b9c31d069934162f78d050ed53db6085861c9e7f11141c34f1d8ffa22b2770c7fb11593aa619883869c7720ec3cd4ddd816602c441d8ddc9c4b36f42f749f394b227ca66ec84d11a9314e30a8502988f0cc44454a2194b228821bdc8970f122ca42ef8cdd1682314c31b8c4711160dec59c87ad0f3d311e594878919ba2d0444b85df18a618dc78e864b162238ec34f8b25011e019c547809300d61cec4438c471dc23cfc081874d091e2cd47548e24988f1e2444b8b290bbe314c31b8a8f15a2048c6234f3f8bbe18dc443873b0c962c44592808f00ce2a3c049806b1dc215240818e251ee62cd4754cea91d7a1dac5118a4313ea17dc0728b19073a103c1b34c53965233745a08f1d0c8e38ec56880931e7e122c6294f3f912e2ca42ef878911163db45948e3b19ba2d0478e864715a2024c2438c5398a613a278eccdd1e3924f652c893c9c7733745a087891e7e1c2c71d4f3f965233745a0806700d63cac35d4e7d8f72228a4e7ca59139d337679f8b4919ba2d1446f8e7d111d3cf631d8f3c9cfb3de41c48f3f16922d1446f80b1015e29545348a671cfa22c27bdc7b116293de679f8b49168a237c05980b1015e224c7bbca5514ae29a452c8a6714f222b445887fb07de21dc4198c8d084a119a7bace7511593dbe05980b10ff621dc43d883b0f4a2cf43fe8b349e37062c3894eab81ee0d9a629c8970bbe1e240488069151e2b44049806b09c63aac4458c531ede1a4c2a4881310761fcc10682aa99bb225c59485df0f123dd431b86311e36138c66e888b1d571e2c3ca8eaa9e373cfc44b85df0f122b440498f1b0a1a13a4245848711163db67b686929eeb2ca40918f751672225c2ef8c8709c633744454f759652) (ReplayFast.packedGroup 6 0x4ac616892b01d141c64498a5319ea2334213842911922974509893f14aa27a418e907115ee2ccc5f98bd917ce172c30b89eb0ce21614387847b0fb6153c61689d50a5d41c64498a551b3a0c745298a5d142624fc52d8d63043e0d341f7846508c607441818269048e0e140859071178a2f0c839c5cb0c3541c63898be517ae171430d506f878a19ca835d06b20da2f943698bd6a0db1b0c3648bd4a0d72ff45f186bf17e141a614d87f4a0cf182c23f8632a0cb1bec37e801aa0c716342cb851e9f870aa47e1506181fe105c1b3505f87220124138505d838207aa82dcddf00f212f43c2505985f20bf4108505784ba1e8a82ac2a9201a1fca829d00d0fe1414604f85930ff22964155504f8f5e1e6a826c5970b261242825c07100da1adc51c5049808a010431950478b2e13ba820d041208b30543fe8c06a087071c0be5041982a3904603503f8126023c383410982122cd281ecf7f1fdf1ff43b34ed394362824720c73d0ecd356e04d87048c4700cc3114b0d806600c41b44b098eb21c0e196888a8dff1c0c04e86fe960b026404a87069603176c3ab888a95fb072c0934af9896e146257ac7530f352bc61b3836d065a08fa576c0ad00a92ba6305819f0c092b9619785dd111529d63c4869d14e92b86091838095bb0b0c3f94a69803a0cbc5344ad98082010c1c24ad580ea05f2568c04500861e8a547c78514a308045284a87843e32a253ac67d0d42296403c4a6981ee298e1b4836705a208fa530c6530f66228a52cc7f105921fe2528c2c50479293e3a98e40949b238476940239556008a523caa7148d29165638a4494872acc5214a3d958628f2518cacb1461286e55f8a1a94332a8c50c4a179536285a50aca931429282e55d8a0a94132adc5044a05952e2812501ca9f140528065578a00949710bc6ad40a1951e02824d8ca8f136100fe017803e949300cc7f74055805e0152028c02f00a1014e0178052809b0294026404b814a012a026c0370099012e01b804a81432a1c050401b8036028200cc0190141005e00b80a080472bb40114a4795d2008a522cb090045290e57a8022947b2c140114a31961a008a50dcb01004528665728022942f2b740114a1595aa008a505cafd0045282657c8022940b2b640114a0395c2008a500caf1004526c65688022812f025c0114095812a008a022c0450045010e0218022807f00fc01140998132008a020c041004501964d88064801f26c4007408d94160232479ca0b11e5254e5058952922328f448848f5947a23d2478ca3d11e1276651e89d892f329444bc495594a22552477ca5111dd2576528895c926b294449a492d94a224b2484ca5112111d1e531874692b3298c4ac49ed94c628c24eaca6313a925c653189709257298c495495794c2255a4d4ca61135125be530896e9263298449849b594b226d223eca5908f927ae5348a46924729a449140c594d203124f4ca691409266e534899a930b29d44c2491f94ea247a48aca75122926ce53a8a02858326cc160491d936624724cfc9b3133d25064d98940924f285449349e7942a28224eeca151401156e521855a85d7290c1754925948624920feca4303f9220e5278882936f293444149b59492220a4c2ca45110525ee52588828e8f285c3a3497994321d1a4bbca1b0e8d17564f685d492b327a42ea495793ce17524aac9eb0ba9156e4ee855a88fb26d423e4927936e11f2193c985064d0bae4bd82ea858325e4160492592ee0b020fec95903f9248e4ab81fc923f25540fe40c5924a031248ec9270189245649180c4811b247c0464911923a0232032c91500c9243e487806491eb2444032400f91ea003a479c8f3001d23c6478800e91df23bc0074c938eb2324a81dc73d1445328601a8ca09c83006c7204fb791262fe261fc0af187d3ec60228fb098b3034c62c4f17871e3c5a72fc3331cbd3ebe0228fae9aa31ea47db47c18f8235427dec3331f793fa61de8fe89f4f0e847d34e4f8eaa393a64ac04519290c1e0548306991f1d4464741d7814e075a0ecc0a703b103ae01480ea844f00ac11342238056088a112c02b0449044e01c8112822300e4088424b8076092a126c03b0499134601e84d0899f00f426744a7805a129a64dc02d1935129601684a4895300b4254404d804e0132025c027009516a605585a88b4f02ac2d345ab815616aa074c02901d13c863df8f209fdf0b147f75039875e2a822b4c0b30ad137763d28ddc9bc301146f04e43806a390a71fc0351c7d13be02284ee89cf011427344eb808a13aa276c04509d913a602284e8898700d42614055807e01522dfc0b30b7d04060188100820b00c408241038062040a083c031020d014601f805080a700fc02941eb815e07aa644c0451911049e0208126897f00d425f424580660912131c04304c5131601a84c4898300d426044c7806a131a121c033048508fe019823e848300cc120423d806608f27edc0af1fb53d9e2af8f669cc300d4730503786623efa7e5c42f1f9540d60278156a067150c34450318a861fda817c4e50f4540b639a872f03d2199a815c813117540a62a187f0a04f078c23550258b36163443c502390e6163c43d5021809e147a517ca43145d22d645a8892a03f066c35a501d9cea3ada80dc04f02b1406611b828aa02f3384769498b94b2262a515ca691455)) (q (ReplayFast.packedGroup 6 0x2e845cf85c516362b7c4fe8a0f14ee185c30d870f0e262334464857703520ba447b891113ca25240c18673140e27cc7cc85ef09e2128c2d34183835202fc0c18162924b05740af89fd141e1c3c38981d10a9e15d40eb8df91296253430c846508d2274c48b8c4b08ee0fbc181852f052220044924d6f8752227a097d06b025e2e5c5c28b8d15322b6c58b8b89170e17146b78cfb13d217bc33986710942126c0af8161214a185c4ee8a7d119a232421383c90b0230b44f5874111d5429684f89eb0646427284fc741213935be5c28b8b170e171458b8adb213d04be18e906b025e2f4c5e48b6d17862f4410f8bc50b962b9c5918aa51ade36644f489eb0e7e1d0439e86730ce2057c0b088eb11de275c84a861713ba29f446688c9084e160461650958afa4274297849f0aa61dba80fc8b9117a107440f4d6f978a172c5538b25203d04be18e906b1ade2dd457b8b3317e6301c5ec8be70b9604bc67d89e913d617bc77986730ce211d407280df02be15448528617212a42a62be90a7894e26e44e184cea14b277449f8a7d141a2334851c4272109425630b861b0afa13cc3878a0d19ea2334837c4271ef104be2e58b3315ee259c4fe8a0f14ee186c38988cd021607440d48427210a0e8c234838b025e0e14181824704dd35be18e906b212a17148378b7f16262a5456b90a319f627ac2f784a10ec62ddc5b590930f6635ba851cb7316de2b5c58985c5213f27f45078a770c361c4c466810b03a206a42139085074604a4234889f11420e141c0866305de1ecc845c33304c541be10f85c520d62234837888317f62acc598908b203f27f430b861b0992042c1d18381110e2224199833515b2423468888bd203e1192846cc7f092215b42b588b8a1172cbc5588af3063a33ec6ce89eb0e7e1d045fa908b0712227c3d98c631769422e18e835121163dca441c5c5063a427c4fe8a0f0c2e186c38787130aee30f40d48883071637e43398a0713e642844da4df9835205740b081d71bf20442441c0ab0aee00f410f85c511061cfc3a090a113de27e44d989910ce619c47b9815d02c2153c84650a18e821cfc01e85ef1de6128406f909a910702ac10f85c5063a26d44db8883140e34244c886730ce23bcc7b9815d0a9e03941f881d711ea254284fc5c5063a33ec4f489eb198217bc77986730ce21cfc3a0873d0942128c07380e501be057c84e8617127e283438787130aea27660eb852f13b2254284ec03d0afa426e267800f139141be10f85c515562f8c5f08b29164e2bac5eb9099141e29dc4668429084e0e8c842838b20dd42665758b27155233ec84985ef071212845ed8bb10f66227a84ad06b17e22f945b88bef17aa42541c49097913e1eb45f450958b86087c5968aaf16562bbc556909312ce27f45078a770c2e186c46688c9021610a42138585074623dc1c289e5048e09a4136830308d2118c0e88d110e2e153427b85a6a1270c7467d8d9d13d60d447b9873f0e82422e07380df07e2421e4738e952103128c2f7507591de275a838c8d920d6423c8388bcf15822fe45bd8b0318062fb45d48c1717be2e4c2e2831d20ea29e453b8a7d13e626d44f48a1321163bca83acba9063a087c59f8b0316822b0c560908707120e845b088ff81ca23fa838d08f20d641c45d08b9b15be2c6c5c08b9f173a17144478f4114aa294c52e8cfb13d224fc67a8a131de619cc338861b119a1c3c07380df210141c6847906b20e20e241d0889314aa294c52e8cfb1b3a27a449f8cf5142623344648429084e41d418e8cd521262dcc5ba8b6d16262b5c5b78b710b9641ea849c8c91b3a33ec8498bc916462b9c5e28bc316a6087c2e5861706a227ac2c280db20ef1cfc83b5093a12203941a8821f1de62f62848cad3161e2d648428b56a11f41ac60c8c0715922c2c5a38b7f175a2f8c5e98bf1172e087c2e5888f071a0c7452a8f5519f636744f489eb0946126c2f8834d0ce61d0405c8185211b0fc46225071a0e22f3c5608ac316822fe45bd8b03167e300c5f68ba9182e2f7c5c985c5063a421c53c8a7714fa27cc4da89e9142617c4845c73f0e8219cc38980b9030a0394473815f2113252c0eb5087863a171410f88cd119210a4213906f071642145088a0f13e626b44da89e90be2185c39f87410ce602e42c28c2ea10b171438787131b3e24444a881d70306062433985f1210727cc503506f919a420c5088a0f131627a48378f72a10723342138429063a1c3c3898d9f03a230b423289d507de34447b9854d130e26cc4c286710e7e1cf42974d3f9a7e2332838d07117422e6c56f8b1b173e2e742e2888f1e8229545298a5d19f627a449f8cf5142617c433986710c3623343878713031202e4840c1af02c615d4174907f9b0a30b2838d07120f22dcc5ba8b6d16ce2dbc5b8831d0b9636b483ecad7152a2c4c4668429084e223c83dca5514ba33ec4f489eb142617c433986710e7e1d0438780b90aea30ba83cc38d170a2e2c5c485c5111e3d0452a8a5314ba33ec4f4893f19ea284c33988cd02be109c83a5071912629545298a5d19f636744f4893f19ea284c46688c90852109c83a831d19aa41c45ba8b6d16262b5c5b78b710b96185c338861b13d616142f785f108e202dc83bc741185d41d65c28b8b15b62c5c5c48b870b8a185c2f887130ce6186c2c281890172) (q (ReplayFast.packedGroup 6 0x185c30d88cd1192161423c81b5084e246c85d8183042a300484bc8ef0fb642e2175c6ff077e04bc83582eb212e2fbc5fd8b95182e2f845be8c1b0b96436c10f90d6a12f41ac84b8bdf15562f8c5b78aa916522c9c5758b87071a436c10f831d14aa294c6cc8d9d19ea060c1a688cd11922f741f983f10852109c39e883521671da461687ff1895425e8359097172e2e2c54c8adb162e2e4c5c485cb21a2223c7a08a5514a627a44f5893f19ea0c8c19286170c3623342c281b5084e0f2448d867908ee23ba84bd06b063a425c85990cb17e22ab45778b2b155e2dc45968bed043e0e3486d8a5514a6060c6cc8d9d19ea2fac3b4834d21c7233446488350ffe20041f990e18852437e2138c4ca1970c742e5898514a6432c60c90db16fd432e18e85cb130a294c865888f16f543764438380a197087c18e85cb13d629dc46689b713ce27744c28987141a432c53350db871a224a859d09720d61cf485a90b3155e2cb486cc18317d542ce39e90b3212b2c5454b909493ff27fc52950d794aa294c52e8d9d13d224fc67a8a130c2e186c85d88cca1671cf4866838d112633dc85950cd95862d040c18c10a1672334212821f0e7a21f418e90d7216636744f490cd030602bc0588b4108ce0e3476f50cd919a2b0c1c6889314a6433452e50b3919a10a4464873d10fa27f450786172156161485950d7919a30441c6889314aa294c52e8d9d13d2433649f8a130c2e432e85d861aa12f0c745598b3116e62f945fc85cb071a224c0c18a5517ee30f639e89ea85d741ac1758c3ca0eb0b6c4bf8306987b0e8c8608bda85d70bac4924a7b81d623c449749258746425a175c5cb111a4294492842505d62e545be8c1b063a087c86542eb884a172c61e8b9716ce36dc8688a7914ee29ec53e89ad136a27a450986170c360c6c19183250ce21c3c339854f02ba042c58b8adb16322a6454d81830746431c5c888a107062d343298247021e2e0c26584cd11de246c4878305106e0a441754c3d884a172c446831d20ea26144db89eb12f6299c50e8a0d130e27744f38a77007a42ac30d88cd187a2b2c5a48b7f043e42d48668fad0ce21c4c3398e65056214a423b8527035205740b08c4b121e23bc616824903f9433610f90c716ca0e2c7b983ef11861fec3b45075a19a1cf485a821f084a223483a8db6924b2494869c3a321a6227a86ac10b0701434e3d68b8ea1a32c6454d873d03062e42867c161188924964928b7d162a2a5c6a450cd952e2c5439e909583062de2492c31d0b96223410f8925212a306c865cdb714f241d44da5095863a172c4469095130a26dc4f589b514ce28344ee89e714ee267401e90ab0e26186c46681d1187a42d473283cb07de43261d18464a12b087c446873d20ea233485a50758e7a1d0439f85cb14f229dc51089ad13d2185c30d86730ce200f461e816120ea4252863c6571f1942de5af8b111526060a492c31d0b96223485b8985136e27ac4bd8a67141a261c4ee89e7007a186c61e90ab043e0c742e586730ce21c4c1e283531ee604ac1c48924a18b24b448750bb836a42ac01e84271192161448889510ce61c4c0ae90baa16f42dc861cf49181943063d6889ea17f0c0c0e88468a16f1d0439f821f063a172c2f590b71b3a27a4339815d02c20f141a98f7300520e241c588a101d6195c4948ad311cd42f62c28e66a1770f140eb838b1ee542e605f8678a16f1cf42e589fd141e29dc30b861b036a42ac3878577216642d65658b4903063052859c03d084e42c673388c8a15f28fc41c50ad8f662272855c0ab014e1c5a853c813117142961d190a1913e1eb45fa4183a03e1acc358881f1a2222ea097c12f084a10ec0c1509997e62f6435f8be6a11f2cb400d801700322802838c38d063a170c4498a5514a6297467d89eb127e3e6650986171983220c38749d7955a2bbc5958b7117da087c1c6889321262952441c4790aee17bc2798555214d060e83581831106423c4668a7914ee27cc4d68d8b1f32426485085cb0c2e186c6608b6d13ae2f3a660c9e9198217c433890710bdd42865ef89d716dd426660189d716e941e618e89ea9f332dc45f689d7a0f2224a0c1d06b17362eb454e8adf17462e045cf8b9d119a060c2e28a7919f627a44d68f991db63bcc339867109e2126c07380df2155220e835888317a62f245b68aa515ce2f145e18b85119a087c2e5831d14f229dc51089ad136a27a439f87410e7a19cc338816111de275c84a8616910741ac4418bd917c62dbc5ea8b87119a087c2e2909914ed3e361dd88a09107170c4418bf117ce2ab45778b2b16e22e24466821f14f229dc84989f307120e2c5ab88a10cbe3e342f748838b86220c5f98b8d180e0c744668a7914ee29f44f989ad136a27a450985ef0c2e11e4338870f0aa213cc85448838b86220c5cb8a99119a29e453b89f3135a27a42f78ef30c2e186c33890718942126c05b90a49107223483888cd17fa220c5bf5071863a170c53c8a7713e626b44da89e91982185c338857d214104be83888d9025d41fe4d98a291cca1f8a097d06b025e2e845cd8bad153a2b7c58d8ba317022e7c5ce85c5030633ec4f48f990bde3bcc339867109e2126c07380df2156277449f8a7d141a2334464871303561604174907f02c542ae30b861b213e06bc4f58163063e23bc4a341839736) (ReplayFast.packedGroup 6 0xfcc5618b4116062cfc461890f0d663eb4477831703da090416b82af013610dc0f5846692af0c742f58611071a425c3618be7155a2cac39e821f112229546cc8d9d13d61da43b5834d06a202f43ff880108e60fcc4ab8e94a12f425c31d838d063a175c4488a55216a1cf410f8248a16b175c31d8f9b166a352284bc38d063a17ac308889114aa294c6cc8d9d19ea23344648429084e20d484b8be715de2cac5d9873d043e24444c2876b06a202f424b85d4a12f0e344488a551b3a27a46cc9097071a0c7439e821f0ed20d343e983c50ce9425e59a8ab71a9107f6838812f18362fc45cb81fd0d821b1485a9097180e1cf418e8b7f043e2d1c5858ac90bae0e344488a5514b636646ce82491ac61da41a6863f0c761ffc40083f316ca2f0474a804920be245c16d826c83fb2e5c60d81fd212f3cac60c4c6189e61c3a124cd991b3a1dac630835083fb0c746038b7f043e2d1c5858ac90bd60e344488a5514b629746cc8d9d14260d441a690b507e60fc439e911b0ed227ac3b587ff0ba6243c74a88ef125a26f4149870f0e2603ac25281fd0b46074c1248916a0e304bc83886bd212e2fec88c8f3d17e94466598911917e9447e2eb863f223b04743185097a0e21af409790970d862fbc88e8f3d17d144765968be922331e9488c5097a0e21af40978c1b212e3cf46075097a12e303a88dc7430ba227aa85dc1d70e3141c683890bb1835445e18b859f10ed425e3d28b49223141c6838812f212e2fec5b98bf917160e345fa87a519c21d2459888c9106636bc88c5097a0e204bc84b8b9516fa305c1c68c0d0f4a33843a48b45119220cc6d7879b0f3a2efc27284e3048e098412f910d148a223c19a801714b63e9c6b18b63009209bc1818878a12f425c87450f3905e22ea878c5a50e1d425e84b90f314f2362c88b874921e23cf46678daf0b36072c38250f18e9243c45a091198e92188c4118d210efe443425e887b1a220c5c7d688c2a1e32bb42eb88931d220e241c68b4b0c7e047431881571a4243c288bcc0b21b62dda879d097119220cc8798749222b36bc3cd84e5221a4442889c7830efe0b4c11e5111904621c2886ce530b7d43c60e08704a12f175c84b8f9b0f4a43c285cc11d0701425e31f863b212e1e9485c50d787e2086c1a650b998162fa45bb8b3715f62d745dc838d111e3d04024882314b6294c52e8833106e20d46b18cf514262334214808d12ca1c3c2cf88770606428e138826f03de093284bc7a5217141c60978cc18c7a35aa097d06b025e1d7484b8cc117a22fbc5fd8b95160e2d0c5f08b7d1836170c18e8f99119a10a421390fd182e0e344498a5514ba33ec50985f101ca42127ccc5c314f229f44f989ad1f3226d2660c75d20d643f46608c1917fa2dfc5f18bd320e22e5a660d0fd20d633045e18bdf16de2c9c5758bd5170e2f5c2e2838d112629545298a5d19f627a467a8a130be219cc46680e502be428a660d0fd20d6435c6608b8516ce2e2c5c98b890b86443453c8a7714fa26b46c589e91426186c44986730e260e446fc510d919220cc8878b8e998341ac87e90d72222172c6608b7317f20e347db910d17e944465e28b7117da170c1c6889317d244365298749127e33d430b88c92217132473d4cc1863a1d7488685cb14f229f44f989ad1b1626d450986172216224c1c68cc116d944364648833221e44326b8cd7114a5443e3a4882310e61e743c0831704be08f2886cc0b16ee0e3441188711126167c884ca5d14261c3a86bd0d7221a44243d28bf4a21b1e945f45109863a1d7488485cb14f229f44f989ad1b1626d45098617111e442e6608bcea213233421484270f4a172c6058bcb166e2bec4478a5d1e2e284c84251078e9620643f888b9117631fc88151058e96206445c88bb0efe15ac881c1a10d69440666388c8a12f04bc87e9096a1ff0eec45350fd8f72336a87dc3a3114d43e63d38cdaa1ef07fc775879d21eb166427350f3957643c659c8d48a1df2eec5518b21030542e655d8b390306302284bc12f0eba41ac85c8bef17f62e5460b8be116fa306c2e5831d071a224c52a8a531b3a27a44f58cf5212d42e685c90e995362c646a450d78f4a2e3a85cd0b921772d245658d48a17341ac85c8bdf16de0e3467088c91066435c5ed50b9a0d643a485d8b7b1b5a1cec464883316ee1e9441190b8a17741ac87490bb14f2362c86d90ed96822b0c6a450e78bb612d424850e58f4a1e6a85dd0e713d2367443e873b0eba232441990e5071a42ec4498a53127e2fa430b87a51fd542ee1c68cd5119a109c21488c910fa425c5798b2f15662cc40c18bf70e861d143ed88350cf2246c0b088eea12f0e3466a88cd084e10a4464887d1126294c52e893f1426185c30d90ab007a11e42c290bb1236085484b8978a1d30c748748b7b16e2172c875c9eb1d0943a618e90e713d6172c2e685cf155a2bbc5958aaf165a2fb41c6889314b6294c67a88cd119210a4213883303062fac41a8be912361e943a488ef0f3a0854149824703f9439e52a8a7721b6439646488331816435e41187a50e9242e63bf88710f3612ec25e82eb8b1616fa097d06b0dfe0efc09782eb180a2e346038be72172434660183a32197227c3d68bfea1732f642e5831d17e62ccc57b8ab716ea2ad459a90db14aa294c52e8d9d13d227ac49f8cf51426))))) (q (q (q (ReplayFast.packedGroup 6 0xe347ca889314aa294c52e8cf51426232404289d717ce2fbc4198da117d1275e1c6889314aa36746cc888d063a087c4eb909186a241f643e85ed0ed502164668427085242ac46489e919f60c742e29119210a27ac33885ef0be21c4c00380850fb6154407389d89f2b2cb41c68bc517a2224c52a8a531b3236744f48cf5119a232483e8f95179141f64198bcb0f4a443a7cac38d043e3dcc1f783c511761fec339887d0ed10b061608bd117de305c3618f95119a446485a8b629f2b1b0c2e28ac5160e0c7453c8a7714fa27cc4da89e914263a2c338867316c605740b0815f0c9641f46b58c0485830c7416090910d861b3c3668bc5155a2bbc5958bed1f2a2f9c88a8c2d1236245c49a912716ae0e2c07290b720e23a2c10d89f513f227444c8834f07e63a546b586471766012424e85a50a0942de36786c30b8e172485b51278c9635aa85bcaef155a23ac10a831d0c220e2c0728351216e263c3238d93176601240898138a22b109c4658833106e441c5f550b7913a1e9c5f44f958d860c7485b821f071603941a8898f1a1217dc2508f9517654246848892517d942464648833119a109c2148425063a42445e78ac316062cfc2e2911916c204741d08381070a22241998335008644543249085177a284450789f3136a27a42f7867109421f6c601910718214456319863109c6137c382809b04c542464648833119a109c214831d1882171488a911919a2192c5ad9091220e28445078b5f136a27a43ed8670a233171418e838b01ca3a2c4f789f91366264433983c5069d445610f8cd10c96191c838909116a2284425089f30bdd41c61c58d0181ca34047454c41a0e2336a160ca7d142629dc4f48a7913e60c741df8c41179e2b045818b3f17da171436189b51d1619cc338873b02ba05840af852320fa300c1608c11220e206445d88b90fee068416382f90d6a0aac2b582010f090b0623d8a7713d229fc73287450a4e14a43eb88eb11ce3a5461683f104360c14160507d88f61cf43a088eb001e25344ed81d70e2a153c2ba852e988329e462086c3178a41f45f387b916562bbc556898b13e60c7444e889f0c96191c1c48b57176603941a8834f042a086c1f98e8b0bee43a424e8e94988331045e2907d17ce2cac5778aad14fa284c53c898b13e60c746b5864b0c8e2d5c5d9838b01ca0d441a78213042a086c1f990f11d2a43a42f98be9092643be3d38e34a1d3171c2e488e6a0fb29e44f9831d20fa21f474590b796ae42d63258f8ca0fb087c53c8a2114ee27ac83e8647194a2eca83ec98b144222841c4876b0bda0d42620ca7913e641f462090b70b8a3a2c668864b16be42d45ad50b797922f3485ac7b922093106668864b18820e241c5889f0f722d6a620ca7913e629dc18e911b14fa284c4f4898b19a642542e289b50ce63a2c389874502ba05840af8ad31882075a84acbc921f22f2a83eca7913e641f41c4838b1142192c3238b531f2e2d4283ec21f14f2262c7b983ef20fa29e44c58f7307e20fcc18e835119a629f45098a7710fa1d0439f90950c96191c85590b701ca42d285bd0ab15ce2d4c5d780db11de1c3c2d2890ea12b21f453c898b063a0d446698a771142425407283bb161e42d65699092a12b34dc5e5507d94f2288486c8768a0e31eb45e54b2d863a2df45b68b710d8607f45bd8dad119220cc5968b7516ee36863a487a522292cb636185c520f9255e08e8152924703945a541fd9e922dda0c1c12f0bae41c40fe8bfd15e62fec5588b2f15662cc45b98be517e62e2c10f831d1e562fe41c6889114aa296c6cc8d9d1ac63dcc1f983f103062fdc39e909704921da436b86d90c7e18ec3ff8b59176a243c74a905f12460b6c48b41fd83fa43a45ca424b8ba623ba0fec1fd20e204bc1258957212a42d4596821f071a0c744488a551b3a0d3452e8a131b26294c67a8a5b1ac6175c46684250852109c1e28da117de42dc1c6831d069a0fbc31f863b16c62efc82f830308ce074438950b793d2092443e86729b43087c1c68d9d069a0fbc1a885d70c22446431f863b215643bc85b804920be036c13683030076119c0e88da10276246c49a8112a23336741a880d91b32182c249876f21b31fec45d480f901e019451b50b5980a2cd455b818318012cb63618aaf165a43645f75095a16a3cac8664957849642545be424b83fa41c4097895716ea2dc41258f2b16f5092e56b8a9516263d044479119106e258c1258a5512471cf418e89eb2236174c47782190526248a88cc6c31e82223c41b883514a6246c67a90e3885223324abc1fd20e204bc4ab8bef180a1b0c5628b43160e425c85acf2b182d425e10f873d071a224452a8a531b32367467a876921c63dca4abc957212e1b0c5f6863d1a6e2fa284bc95721a2425c53b91191f2a175c31d8f9b216944664648835119a109c214821f0e7a44644c6898718ce26cc3b4876b0ffe20043e9802d21da18f449286751a6e0574892cb3715f6313288cd119119220cc18e85d706a20364876863d193a3e6c30586b30d6239c47d684c108fe419c67e81cb0e0a1634891cdc322430c5c43b509792ae434410f873d063a36646ce89eb0ed611cc88c8351017a425a88cc3891a7643b285acb411a91425e10f873d1b321dac016876910021ffc3fd8d9d0f9e0c742eb83bf04923dcc31e863f07de) (ReplayFast.packedGroup 6 0x305c1c68213042a17645be91192257447c5b18b43160e20dc6068917011a3cf44be8965177e0c1c126910f809209ba062cbe116fa305c5e8838d112629546ce90b714ba284c5298cf514b6358c515899b0cda2b145a18b07063a232c2138c2d122e023488f897d12ca2d8c062834d069e085406d80e112e223ac62585250e861f842ab83070e320934099826e818b2f845e8911f16c62d0c58388cb084e30b42128b7d182e367485b8a2b071a1764562831d07e60f141e18c4b018a0d4406d910f18261d2c4458333066a29142a290e709c63032887d10f0e8635aa062c5d9063a084c1a580c52233304c3a5888b06660cd452284b5225503165158ac5158e2d0c583910f10fa1d0c6b58c0d016a031408586371f7a138c022510f8fc6154c3f44df38d922f8436686cf0d7a2df460b85d9071a224c52a8d9d216e296c6b18d99158a2d0c5838c05043e437c1f9910f1066421c6098c0d0ea2222c79e8bbf223e0ccc19a8b63148a01242718df304d9443e5f08a5319ea296c6b18b43160e232c213891712fa447c1838b6320be2efc883cf3d18193eee5e88b7d182e3eec6028bd116fa0e344498a5319ea23342138429119229546ce90b714ba284c52d89d11ac60c74897910f069e03648989107225925c66c28971052a0f3c05c8164a20f2f442ec8ac516862c1c41a9107185a245c3508c4b12964462898c181220d443e466842708520fcc887512f906617645be8b45158e084c1a880d9225e304c3a58a510ff21fcc29e881d0efa01e4350860ca25f20cc5a18b07106a303448b87a50e9225f43ce8307048e09a2887c8c9221e20d4896cc0d1826425e3a48811212d443e5e88ac516862c1c61689171896252c894910ea25720443c2512990662b1c8838c0d01ea1d243d2879d0f06097c25a8042a21f2f442ec910f2233183424984bb0e262efc0eb91158b4a44460248504a21f1a84883cb45158e30346ef91058e92425e3d287809f77305c2ec838d1126294c67a88c9106623342128a551b3a36645628b43160e0c741df821f21be0d4484b83ef01b2304c606875111160ccc19a8a450a8a1fc452c87f90ff60aac3b782ed04c2124c231879d0f46182c1d0850d09c619a2362cfbb0d8942ce39e87ff0fc5421e39e883721653eee2ec869f14723eec86b838d210d435e7dd869f117a0fbc45c90d721be208c2ec869f14722cd471950df843e26247b950d78bb21a7c51c9087968238ca83dc7fb09261dba81fc21f0edd34fe20e8d1118fe15b43488d3f0c193eee34f85d914723ee658a8e32830702140c190c294ff43f46024183877e060c5a48a7f17a5060e0c186c49b0f0b8c6c34e97917a22e47dc868c983b3b8c5e646c5954e2c947194183863a0efc2ec869f117a22e416a8a7f00d61b1464e8183183a3a5a53fc69f117a22e416a85d914723eec53f8819105a01e40c9819d0d2218347bec5931ecd1b1634f88bd07de2ca481f8e5d1e6e056c6db86c5079929fe34f88bd11720b542ec8a391f7629fc0ce807918fe1a4469fc0c9208529fe16a85d90d3e28e4304860d0ca615b4260807909023df20c1c2d507de28e431e8c9d0c0a228406c819d0ada0e2403c834f1e6e34fa042c183010a2e5c5c28b8b15322b6c58b8b951712434c5c98a7f171a223c5c28b8b171217143618a5514a627a467a86730ce2233446483c9106627ac88387db172129fe2e286c3111e295452989e919ea19cc466815f084e0f2483d49d793be169a042c183010a2fec5b989d717f20e344c48a7e9fbf20cc7f04a7f978e2dcc5f2838d0b8a2ff48438a7f1cef39dc4494a7f97ca1b6436b8bc716e629fc5f9838d0b8a037c5978ab115e60c744498a5514a633ec4f58cf50bde1cec24984751ad62fdc40c8cc91fbe1e126b5c74511d635ac6165087978e2f945b990b7071a2cbc5588af317fa0c74843834f07e63682843cbc717ca2dcc85b838d165e2ac45798bfd01ce36862e2889314aa294c67d89e919ea17bc3398671119a23240af85510b02437a6b5c4271a0320dc4654a7f871a17145978ab115e60c7410f889114aa33ec6ce89eb216e0d4439f874101ce037c84349d7810a4292362c99f14fd0b063258d36825f43f45f94085863a060c097808515922c2c5a38b7f18362f4c5f885c5058230641c6889314aa297467d8d9d13d227ac5098e8b0be217bc85b873b01ce037c23a89d70d8a2cb46038d011ee60fbc6648c150e8a23c4473895121ae3a52680c4930426208c3c24b2d843e424a4ebc4750ce21c3c2a885751d2a274c47387450a5d0b065e985c516fe2d1c5858ac9063a0b04603912716ca0e2c0728d011d16275c10989ef13f21af44c289410e7635ac3238bc1009204e408587b90f06325c2f0847f0c6d275e2e2831d1a023a2c10a821b13de33ec4d98985141e19cc338870f02ba058423d854f18890b0618e821f20e242d45b24085830604bc59682c1071a021436186cf0d9a2f145568aef16562fbc4eb8be71126295452d8a5314ba33ec6ce8a2b1ac633d45099115185a246c48b894b12fa368485b8e8b0bde17c40738c4b21af155485d50b7871a3e5618e90d69b4324245e28b2b15de2ab41c6831d10fa171c2e488ef042a0d447b980e701ca0fc40eb8c4b0e32167c2d2854f1766013418387bb04ce441488881f717d620cc3f44085965a)) (q (ReplayFast.packedGroup 6 0x44be66d87b9225d45d65398a6f1426299467a8a6b135a262c4f9842708520c741fa8cd31ee61b147ca834f042a037c07291750d92170c30d90ab007241ba8bad171216a45ce5758b2720dd45c65878ad320dd454e8a98b7b22df23e45395153a2a62fe48b6c38d22d7224c8b4ca5522bf35045395153884e10a421288a9077e29cc5328a6f19ea284c8a08389071a0e2c5818b3f16c22b648a6c71311921c3c0e8857b08ca11a448b82cd1296108c0c081d695b32b0c21286bd0d922f7c2ef811d070218dc199833515b2138c605514194e629bc5098a6519ea29ac6c5898b13e6109c214831d07ea3dcc3628f9519a60d3c10a80df11262c0c59f906f818a12663669140818b245c24c8c2c810b0214062906e9a7f1a7c45c88bd0bb234fc74b51498e7a2e42417c8bd117620bc62a514789421402838c7af1b5d41be8378b9489333a5424c88eaa0df2c6454d8e3291db099c4c2876b064623b2133c7410e7e23aa0c1c6c91f71031604280c503062fea0fbc74917e9060e5988ab31c65031604280c503062df460d81f716c641bc60b826720e1424e2e385c911d541c6072831d071619b48378c1721260d3c4c78d93130e33d44cc898d1ac62d0c5839147079a0f2c6db88cd119606cc1718be10d7a1b342ef8c2d1b0a41c47158137177e042c3238630a0e306cc0ea81650b9241c28a3c42507460e2c66d87c5177e012471590bf04e1450e4c78d09131a319c8ac509384ce424a899c74b0f01424e1c580e5063a0d444c78d93130e33d44c68d6307de424c6db8be107160e8c4508647177e0124715827103a20c0c2355093884a0e8c2318465060607441348fc5026d41be072838b158a2d0c583831d0cda0efc7488a5514ba36748498a130d8a3e541a78351180a0fbc10a914d2292109421484271066231c8a38713106a07446068c1308ce1d2418b831110221e943f9879d165b081c15541f796fa07dc1c6891fa186305a0fcc42920dd07de3368b7d03ee305c0fc8267843e29fa0fcc26703f23dca133c66d16fa07dc60b898f1a12261c67a893f02522d0c583831d216a2f8436485c31b6e185c30d90fd11922614214842708f230142c2915283f319b45be81f7182e0fbc5628b43160e42d45f086c90b8607e44668a77165a29fa0fcd0b517c2170c1dd8ac516862c1c212846308ca0c0c6688cdb02861ee41c28c05048e2cb44b3826883ef224c52a8d9d02522b145a18b0722663dcc5628b43112629546ce8f95160e04a489981f7084e10a45298cf514ba284c36291430d9a245c74a8905228e0e842128a5b1ac633ec18e83ef123e27ac23181f90606099c2f7849d009944ce4498a551b3a3e543628a5d1426294c67a8215229a45242148427118e450a48fc5c317c221f44498a551b3a3e543628a5d1426294c67a8129158a2d0c583831d03ee109421484270786450c36683a1023a451c1c28247123d060e0628183010938b6899881f1c59060e0c1915ea2cf170c5f14d6186a21cf46b0516593ee3bca8b1c985143a1da28afcb49159638ca4bec333066a28c20c1c97d0305456e08e915e86932dd41c78b4b0d7a1b245b785df023a18c43248b6b0942223c52a8d9919f617bc2fb887d069232924bec97d227a0e348ad51618bbe455412f86370de225628afc64909ba18ca8aac25f09ca25628a9c8f71236272449a811101be133c8a7c4a10be525f689e831d0cda060c8a7915b1126295452d8a5314ba36746b18cf51426334c3628f9506a203948af915322aa07dc214842722861b3448b8905129625f474a81d70e321694026830704e1450e8a181d70e2507de18e889314aa36741a880e501be3e543628cd314ba284c5298cf514b6358c4cd88cb119a1b3c3669157228e245c6168905129625f474a8d8503ae059438c83d10b4a07dc026830704cd457e18e8d9d19a645748498037007609b28aec0a5015209c28adcb41158638ca8acc4a10bde21f4652515785be0b9c134514f8cda00ac10f82150436453c4498a5514a629746ce8cf514261b148a99155229245344638429084e45048a3c89314aa33ec8a35155950a2b3c7188af6a29b224c5298cf5119a1b3436788cb14aa3674362899b19f60854015831d2299454e54680a31c622cca8a6d145229a171c2f7915188ea27aa8a6c8f111de252448d81652299453e5618b411c62300a8a6c2e307a1452e4498a5519f639dc2fb90e909463a528a4c89314aa36743628a5319ea33ec46488cb0d9e1b342139147922e246c74a8499228a23ba849cd9d1b320c7410f9091212545162e480df1ced12662e384990bdd450e4a589172283367c38747b38f66336a89fc65f19a144f673891371c6544ee250876ea273191c85651379e922aea89ac73d17b944ce3528e2ea263177c74b512f96b642d45ec512d8cbe42b2895c823156d44662e3874313693eee3ac829f0fe53ee62e1861a8d8b0c741f980e7069d060e54b8fb8818b02140c186c5018a306a6f9c1c108cd256600d8017008503167dd8bd116fa305c6f986c90d9a1b3c35e838d112629546ce90b714b6358c18e895901893d761a78185079925665f08b7d182e0e345e891191b3a0d444198be117a21764336911f16c6036c4ac8c130e96222c1998335148a15147ae495997c22d0c5838bd1106e44ac616800d0e8a25644f5511996fa) (ReplayFast.packedGroup 6 0xfd45398a6b14ca262c4cc8cf5069e0f341e588cb01b6361a6c2d1811b0a36da862d0c501d546068c08b52a31f45b45e74349810a0d248b781fd83fa2dea8c6c63f0fc145ee30f86170186044256cc6bd0d92447c5b74349834e02141a48ad922f60e2c1c49189a306109c214842511520efc668865723122c3c3648968a2f70d241c5838916a642d45e186c91646460c2138429084a22a41df8968a2f302dc2e7861a9f8b312c24c8c2c9a6b0c5c43d4ad9810a0efc0d38349071a2f3c1c58b610a4a2cfc5818389084e10a421288a912d329cc5328a6f19ea284c8a647e1823a0e0469a838506660cd4302847f0085149635e86c9223e2f7a1a4cad9084a0d2405380a501522c8c1d188a1218e18f45878b270d9242ac508893d12d204ec7e2826e86931094336917f127a25a41a48133007200dc01d813b07460744234830304dd04ce1fa831d13160d3c06d90031ee608547ca8cd312d229cc5368a6514de28bc4cc8cf514261494213842909321c4c046813312ca260c8bd4525884e10a418e83f50d9a231c48d8c2d11de312c4b8852510061d0c3f0434993160fd418e834f14e629bc509918322f2062438986bd0d920d248c5ccd1231318f432b8b54a2f329cc5378a1314ca33d4213842909320fd44c58f73042a0c747ca8cd312d22444046891b185a25444b289831212312c0eb87190b4a0c1c0269178a30f00a401380010271461629e85bea3072b9c8638ad2a30342d45e1434996a60d245e1517f94d629ca56cca7314d6362c56c8893167d2b665398a6b131629bc5098a6519ea26645368a2f1b1625a456c517d89761e1a8bbc11d02a92b661fa831d069e224c8bb900303122d8438983a115b145de4498bcf07ea3dcc10a831d069e3e54669866d1606109c214831d07ea1264488808d123630b44a889651306312c4b8880322ee1c4c0eb813322f70c1c8bcc24d04dd45de58186bd0d92231c5ef911f16c2036c47787430a4a1f828bac505163d45ce4c78d93027126264c48cd2a14312ec3024f219ee63e544cfc2151889220e2e780bf0c351efe25a860483f30c747ca834f11ea02e44a4816483e3262485b41a78cda0c7404283f503e22ff45648b0b168e2dfc5398a6b14ca29bc4f989ad1332284c0fb838d071630645b290b517c6170c76d8ef3225e26d423a80e703f20f341e581fb11de251c0b286cb034e1c4a0fcc1f903721b1e0d5871283f33bcc0738edb08ea44bc2e1831d03f20b841e78165128e250c49a88ef129604443a081d70c3a220c38c41f9885a26bc4a9808d03ae1b1a0fbca7314d6362c4c589f3168e2c2c564831d07ea224c7b986c51f2a0d3c5438c190426085406f80e5180e2d948938be30b863b6c4da849308ea1cec3c188e70f7e3a5424e8bc083e302140fc81f116e607dc4cf8f2107162d6485a8bd70dba3cea790cf211e7736144664f21863a0fd40d986dd079a2f5c4ce898b069e2a1c0728bf3224e2d624cfc1f716e63c844cf83892141267e4cf8d851195267e18e83f5106e0b8c5fb8bf507961d443d6899d133e262c5388f73150e22bc1098f3b17e53c860fb8b73165e2bcc3368f2107162d6485a8bd70b8636145798b2f07ea232c6c48911011a25244ba8a73063a29ac532898b136a26641e683cb03f61f7414a8061043605948a9c0df06a53c861128d891b0b457c53b422587ea24444a48a73063a29ac532898b133245d41e641f796e60c741fa8bf9071a437c5f98fb714aa294c6a0899b19ea22bc1e588cb0ff61f54146883303ee1fcc5fb41f1863a0fd45398a65133233d41e683cb11962334171822514e6299467a88cd0d9a1b3c46583f5063a26641e582e3079a29bc5098a6b131627cc3368d47225e36145898ad7122230b44a4816501ce0d4c2f881f1212536164f9912f119a1b3436786bd11960b8c6db898b0cda0c746c2838b1e422c3c5699152a2e3039c1a94f21a25e19b47908349164e454e4888c2d1292454a790d0b515d536164f9912f119a1b3c35e88cb05c636dc4c5831d1ee61b147ca834f042a03948b891730693177c325911c844b1b343678a7314d6362c4c589f30cda0c741fa8f2116262b5c5bd8917185a224c4ad8d85225e05941a4806101ce1d741a981f104493c863368f20a2eb0c74362834f01be0592790ca7314d6262c4f9831d07ea351c790838d16062cfc6168d85225e454e0b280e706a617c410a9092a25f172406f85f09e4329cc53589f31a8e29bc5098a6519ea362c4c5831d07ea224c7b986c51f2a0d3c5818b3f042a037c83741f9810a454c0fc90a49afb1b6c6be44f98b0a185a0fcc427085219b41fa8a7314d6299453789f3127a262c4d6899919ea284c0fc912f07462b5c54a8b13111a0c7424c8917185a246c4c98d85126a0e540728e8b06a617dc77985c921262dbc08981f104320f3c5ba81651e4207545b5871909f204d2897cad7152a2c4c2138429063a3dcc362834f01be039467a912f0432088483748a58f8a22920fcd175071629cc5378a1314ca33d4535898b13e628842138429063a0fd46a3849903f22c3c5698c2d21fa2d6c10f835301be099c83e89b483f3299467a8a6f1426126453589ad131627cc510831d225e087c8ac835301be45dc36485c30c3642ac01c81f8a2ef42d4668865f176144be89786c90b861c3c30b88831309))) (q (q (ReplayFast.packedGroup 6 0x22b41fb83f90ff60d240fb8837171e2e4427287490f4a21c43f88dbf8aba16fa566c8f914e3109c2148b1715b62a6445888ad07ee0fe46ff8a1114f20d22098cb67026227668698b9292d32c6400b801b0032285a4a5c7c519b51c5640390fd171904c65c58b1715b62a644498a5514a629746cc8cfb1a8233d450988b1115a12641f783f707f21fec0988db7119623345c388330d9e07dc38a8837171e2e443a887a50fe221c46908daf23091c56616808d189628fc401883883ef20cc58b8adb15322e343fe81f717222e0c5c7875120e10d2624c89171f8a252c2ab90ba83ef45642508807042e3aec2f741318ff62c5c56d8a99077e10942148427185a312c40388030aae15645c68b910e3217bc3a581d12126119c0f6831706220aac3f9883b171d001e042800702622dfc0fb8bd306922dfc5398a6b1b16262c5438c07112643f460c41f794e629bc5098a65136629ac4f98bf116162b245fe831d03ee17141c6838b136a30645b287150ce219cc0ae816102be069e23d87130e1e075c2ba894b13b21d144734131800e0efc04288a902660e240d38b7316262b5c5b886c3159a29cc2128429084e29ac5328a6f13e626b467a8a1312d22db45388b7b218e2d2c450863d0e262dbc098907294e32dcc5b886c315ae2c4c1c4838f229925a636183890b8a3a2c8a641a78266001c042838d0716069c5388bf912d22d62538cacd17da2d5c4b4c7151e75069e099838b071a001c18e80850852109c0d38af315622cbc5f28bf916b2431c38a8bc70b8a29cc5358a65136a26cc67a86710ce623242c08161185a099c09741a782660e2c1c68389000e02140d389690bd646224b4c13307120e341c58085000e069c2928427085210941df88a916062cfc4b441a7884e10a421283bf1152069c5398a6b14ca29bc4d98cf5142629c436188c91b7e2c8c573914c9b7f1b0c4f98429063a17144da86710ce616043ed847b02ba27662f787130e1e15544ec4a7195de2cac5ab914d0e2b42d483541a7884e10a418e8bcf17da2c0c59f85c50d8629cc5358a6514de26d44d98cf5142619c433988c90b021f6c23d815d11ee24444ed89510a5e075c2a787148267001c18e808507ea04cc5b98b13152a2b5c5b886c3159a29cc214842714d62994537898b135a362c4d98cf514263dcc1a788c911262dec1d181a716da431c4508b4b0c7a1c4c5b7812b20e5069e2e280df136a19c40fa81a68267021409990a517f225565398a6b1b16329a112ca55194d04ce003808502662b348b4889317da16945668b2b15de25545438be7044a46445ab4225959a29cc5328cf51b6e449c5ea41338b4a0894538842708520c741fa8cd31ee63e541a7821502661b0c5398a6b14ca29bc4d689b319ea284c7138dbf01b61b0c85587131e4204ac01e861f1e562baa713ca7314de284c5328cf50bd6460c85584990e26245c0c4908882672bbc595917f218e04cc5ab4a71884e10a4212831d07ea22a41df8a7114e629ac5328a6f1316362c4d98cf51426334c7b98f95069e08544498b03167e389c6df80db1e4141be2eb860a9e431b0c24c870f185a312c475854f0ba219c2713cb3f16061b0c5b08cc187424532538d16b17d9089618e83f514e22b345778b2b178a29cc532899919ea0f2c46588cd1b120b8c3678224959b1b0c79d4a7194e22b345398a6b13162a1c84a4acd863a0fd45398a6b14ca29bc4c589b319ea284c6698f730d8a3e541a7821501be330436185c5119219c44da85810fb611ec713800f8a5e276c0328acd001d389e2a7870e9983037c5398a6f1426299467a8a6b13e6109c2148aef165641ba538d14103f345ac5e741a78b0211ec6174007834e001c5bf8bd303f20d261c6838b198230620fcc1a7000e2f4c2ec8b7f17fa19b4042834903f216964c88a7114e507e68b58c1912aa2d1c5858ac9063a0fd47b98f95069e2a1c10a8c0714e629ac53289cf13320f341e580b921de169448981f91e4225d404382950e8626d41d185cd1c4e2282877cbd31983431c5b24349834e001c5e985d916fe2ff4336831d010a0fd48b58c1914e629ac532898b139e26647b9834f150e301c8638b650b4a36fc18e898b069e2d9406d8b7f1ee608547ca8b4716162b241a489131e420f3c4ba82e1052a1d0c4da85cd19822f8a2d2c0d904262f4c88a8653178201242d290ef09261412877d0ef181d44563058493097644545e04f5d8b4613342814d85836a06ac09d4349836207e2003c1a7010a001c5b98bc706920e341c58bf915b3431c5ac4349a2d62fe466d8a7314d6262c54387b917e5001e0d3866d010a0d240038b6d1b0a2b644668a791b16223c0fe4d878032281256cc3890d922dbc56c8d3b16f52b661c78ad91695361679d895515ae2c4c18e83f50d9e1b345398a6b14ca262c4cc8cf5069e0f341e588cb0172361a003cd85000e0e341c585251e7525ce00c8a3c8a4b1b248c5852516c1001e0038955863a0fd47ae40078cda0c741fa8a7314d6299449e898b133233d47b98f95069e0f341e58db71196233410a80b905c61b3c0b28947129224b449a897301d6044c14a87dd136a25540039181014e029409d4d85a31e464c1c58d849ebb401c5358a65131626647ae519395ce2c8c336831d1b0a36fc8c8d1811e7536fe8038dbf2005460636686cf063a) (ReplayFast.packedGroup 6 0x1d1c4f5497997a22c948e98bc892ef1c2c90892148e8f29546ce831d06a2087c10a8a5b07e20fcc3a3800b12ee25e44df89131466483a3a3ca551b3a0c741a8821f042a29746c983f313721d1c90b521594aa367418e8351043e29746c98a5b07e20fcc2e086050926485c061813703b248544a6521794aa367418e8351043e29746c98a5b07e20fcc4dc921593da464c405855a937324cc4a6811303b204da139c3f107e60fbc1c6842708520c7438582730aea24444a881d9137203649098bd1164a2a9c7198bc4a42748448fb88bd17dd26e652e8d9314a624fc52a8d9d06a204dc10a908684e7294c49f8a5b13a2232441a857b0b021614852861f0c2e04342e085cd13722f445e28273179926e652a8d9d14b60e344dc835101b21824908c6a90d2a2fba4dcc215043e23bc4738a33121e26e4907c80b0952156a906c0e51d2231bc1a747e18bae1f82905c61b1e16224a8a9d153185948260728138a40f267453c83cb0faa232a4abc1e912ad1d1e23a8746a40b29944d9867092af0e844ab5203871a2552900cd09136d47fe39e89b4a3fb07a439951fb8b862db28fcc50908fe13028fbc5d90d2a18228fac0e5229d47ce8f98ee917d547ce62788bd0d322aba8f8cab7189e300249ec0490b8603941c5831d13e624f44c589b50be604e41a881f11f2a127423a810d133d47be243859109cd340e1c580e50942340a80fccff0be5313e80f86af189d47b637586e712b147ae633897aa3d300dc01d8af7043e09b28f3c0e51c55479605780b306f61cd26aac82d1aa9478e8ae821f166547865a991df83d20e8423251d3a38e2fac55f8e30a38f471c3a58819006600d43c247898f12474a8eec031006a2a9c354860e8f1302bc05987890e71476e35491d98bae18228ebc1d9224d47560f486451e3144c634c9130989f407c627841b1f55474e05780b30e6d474635488bca39f00f401c861ca39b155487051cb84e2472613682db060d45c618e83f322e1471e66491c5883a391a8e1cd9f0b06140a629cc530275470634a85d9214130d63208c34a37f0fe44585085866642128deca111f6643c474a51bb935a27cc7dc812b1de50b9e16f82e704dd46e66708c8c856b09bc13682b5060d46de40288aea36b177c8d9c649223946c624091af8abe1302793cf270e3146b62e285eea33b132c8ce49319262239c265917a94f745e453d51ab8bae18ec30251a98bb21a7c30451a7937a12928a9c21f22a6099a8d2c0d902a9468e2af86909cdb0e2c73651a18bae1764835519f8976182a8cec5cd0c2d466e6f0860aa33300a40158352a32f29cc793870e8c97192c45151958b86185a8c9c38b03e23e546255191a0861a428c7c5910a9142ee85d8688a31720443bf518991d615d28c2c5e723070cd44454f158f4a1d2478a518198221cf4601514d9b16436a8a0c33322531d644455127809238ac09d80db022531d61998c74a22b057433950ef80921402700c8351c01434e06c83510426087c8948c04a177071c34850a580920582844c2610f45421e08688eb0b9a27ac23c8616a10b096c1bf5077832203240804f21a23e2c9a74ec2151c4f03ac1a84e01843e421a6d3c11d1c024472660c81911812b362648503163d07de10a835083e30c741f98e9c834f177c88e4131871a224c63786c4810b0e340f84007810a001c5cb813121a62d9c5c98dad17262e2c5c486c311520efc4668429084e069c5358a6f1b16284c0fb88cd084a2c5c56d8b8b19822d320d3cb8b17121b0c466842708522e4c58b8adb153222b445882bf07f2069c1c88ca71b4e0d220d3cb93162e2b6c54c81a717151c561fb88af05660f2a2bac429084e30b2098c00721a604c20b0cd9f0b0a140a098c007026229e46c5816083ef0e444494161911e2e4a098c007172602145cb8131170a2c5c56d8a9917162d9c0b083911126295452e8d8b1a82284c0fb8fb3069323342138429116222b4387849907ee155c62641f78d922e1c36686cf0d7a2d9c1c8889314ba284c52d89d11ac629546a08b1715b62a6445888ad07de0fdc1fc87fb03ee232c4198349185a312c2ab8807100615645c68b910e961fcc52887810f7644445c1434985be0b9c5c7826f1e7a01245c141f78ff61b3436785d9162e2b6c54c83bf084a109c6168c4b0aae201c4018719171a2e440e8874b08ce222c188831706660cd41558c49142d05865c988f9172604c45c28b1715b62a645c588b1115a0fdc1fc8161119a10a421381a79d820d220b0cb4d0d7a1b2488f8b8682632c5c54c8b8b16ce04c45c486c30b8a069c5c9816114f229dc53e8d4113d2284c45688b10ce619c415f855307f20f1c03289b513b611ec3eb852f0aea1c3a0b0cb890b8a2e2c3618b1715b62a6446688c90852109c87e8b8d02c222b445882bf0e2a0fe41e28c4b0ce630b44d98a0d093105865358a65136619cc33881610792160483b89b4834f17143618b1715b62a6456681f714f229dc53e89f31a8227a450988b10ce619c41fc816102be0f1c0d389b4959b17143618391112639dc52a80e31a823684538c3f7116107de36188cd084e10a458b8adb210a283c6a08a70826327640988b8b16ce0e445668dad169a2e2c58b8adb153236dc46588cd170e20cc35e86cf0bbe047431886370c92223c52a8a5d1b3233ec6a08a131162)) (q (ReplayFast.packedGroup 6 0x3a5435e8930818b156c411838d063a0fbc86d8a551b3a0d3c06f8131069a08546698cfb010a109c214841b11721a6444b8fab150a2a345578da10dae0312520c0ab014a45d22adc3ef071a0c7486d8a551b3a0d3410a8cd314a633d449f90df077e3a745e48af7156e2ccc59a86390ca234fc5ec8b5b17ce29042ad88c89d3b26fc35486ad0d32225c5538d10926f024c048885b1e6123b62148425063a1c2c4768b07158a305c4bb838d21b6021452a8a5b14a6297467d8d9d1ac6274467a8d9303e228cc5e880e5126d15fe3fd88110afe304a519cac516862c1c21384290c9a18e45df8be1009228cc266891b011a258c4c18e01860e428a519c5030a02367c8e648ed884a0c741df88ed1c0228cc5e74e0196822b0c31c86a9219a34fc5ef88c317da172c3fd88231806087c39e916291db23b4700457f906a23242bf87e491db109c04288ed084a22f43948699112e119c18b8fab19ae2ada6b0c7291ac130763fd88131839380621288bd0d521ca434c8897154e35862338a83862e3eaa520cbc917ce18e4254c6d317b1044e212831d000e044c2548ac31682305c51983ef1a221ab42dd88290e5e1ce435e845d03d221dc5b08833150639b2519d1df16c203941c58b41158638cc6278bed1822171466b8c03043e3582254c425063a0efc1c684a907de48345198b4516c601560f483a108d20b3421181a1033a1ce40ac85bd00a928ce18e838d07de483486f8a410f122adc5ad841b146607a47d58ccd8b761ce2520c789063a0e341f7920d137e1ab4519cd11005e00c454989ed83d20e840ac49bf904622e2254c38d084a0c7425490df241a25dc66b89bba3be2d6a254c38d0852109418e870b07e612a45838ac512ee039486d8a5514ba33ec6ce8d93126f0d4410a8936937323244198c0d0f4a1e6c43887870b7a16ec23f84be926f03948a28e8d1cee424c4dc427384e6377a254c42707e223b4254427383ce09ca476c38d063a1d7410f889114aa296c5298d991b3a358c669835123d2037c83e88ed13d625844bf874112f112a63c483c507e20fcc2548cd7156a2bdc55b8b3323e238cc5f385c50dae43842938677229a281a405c31708cd12a61c690db078a109452a89e9117a1a643f08be7104612a23f0c5c50ce512a655787e08227044c5618b41182e35245e74161818e0402089c007071a044c35e816117a22c945538e491b8612a486f8e47179114c62dd872e89532f441c683ef07e60fc41e184a91792224452a8a2b154e2c945528ae71646231c7198c4f178a2f3436b90b321c112a65538b25084a230c7d5831708ce1cac43d87a5179505861c6816121be2624602889116862c1c35e838d084e10a418e870b14aa29746ce8d93069e03648fb8bef0dae1b4c4888be1126e25442eb911f0c162d8c25d81f123ae2efa0b0c38d084e10a4212831d07de0fcc1f884a90a62058410f889114aa296c6ce8d6306a245748e8897701b60c746ce835101b247dc5f786d70da615d45f082670bae09220b0c3ef09520e3438591d116862d146028977025201443a38bbf0092224452d8a5314ba358c4e88cf51b26470c488808d12a2260c0ec8307027a0d2c82f411382262a340518b431a922c8a089c38d084a001c08990df02c22f445928aa71792208c8e287e191863eac18b84670e563d3c43b4161884a001c1df880b13122b1c0b08b6303d20e8423482cd08461aac07d87390e661f848fb81530b6a04643844161871a437c6028b45158a2c1c2138429063a1c2c09480510e8e2efc024889114aa296c5298a5d1b3a274449f8cf51b2607c41a7834d1192058406c8215122247dc49b895117de07642ad9126931347743c48d489017109418e84a90a62202c8e88977a3be2d8a405d0db02520e3486f831d14aa296c5298d9d13a224fc67a834f069a232406c82151066484c2ad91d1158e2d146028be100a2175c3a386090c162efc35586a7092601242828ddf222e01e23a3c5bd1999156e2e5861b0c2e421c2c2857482270c741f784a90a6245340894531871a2622254cb0723a22b9a139c46710da1ce2089d0db022629e44648a07078a0fcc1c6831d14aa367425482730aea24ac33985d30ba203ac0fb88ea895329546ce8d99084a0fbc08991e114f223241f883f3071a10a418e84a92422156c70092130a62434a2adc427085242c2254ca551b3a23241f7838d08520c7441a85850ab612a410f835101b225dc5f0895716c512a625484f112ee2bb42d5cbe123aa2d8a2adc3f3071a0c74529893f14aa36748bd8617126624dc2e785cd12563a7447841138226436a254c9bf242214c4254411394f2232450383c507e20fcc21384290226156c87088f7148220e429386748ab729e44648a07078a09ce2c08674822723241f883f307de109c214870b04e626fc3a3857521c223dc48889bb13aa27b44f2893712a2076451988c907e20e34214831d0e16044a298c8c321ae208c5f344a997de30148e08bbe822729546ce8351043e29746c98a5b1c5604dc2d581130016030c25489eb0a621f443ed855a8a63202c298855a8e8f26fc1f787471467036490949bf97a22c945538bc517861b7c8984979849a0c1c1344747906a29546ce838d063a0d4410f874712f125de3c491f28e8f16042bd883514b6274452a838d08520c7438590a512ee) (q (ReplayFast.packedGroup 6 0x3944fb85f289df11fc2774e4787ce0b1c1f64e3b84721e0270aca21131636863b48d6b90fe0d326b4c44507c933fe8f58766993f2cc400c80171485310e10c8c42983b1d4471d4aaf87f62a0e40488ae94ff1d0418f89ea93730e741bf498f87ea0d3c67f85f093130eb455049778ea61d5450d49558b9a132c30e493184b20e9c143474781b60c841a7447d8c12182c0d08d6883f3418464f40c587160c742de80c503f2039423e821f06a2261c4c7899119ea342452f88cd0d7a1cbc86d85f1182e171434c8bec88fb1e246018c05156e436c5298cf5119a232c35e88330e5e39248918faa83f316f43c4838b03f22f445e78aa71792087c4488a5514a6366467a8c1d119a232c35e88330e5e2a0c43b41f98b7a0e2c23e81f907de3dcc10f8989180911f64c3899119ea297c46690db0d7a305c354872e83f316f48e88c1721b6294c67a88cd0d7a1cbc90886d3220e2f82062c5bd0f121eec3a38521092600d425c80c5182e2f4407290db14aa33ec2fb40c5904634444618a8310f5015606283f51152109c2148425063a001c1df81f900aa11f48b68ac115862d045818b3f1806087c4aa8a7f0cb6191432881e907422bb45de8bcf08d212841668311084606840ce814f0216046408a893112e228744c3857322a61daa23ec3bf1152109418e916d08fa2d8432d86450ca207a41d08aed08d20b3421181a1033a053c085893114ca29ca4b8c01900360102498cbcf17be170c49f89850c36187439d86bd099240b4605886f10ce1e6a23ec3f5063a25dc1c58b3f16062b041fa842708520c745e7864d0c722ef45ef804914e629ac532898b139e26b44cc8cf519523e541a781f1042a036406d893117da176434a860d092624f427e8d9f0aea43844b888eb0a9e17343a1847c927b132c266918880ab24f400383bf018a22a40fc878907ea10944dc805514fd26e64dc893d800e0efc06288a903f21e24212893d155e01545b04d6183d2056269fc19d0845340e1668ac78342108a49ec0c507ea0c744bb8007018a1e24094805107160fd418e8aaf179e1d1c5de8a7314d629944c589ad19520d3c109821501b2036c8fb8bed15862b044988bdf0bae18243558ddf127524c667a85cb0da6261449888c90c2e1cec3d2910a83f3109400381f9127a2abe1c6916b018907e60fc80c507ea0c744bbc5a51cd909ce25f878683f303141fa800704e607e44aa8a7f0ca22f3c1c6897694ff2d845ad87dd871a437a0fcc42503f245b449e41f983f218e48b68bdf0b4a1f72519c83b0f391f761c583f5063a32a41a78213042a036406d8a7314ca24ec5a08ac31bbe1aac67a8999167e2c0c5a08ac3158210944088ddf1822079c23381a310da056c39a83cf0d7a232441a87dd0aea26142e688ea927744146054273800e03141fa842504e626e44dd893b21be24f24dcc0c50b4a0e2c5439203180525564aa917e92ef2f3c86f8bc892ab0e2c4c58d8b150e224c6014273800e031421282731276255449ed1df16c124ee1c4838d08ca07a45b0466f806200d43074273818a0e2c1398955158509ce06285a504e515fe3d28c0a878716d470a4273800e1e240948051071603141fa8425063a32a48cc834f0426085406c80db078607e48fb857f04e6441449d86090c161aac3538a7300f2299418b84670e3e1cac43b866f19fa16646f0493b83f20e2c2eb866f14a6329c605466f927e2ee45ed866f12631b4c30b803d0996133459b91888cdf0e2c4aa8bec84e71e246ef86ab04e507e61c581f88aff17043c483f5063a47dc30486ab0d4e29cc6ef807914d6299418b8d8b133233d423382d70e560a3443b83cf1066329c464866f17d90f0e3c48429084a16f43dd87470a3e2c8c573857f0ff620446ef8273078622bc5e6869b03ce29ac5328bc50e6e26d44d98cf50d7a1d0c33888c90b0235aa2bfd10510f621c43c083110b321d2c42d43c395ce2c8c3c484250ff620446ef8273115e2f3434d81e714ca2f1439b8cf50ba21af447588c9106a15d2062c31d000e0214062811317a20f0c1f78cd10cba190c32c8b6317c22efc0728e6d0b86263c68485f3094229fa1e1c0c502262f441d18b45158a2b1c5a18b07084a0c744bb846508c60e2c0e881e7062e01e42a680e519a2190c32c8be1177e24f42e18e2b145a29e449d8cfb1b3a27ac2f98e6d23260d4439d84a1078615d41098c050afe1b6c4dc41138c9e3342062c113018923b63dc877e82273cdc89b81128ab71eb455d4113883a106c7d58dc31171031618e80c519a21964321865d084a3cdc66b8113156e2a4c5558aa3043e340a089c1131ac2230a089cdc303ce4322062ccd10c9e3102042c31d000e044c47683ef018a2c1c5a18ac5182e0e3486d8a5514a6367449f834d069e085406c808517a2483406f8b630cb619140f483a115da2efc5f0814f0b86042c7dc861d0db6132c8c44085a1b6294c67a8a5b13a2358c52a8d9d010a0e343288b6303e228ca062c3ef063a031420e90ed179e156c601821f16822b0c7198c4f17da30442e2873d130a28744c38e6d16c2196c36bcca51779156e5a08ac31c8d04c625e8e6a818b0fbc214831d071a436c04290df14aa294c6ce893f19a60d341a782150ab604c407280df018a2bdc55b8b33166a2d6c20d8d110cb619140f48fab0a9a16ec5db8bd90e6a) (ReplayFast.packedGroup 6 0x1fec7ba435780e200540098011226e28f4311896d1172285c3fd882310262adc55f839f23b22812038c0150026004489b8a3d0c460e2418d807111be238c5228ab30d521a645538a010b8a412c55f835710462adc893c73d184d0d5e00a8013002244dc1ab8a3ca097188c00a8013002244dc51e881306af22ec1ab8a1707423c5c50a41d590263fc2038c01500260044311838906362a345428025209629545298d9919f635046ce8071154e449c55b81d5148a22b445882bf100e44ac8bf87650bee06341a58e95153643a41d58217140945fe3118389063641f488bc351222d45de41d9070a25733ec4f5875f0bdd075600a8013002244dc51e86230712412c5298071154e0c6c0ea88bb07de0d5c50b83a122fd07561c48015002600448258a551a82449c55b8a5306361fec4098abf0e7a26142e28a010d322acc1c480150026004489b8a3d2096294c67a8a5d1426126418d8a551a82449c55b8abf0e7a26142e385c91b323a1c76987691d6217b40ea839f152d07561c48a8d150a00540098025002223f410b821d1536452c47583ad13c228542d381d50e31449e4438035002a004c00880330f0a1fec41188ad1489412e00a8013002244dc814c893147901c600a8013002244dc51e862307120c6c5468a85004a33d48148071148a1a7c8bb86a9140223344648ab305d2412c3fd88b72256204c55f88930e7a20d452a8a5d130a366488d8a130ba61c4c0e881ab08ce30b418c88eb140a085c3b4504b802a004c00888c5071222ec7f88357153e285c1cf813280e333d44448f9b002a004c0089137147a188c1c48887006a00cc454889314aa296c52e8d8b1a82358c50988ad11621fec15f8785156e1ff44038a1b224e47c4464904b002a004c00880711076282a8f8c9b319ea22247cd8887151a2a140128833118e0ba43f8852323e22acc38984991f6647ce0d58c4ca3e3005400980110c721a545558a0123c3172c338512791123e6c00a801300222334465883300e2412e31c869515561b4c5004071910e1fcc3f8803500661e1455b88891f36188c00a8013002244dc51e806f00e22acc82586c90a86008c31d863f154616fc50a887710e20c0c13f8311140a0aac82f832b043e285a814c8891f3600540098011226e28f43118389110e00d40388033084a114c46688cb22ee20cc522889314aa350445687fb0f0a21dc4398ab70e4e14543fe904b0b7e40a450d4623802a004c0089137147a0ca450b91cd1596188c52288df111e29546a08a73224d188e009801500220ca43118a47239a2b2c89b8a3d006a00c4444860d22ee1aa455988e3111e294c52e8cf514262334389842503a211a423283190812001c54f51cd8876004400a801311ae470e4218a0a9adb26141c78cb68c47188c5658d6d0876235c46c884b109221847fc80a09adb188c56585eb1ada470a8ccc43b1a9d35b60368071117235b421d8e2111ae466442586b50df202828e1d1cd110e00d40198785156e188c5658013002200541948a17226e28f4037806d23860e3454b8319066210ec2118462a38700540098011226e28f418d889514aa36741a6821f238547363118acb0026004400a8329142e0fbc45d8a4507ea280c21a8fa111ae2364232884903820282311c0150026004489b8a3d0652285c18d8887006a00cc31188df148a4734502838d23c21e1445d8ab707de087c8f5ccb30699478600a8013002244dc51e87fb10262afc89591d9871a475e10f91d38e7a47466788768a39b005400980111c55188e00a8013002244dc51e8329142e188c1c691c3952e38ae8e191308c47004c00880150c4638ac8e1c7b1141538ae0098011002a0ca450b91c314aa36746a0831b110e00d40198a051c560fbc1a6821f156e1e143fd8823115e2912715c013002200541948a172386295452d8d630c4628148e68a5d1b26367418d846b03a2474450a80e51c560d4450c821f0f762ada8e8c013002200541948a172386295452d8d630c4628148e6846b118a47428e6cd9d19f6366418d8887150a00d40128033060621ac3c28ab7043e0d4413880e501be41f44f58267120e456402646238026004400a8329142e470c52a8d9d0636221c018802f0c462adc8988a05043e0d341a883ef01ca2a4c8e681e908ca0de40a751cd802a004c00888c5239a285a8e8c1e9239b04cc89351c5908a1e72898c02f006644c28e1c0150026004489b888f147923f610f88fd112147060e681c707d135b6036807118e635b437b86b4a333235c46c884b1092462637780a0a2ff483450a5177911200d4018801500260044306869f0d5228043618ab2a20f212c88351758c8634e28b9c73f0e82239a8a1c21f22860d4280fc21f203d454e7108acaa03f1284652835110fa407a8a6c8d70dfa1bec21e80a0a28b00c40179176a2630c6414551278662280a891d17306a1445e1948a9aa21734dc55d437786ee1e8a883c849014143b63d68a0aa1af039c869c4a309363112866c98514c943262c98690a16700c401781dd0232053a858c63923b13b8e1108ee2a13724fc4c2861d0c360c8418f846f0b06426a40ec81d103601e2843c0fd06cd3e5603a807310613d3e3e28520883f107c21080789b0722ec45c87810342360a79bc41108263eb403c856d11713cc62e28e8a9d3b05cc3484e498b86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x445e17e925a9fa7492c55b84a1242e2264769ca5519f603942fb4e27a4962adc5518aa70942485c00a8013002228f444c8a5319ea295467d806d084a10bc21b8439087605f40508acb119a1af47138a452432285c7698a010bbe1a3434c92850cd53b4e2e286c30be62acc07286451525389e90b889914aa36649258015002600447698d5d140219be2e28f548267485c0998015002600449528a3d1132294c67a8a551a822c3450b866f1f3618e45598e27084a10bc21d8a9f1596233436192a69c4f3e6c31c80150022004c9508b0d00e201b41c0837f024a18940f588d91ac2291491d817f14962a7c7e980069ac33cd4232466f961a485c00a801300224a9451e889914a633d403892a91ac219bc0859289070119be9548d61156642cc00a801300224a9451e8aab161a285c90b889914ba284c529893f19ea29546ce8d411b162a8c038866f159610ec1bf928b1c4e28026b0c6511ac1389e21d88d90dee02841308aba8cdf255409485eb242e492c55b8a8d150a0054009802500224a5c500923b148a2abc88b866f0ca22acc36490070c3646f487888f51102173c473892f0432389a88bc0110026005491d8a4524962adc34a88ad1566201c3649116a45300440098015252e280491d8a4500e24aac501842f24514aa600a801300224a9451e8aab242e2264529893f14aa3504038929f2552042c0938afd06fa070c9568a4b24522912956c013002200545868a17153e454c955c0150026004495392978b964a5a954c015002600449528a3d161a285c90b889914a633d452a8d4100e235d41c08a9f084a10ec565928f254f280491d8a7314894a962ad8132a547004c008812701361eb4131529f80e20044915c37f070610e4093501f843e407c43f8ca4826704cc44f8ac2826748ac038803100664a0c551921724962adc44c8a53127e296c4e88d6314aa36746a08d99002a004c008821f25364a7c250849f148e04cc3b48abb0e7a4a8c50d8aaf254a204c5224133a4962adc10f826500e21fec55d813307020dfc123826104d20c0c8118469037a0282099c33b085e10dc21c843b153e02845658845252a04ca952caa3002a20ec3a88c1d0f3a091c134826d060601247d892a115254a8e9258ab7151a2a1400a8013004a004443e887f0e821cf41a683511576286c0c68c1d1d2a132447380db016e2a4c30e8023254318fc8a2529fa4962adc10f80150026004481f876b0ff61cec39e8abb143620ec60e879d0992091c27d8269253b167c1818874a537125c39f876aa5332a140128321063e239a6bbc10b1aed4a5e369861aa52b16d443845a99b3e16a2949c071088a235c1bf88d905fa4622948c10b084a0e02947c6d311994a3690b8898a517172c35f861aa51310ec942c42f153e2acc9428006a387004c8e1926ea45f166c05052178712485c9178ac2a50f1af446c4b0d80e22c32498c7b512614a16038801500260044212843b159636dc011811d070609645055217802a004c008921714154a0e1b48a9aa5031ec412c8286a42f0e2490b8a970f6244c293fc5c30c3949f632d8d60a4f71a2493cc59b0fe149de0d581ad119949d61d09273823a35d2938c2fb04c549be17e82629d6701c401880331d65492e01a8033249549b61d081e908c149ae1318386a4d30fbc2048f73153d499e0388031006649961cb8368a42f01c41c4838d242d498e0728a14a4c315dc2d445798e3215e42d3525f892a31128c4c6ed2311247606f891ca0df18fc837525d854e0fb28e1c8572385496e17a87f2a4b30a9c22383ec933f086c4cf52578db6133430b52558e7e23ba929c13703a21cca4fbc0e513ee3a328a1c0e5228548b632e922ca4a31f1c898524f908e0bd43ce4ed3956e00540098011157e1ff4769524d906a245a925cabb24931e9471a52478022004c00a90d91489491640388aca48702e40b15241912648fe785861ca47b2a9c0088015002647cc500523b806a00c434f92398bb2183291bc6c3119a19cc212923582b60f9a919c40111ea2692918c76313d53ba600a801300223ba445e8a010d5247cc55351dd802200540098a470ca247727cdc5d71f3548be2ad889ea45b0eec6b0c031005e3582915d131152d48a679a83e6a44f0c4423352238b8a488a365c6cb0d8d0ffe47a89a507fd489637788d8a44703944c7522191ca224a90fc98514a5487621a921b88120f9290cc071006200cc20c836aa42f2c3454d521588060f92802c4292009484e00a801300221a6450092118b8a17c2907c18d1de547ce2e28f16a3872164050517f87ea22d28a5c255086e0e1288bc499119223345468a85004a231c1748fb323e61c4a51cc5430141188e15387f286af0c6c61340718c460054009801100e22b2c8e1835686df172c613435786de235a038c623071200540098011226e28f418d8889110e2a345428035004a00cc0388a39154e0d5c52288df112629546a08d9d22fe1e1455b9117152e0eac1db8a17142a2abc072900306a208648a55117956e00540098011226e28f446f83891126295418d91172407350489588aca22f00540098011226e28f446f889314aa36746a08cfb1b320c6c45688b11012201c90187650bda445a901c87d151a2a1401285f70ed6063410b8ebaa3e31e94505517f802a004c0089137147a291446f83892097) (ReplayFast.packedGroup 6 0x1bf4883914c952f0054009801115362a5c1cf8e2a953700540088013005e475450a802524962adc1328a9b147a0e445558acb11be2aec52288950c72190490c8a55154e2a8c50b8d991c4f039480f4aab8dd210ec5558e27220e236a55dc0150022004c01791d5142a0e449258ab7004a00c446f8a45112a48648ed8a55142e2a9c6ce821f01ca0d444408f1695571ba468c4a9b8c86442a2d2c7c7114d02162d28ca8804b021401283a115252a363a888510c452a1642688d6804b021401283971535017e024911124c21402012c015002600448e18a47004a2a14535924b156e08840429217002a004c00883a3073e28f4502889914aa296c6ce8d63216e280c02f8aaf1489017e217807100da004491d8409149605fc0e181bb070e091c02f8268950b021490b8015002600446c583a3205128e60e1812691e7070c0bf436390be1cd2096c7b11b75009600880150026492c55b8abb010a485c5468a85004a0e8c1cf8a3d140a087c44c8a5514b6294c6cc8d411b3a358c1b18355069a3dcc070887f1102280c3b4876b0ff6156474a9299253628644798eb714361d4441d87af20e21e745558247213604b413648f3802600540088a450812484a1b1d217002a004c0088085074628f49258ab7073e281444c8a5b1ac629546ce8d99043e470c5238a8d004a48a41a880e101b60d8c43e87690ed6156423983c59896243c4bf89bd094a01248e4905e86c7485c00a8013002202141d18a3d073e281444c8a5319ea29544f48d9914720d8c00880150026291491d8a0124962adc10f8071151a2a14012903f0ed21cec3a0873f11e623bc4d3890f0802154444586770ce2175c1e286bd15564a3c8a94a39a42e00540098011010a0e8c51e924b156e0e7c502889914aa27a46ce8d411b32087c55d8a8d150a00945438a03085e28e43b487410e7e49146224a3980220054009924b156e2a1c50183ef00e21fec3fe8a1b07ce0f9441d875102b60a9c3f885230cee28040bc8a38a4530fbc90b80150026004404283a3147a492c55b839f140a226452a89e91b32087c55d8071151a009443f8881063a1da43b58a030ff6156421792130ffa0ff450d83e707ca3a5441d875102b60a9c94c929b08e2286433b904f1402136c0bc80a0a427004c00a8011117629128e1d24b156e021490b80150026004407283a3073e28f4502821f1132295467d8d9d06a244c644085f0a22f1284683901ea1bf172c35f86169f37128487745198b7a1462713c0710026026c092926a8db31b644664c5f824a0e1a1b1c3ef248d0b7e21d928682670ff40708354810b01c40428acb08760e041bf813304ef235c46c81cb238504ce13b8132810b04cc04282778f9244c2042c015002600440428a04818b445c1314085810a485c9258ab704ee263452d82df018a2a7a16fc133002a004c0088d75251a042c561913f18be285213bc0850266485c038801500260044713913f147a09dc4498a0314aa294c21783631a8233d41bf8a17048e0b7a713c0850266485c03880150026004450a8e27140610bc6ba837f0216091c62f8a3d251a29545298d4119ea0d8c16f8a1686c701c4018803308060d8a16fd24b156e358c5468025043e4914557900704d2244c4c1830705be0b746464c5f802a004c0088b0d114a285c32986590c8e2a9c5598aab0306317c7464e27810a04cc90b80150026004413b8ac3161a229450b86530c8e0c741fa8aa713ee2aaa13bc08524962adc90b889314aa3674062ca87161a2a6a042c133242e492c55b802f002a004c0088a452432285c8a28acb04ee227c51e889314aa294c6ce8cf5127e389c50a8f9b153e0c748988a05000e087c04280c506a219340728aa69f370054009801104ee227c51e9217228a2b2c4498a5319ea24fc7138a5d1b2629542178d75149610240e192131fb6119213bc13304ee1f145614277a28a2b2c90c8133242e226452a8a531a8233d449f8e2721be2acc9148277085e2a7c3e4800684ef01b40f59145002a00440098a152432285c038838106fe049c9178a9f04ee291c31d8f9aa45f10242324277863a001c90682771e5948a68a28acb0026004400a9219142e01c421c8381021604940e18aab2452060c553514580e210ec710914503960e0286fd2171132294c67a893f1c4e29746c98a5524962adc0098011002a486450b8071242610e40f0837f08ca11a41f7840904ee2a7c86f8a04a42700540088013142a367467d924b156e486450b8133242e484c3268641154e2aac09385c301ca35d42f98a9f063a48c41a85213802a00440098a152432285c099921700e200c4917923d0702042c09391db154e03949099252a47b004c00880152432285c21b80a10b621cbc3548699247948be35e922f084a2332917c071006a00bc008838106fe049c31686e70a32028439290b385de11a2713c1332166451493e8e26a28b01c421d8e2106fe235c17e922e9c4f2acc0098011002a48640388acb250a0e04085811d15564a5c0c18a012476291a099c133154e4a947138aab0026004400a8aa3147a492c55b92171132295467d8fd389423b6a713caa302662a9c00a801300224a9451e8071006200cc71391451fa628526d1c43b1b45389e5518133154e00540098011254a28f40388e270702047450a8071006200cc7e9cfd32505)) (q (ReplayFast.packedGroup 6 0x3bbc4498a5514a6366467a893f0c2e21f446488330ece491e3fd88749eaf02cc05786bd0d921cc45984eef816202bc0568091011e024c1c48eef1622055c0ac80c701fa26c412f896905120e3458a4ccb967248a405980af015a1ea4665851f0a422c9426484930b8648f44fe89dd19f629742f9889301b20e247778f56a47b170c59c9229015e02b430e810b0bde33ec52a889324770e240ab8eef162148c6914888ea45f06d448d522d81fa1822915c76b10fe0d42277c51f09de1482914c8e30f122cc240dc81b09661fc42cc8490a43310bc90b81911871485e1cb8366a4270c6443951af984a46ba8f6c38324e20e028efc2a90fed47361b48365033a47328eec32b06ca476e205840d00f1475e196874f06d20d943c08783033a15b48e6c2d500f142f617486c90306170c0da90bd0c2d472636488e31192185c2c284cea3871d3c3c245d18ade068403c424b8ba2092a8c6c18f02fd462642286e70b3924464f486710fc223342c081b1017206141748911123630b44a488ef04ce058c19189ea90431b0c4478a5514a629747a08f5513d233d450984a309421f8446684990e1e06c41748820a2ab45543578d1118a2458620888baa2ab22f445c841318a1454e2e28c26a29b35ac3b551458b7a193439751378f62442e12b879c9d9b201c76649a987ea0fec21589a91d29168e878870f0e26168c0c58c4ca20f21647d150c9863221ea84dc6952161416e2de8738a0ab00b4015876ea0a7019451b880ca0931d846b550298bb2432472e501f81a22bf2806cb110032006c00b8a149f8722249154105819a04127d6c5131c853eae2e28edc9e6f0da40668c988023004479b41f9802207e220fc011083d3ea600891ec92e300444b84d558022355240ec0111039360e0088d8288fb004423e4e9780223a5a417c011105d3ba6008918c9c5b00447164eb3802245524acc01112b1396e00891609c8b004482d4e3380224152718c0111f85025e0088096960b00445824e2b8022414a53ac01114e90256008809480830044020409980220262021c0110085377e0089048808b00440224ad180222b4261fc011187d370e0088fac9a9300446ef4d1180223eaa678c011201932660088fa898ef004472d4c5580223912628c0111b85313e0088d48988b00447184c438022344261ec0111c652c360088c549597004464c4079802201e2561c01118a1207e008881e957f06840ca83e8957715b42604ab78da62322559c65502012aae00889b11a912a9e0c9817c95471aa445c4a9f858a0aaa54dc419033622f21abc41918ee10641ab88bc8b07065c23343578022160c1d78a3d07560e244d88e33140210647d68a470b8a22ec4098dc31046286c0cf8a09047e1cf41ab836a952f066c0f548a5832a05fa2c1c9b10832160c18c8317117600446e1882315e2067c45e45838022106461f846a8ab71d443d140a18022313a038c6c90e1d01b6251849b188500d62de87af0a3500c630e85830c3500be10e8217188900961cf842f206d005610c831f06a1004e1cf83848023004c0088015141600c401287b31585009654b91cd159600c4036802524962adc0388035005e0054009801111c62acc2de87af2432146c2908a1709b6193432d8aa7142a170c1c7855b108e20ec3cc80a1157e10e439e8387184e070c18e8a4b1405156e0098011002a01b48e68acb004a486450b88e3156600c401780350b7a148432d8a15071e492c55b8fc910e20c643fd8813140a475c55f403180220054009806d0062291c91d8a011546492c55b9219142e156c1c483a307420e7c51e8a15140a225410f804914aa296c5298d9d1ac624fc1368247114a2acc9348ee8914b2a5c012807111c64a2c565810b08760e1a2adc011002a004c0188a4700da156c8ee90c71566229451e455b8026004400a806d2432285c50a8a9b147a0e3c2ad4a9b952e1844038801324a2227c94f92a307021eb4938455b802a00440098a1524962adc0369219142e2a5c0188a47247628042e5889514aa229455986a91dd222e42048813153e2afc18e8c3c80632a8c9258ab7002a004c008855b147a2a5c25085c300da00c41c4889514aa33ec2f992190742498c50b4031802a004c008855b147a22949258ab7152e12842e1806d2432285c0188a15071e2a4e0728895006737942f940318026004400a806d2432285c559855b147a00c401781e9029e00cc502838d19e22a4a019c02f00660c64140837d08d12a4e9258ab7002a004c008855b147a2a5c25085c3043e0e3481f8ca5112a21fc8958a54914b00944718a9a8ab72294549855b1add2a6e8a28aca914b004c00880151d66285c9258ab7152e170c0728d0f140a0e2c88b427781ca445a036c011002600545228a97004a492c55b806d1596237c4708ac31566044c1d19251245a2a9c5868a05142a170c50b838b01ca445c50c806f8cb22292036c277156610ec0088013002a29149258ab724ce285c54d8a3d00da0e241cf8a05043e225452a8d9d1952280c7d0918911b101b613b8ab308762a5c308807100de01b400883812526108c23291df037a049a54dca970c2201c41d1922d19b649441bf92a3070109de21d801100260054522802500e2239456183a324a20dfc13b8380952f004400a801300462a5c5598025226e28f44718acb1c42) (ReplayFast.packedGroup 6 0x37ec3c48e711682199c46f8b4916723b5e3d788431f9137ee6fd8b491dae39c45a08f0511253ce63d3889e9daf37ec5a482df1dad3c2690184a69daf294c49f8a5519f637ec5a489370b862c4430d810b1e1137ee3c489370c2217ac05980b1015e37ec39a86bd24a6232441988791dae3ce4333525394f2362c73892529bf717ac3c489370c2239c433385c302122d146fd9253911e2d026fdca5519f6350459c8613121622b42f787a91bf549462f2888aa497043c36e861a8b0f0e7c7df44f98b0e13e26bec93f19ea35f2635c5e718d526c6119836a926f2ca44d88937168148f653c8a7713e6350491885ee9bf7124c6fd4fdf9b7a48424d8c109168a26c45a488df1d0a35041bd8109168a02cc05880af11be22b444787fb14a633d439a8fdf10ed3c0646f8eef91f222c275ec10306d53a86195836a943f151434441099dde02cc05780ad0f121cd435e923d0ff639c45a08ea10712287c58886450cb619445948b21164a170c4118813166a3af408484a1029e1dbc0858f0114393a869258eef117a3a847388b41166a3bbc45e83ef247a1fec44a8a551b3236746d088131d79492e411923c98431eac61052478906222a91eceef11713ca667b88ca9ddf1a6444b461396721d447778b351d7a39c45a086130e763abc7948b451dde271c768523b89423f4a914c369018e326290ec1d30e25479624584e8a353271c4b64279870e09e41c04fd3911e31c43b54f7b8d3e225a7b5c17b07d53da69088cfb1d093d5e3fe87689e9735048034f299ce22d04309873b1dde2cd459c8751167a3af43fe8eae9df7221c1cf83809ddf1d2459c4e998ffa251273cc6710fa62322731c4850989363e0bd86909997319c53688ac996b121426046138c263d2a55dc485157524de32187888c27184c5a28cb519961d243a58936999732d45a488e3166248a43098b450e7602440478093166a271c45e88b912da0fbc20487fb102625a458e8ebd1b1e289c665899116523dcc322838f1621363e39d876899970c7450e8a27130a26442e18f73164a0e3c3288b10996b2ce43098b451df6221c39d80b301620244047806901261d243aa8cb510862cd448582ad0f6221dc45e8b150ff60fbc782896d243a25a458e821f1cc63dca309c0b3016201a403588a90c262d2459c87510e9220c474c49b196521ba48f246139152237c5a08b390ea21d243094615863a3ca2309c7ad1cf1181e06c8e76864f2ce430a87a5064d07de18f81f6864f3bbc19386130b9a173c440887d0b8248a459c8615166a223c5298cf512163d5c6658a551b322c8467d8a5b13a224fc4d88b25119a232417481b51b3a024404780931b1e25a47b4857b09f6124c3d88607162a03647b54f69959e028c5458c2d123623ac49a821922f61dac1c78493002a03643034327a4522ce459a888f14a633d44858f57199629541938b211dde24fc46688c905d220cc0da8d9d159e028c048808f1516024c92b8617123613242658d8f0f4625a412c8a7f162a23bc1c6821f016e0c841a84d8fa452223c5298cf512163d5c77788cd084a321e0858d2e9363042c2508f691632233449ec4251a5d0c9e777810b19962c8459c9229159e028c545806b0e7622143a48753190e2cd448584c1016a3d5c302888f164a295452985c30942366467d8cf5127e185c4f58f690ed6233426581f3127a23c419346159dde042c6658b21167248a405980b100d63dec4498a5514a6366467a86150e7622143a48753166a242c2608f570c0a23245928833248e3a1a30acccb164248a459c8eef02163dec4498a5319ea295467d86110126185459a890b1eae3f4c59288c910661e6c27385db1b1d1856665922916723bbc0858f7b1126294c67a893f0c2a3d5c464883313622c942e18feb0c2d26c64d88e7b8bb61efa4d8c6110126139c3cd461593622d149148b391dde042c7bd889314a633d452a8d41016602c445687fb0c2a3bc4464461593622d149148b391dde042c7bd889314a629546a088ad0ff6225c49f86c90c2a2cc434a8b25247a124c3bf49b19046332c9148b391dde042c7bd889314a633d452d8d6314aa367467d86110122023c049877f0f02124c10989b112d23da459284b509ce39ec06c860306aa0fbc4604e7b8122023c04991a9211e1b4c73d88c89ed302bc05685c30be603640728f6893631e04109877f0926042c7bd8b21015e02b40358e3b04662c544d88b25097e170c2f9847f01b20544588804904da091c3cf49b1896a26c42ee80f70c1246a444b4f7b815e02b491d4eef9dde2c947bd9229111e170c59c8091011e024c52a8a5319f6350449f861b252e060c7ab908f1662242c34c85ef0e922d14918c4931bf622b2777cf7b245202cc0588eef112e1a5434f8b31168a1b249188a5514ae3504419924711593bbe7bd8ccb167248a47ab924b0c36187c2e0887d0b9e13249188a571066494412c879b162a1d24777525190661e82925c9dd14ba48c27bdcb390f4a332c59c922912163d5c4478a53127e187c30d8fb90b8221f42e78b251ef63bbe914888f14a633d44858f57119a29546cc8eef0c093dae1c68f6a9ddf2c8459a8acf01462a2c035849309821dac242821f042e2c6449e8b1d0656222a665cb390f5e332c4858f57166a2ce491480b3016202b4035851f0a42132423f8493098a))) (q (q (ReplayFast.packedGroup 6 0x8f43c24109928227e2058c21309261e1a049ca551b3a3dca048c39708760dfa047c3ef01b20d9a035c01d04663262034c3371115019e8d48eb900ce3dbc5a2406780ce2c945a04067a35202c458c8cab16922d040848b3111c6184c048808f01262d144478a5319ea01a459e8f6700ce01ac52688c916521af4361908f0bbe1a22035ce71106623ec59c40678212019c035837b0d7617f4193406980d22cd46ee8b38999322c438982bf163b49dc2d140b38d861c3a058c10916622d0419d8f6f168a2c945a488e323522d140348b35021202cc0588091012621dc43d87bd0f4a001c42d8b1d08123322592c61309263c1459291a911712c961bd8f7b112a2c9452a92b199f63b6a7b7ce711ede2ce2953c1ff0f3d184e9538069166a184c8d4877ea55f0cc4222837ea55b1b2430f8cc71b6d4aae0ff91eca5530ca408e839b07054a9e0348b350f4a2ce292ac11d0742422a917c01d020146a60348b350ff6208c8d451c986523264914801d23d946a67388b44a17b1ee4662507b91c222b27bbc8e51ee93cb607e83b106d13b3e1fa88ae9d8b0eac1b248a3877a228a75fc2bb056e09a2738ce711682042459888e512893a963d2879c9c271e9c4514da1840208fa207c40f118133b606c836c96430aa43f94b1591f222ba588cc6719d92b3e67d8d991ff92a2e128837e94f7007408349fb9b3236746d049c791ca223a034c0691671271641e8e9e921700740ff8c988c2b008426243c58e8207bc3b4406980d246645a440af88763932056c7b10511028e4218e1280d346a452d8d6314aa36740498091011e3afc4b48e711682042459888e301462a2c0348b11071e02b458a821f015e21f444088fd1fa60d341a88f1f057e156423980e1078902be59c80930122023c75f8969015a2c5410f8e71168201a4588838f02122cc48d48a551a8236644718acf01462a2c0578b45200e2abc9228a7f121e185443f832111fa23bc94d89fb1641185654580a31ce22d040498091011e3afc4b48109166201a4588838f235229546a088e3015e2d145579007015a2c54922890f14fe087c6ce8acf06a227ac06d9254815f1d744858e711682024c048808f1d7e25a40848b3111c623140568007163a2c5410f806916220e3c8d48a53127e33d452a8d9d1b322b3c5458409015e0d4478f80d901b62c944e388c111fa41ec306860f0e7e099c2eb89c5165219a427891c8815f39c45a080930122023c75f896902122cc447188c5015a001c58e8409016202bc30a8466922b102446140ad816202b459c87b11cad1e264d7842a80d324543c48b291d7e39c45a081091662238c462875d015e02b40348067074204740a78d75020e2c7400e8ea5000d1e2659291a914a624fc67a80930122023c75f89691ce22d040848b3111c61b242e18fb91b6e23246be8a7b036a0ba418e878894f7170c0848b310d9246a4529893f19ea29547388b4111c62b3c0518db7119227ac39e90bc922b46a4529893f012602440478ebf12d239c45a081091662238c3ae80691eee18fc32a8b2916421b248ce8f2d14f60e241c68b15122a3b3c0f68ea584863b1248ac93f00d2173c8bc8883122a2ce408582591d4a0e0c10182429d9f39c45a080930122023c75f896914f60e341c4810916623ddc31f8b290d9246a4529893f0caa2c848ce812919ea296c4e888e3159e2a2c47388eb120a012c7ae922f168a36dc56780b1015e028c21285751d9e1182917d1a914aa35046c580930122023c75f896902122cc47388b4111c6028c5458aaf237929ee0848b311ce22d0447180930122023c75f89692352294c7bb863f16521b2449f86551642467479685eb02520e8453d4f2d82122cc4364893f19ea2b3c0518a8b11020c8418f8db7119235f430d88ef05d248ba53dc10916621b248d48a53127e29546ce80930122023c75f89691ce22d0447188c50eba02c40578a7b1d8a2c54003821f163a0d342178f2c94f7024c048808f12d22b3c0348a8b0426090c1a6835103da063453d4f779ce22d0405780ad064e3c645944a8387ee2a0a75fcebf1eee2d127b1cf63111d3dde7388b4102122cc44718f76a35339c45a081091662238c4474ebf8eba46a24e3c75d138e3afa952d0c71a720402951c01f020142b632990ac9ffb3ff42f752a19a52232a7fbc6c90b86185c7fb88aca53f155c38c49b9865226e294cc3312527177c445528d9b5a3232944c7fd0e7a3adc3b483ef250f084c1b2528583fe08fa941ca79135a3ee2934c28b051207fc1214ef9890e13a249bc6bd1e9923ee05980b10ff61ff443a87a51669225e0bd8e5c8f132b3c051870c8e1300740be41099df2225c49b8b2502122d1405980b1015e1e2439a864f0d7a2d0438486e31692223c52a8a531a8233d446488cd1066109443b84670ff63f52384c937164a1e2431c808f012602cc05788970e6a23ec3844ef9926e2c940848b450f12193c5a088df11f62d2244bc937164a1a5444b493782122d1449b8ef9169249a446f87890cba2d0293ec8cd24d706d430d52699df22d2449b87890cba2d040848b451eef223c05980b1015e3dda933c833084a3232931c5c31ea9496e24e85eea1170e0484583849df3042405980b100d201ac77c8b3910861e9443b883124a710ec5424dfb8876236a49bc5eb02122d1405889370c22) (ReplayFast.packedGroup 6 0x4cf62eb85d917aa17742ed8023111222141f283e704120a8c0ca816b031e006499e8bd719ce166c2cb87a317b54cf644485c1246d23ce2eb88a517b24ce452a89e90bba176c01185d917aa22242e088f3267e4cf403c843507ca0f9c151815b02d6006442488dd0d7a19ca9a3cea517b54cfe1f785d7114a2f64479933914aa35042ee85db267e104c9a2c8b117c14cfe0118d4900f208c48828bda91e7175c2ee85db00461764444888500ea01dc72281ff040211141c388f307d94cf6039829d07ca0fac224817ea31b101c20280789fe71ea45984c938a4e3132452c5d71fe62f8c2ec933f2672294c67a8a551a8217744448885189e2f849a183ef114a0fac1f281c5084a05fc8c688cb119a01d441986bd23424cf42eb85dd0bb6008c2ec8c9319ce151a9a1ceb7115e2f743fd87f310762f6a7f9c5d71fe64d065f08f8518ee10446e14ff3a67e4ce452a8d410bae17742ed80230bb222249a088491096449400c88af08923fca9a0c8851e3a2f743f988151926151c2c988d4a67f175c2ee85db00460a7499c8a551a824cfc5f08dc31f094cfe2eb85dd0bb6008c154933d9e3a2f7299cc8930712175c2ee85db0046222499c8b87071a2dbc128933aa6730e242eb85dd0bb6008c4449339267710bc1bf5339871207fc55053378bae237c6278be09ccf232c6c48e66a66b20fc42080168ba317443ab8759140917463f887f705f220fc6c3406780ce17428e6c0672399477603391dca2ab019c8aa51d780ce475a050c06701410046033801083f3019c0fc441f80ce107a7d4c0671f5125c603389709aab019c6aa481d80ce20728e3c067238d360e0338d8288fb019c23e4e9780ce3a5a417c067105d38b60338e2c9d67019c7594e5b80ce396a722c0671c8938ce0338e329c63019c7184e2b80ce38aa00cc0670031005e03380168037019c00d506580ce41926e1c0671b8535260338d489f5f019c7d74d1180ce3442678c06719e13c360338f0c949f019c5274c7780ce31da62ac06718a931460338c50989f019c6274c4580ce3112621c067188530f60338c3c961b019c5864ca180ce328264ac06719292b2e0338aca80a3019c028405380ce014a644c067191101e603380789587019c561481f80ce207a999c2bf07fd22961f583e5038a229290fc5c3243e224a998c7af108a136c3d0532f80ce184c00b801b003201143d0532d90261fd2995c0670d421a7403c531d87364c727abc73d1ead4ca61688242a64f1d543a98a3ca64b1d343a78a3ca6470b4c1b5497380ce006c4b94f8980ce1bdc37c8f88a643235c8a183869c77019c11c8e3b0f0615b48e6531f99c24a3a8edc06723b54c7603381f9210d4c6e16a82d306d94c6607c83ad15e14c5e471888f14ba284c5298cf514aa350436485c3149a401c3898f170932233493b82e91e894c56033881f0fe5361e033801b1b0d477e03383830f3e477c3ce5313832a4b12809c1cd20254c46304860d0c9a1302987c0670d4e1aac03c530d8d3a1a42985c7f70fe20be4155530980ce006400b801b14054c1e3f887f50eb24c1617b82aaa607019c25d90a10efe1e0c574856f05a601e22d2c3b90b494c062c884870a8d4bfe010854105594bf6033853d00f21a6c0b6868c99871edc66152fb82460e1a97cc22d20b14bde00f8126a5eb216446e48218b8a2082962c1c32589462627285b5231113ee25084faa5e71ea43ce52f182e60faa977c4d90c5d4bb618a8288a5d71f2428f52e98f92418a8a5c7c92295490e0f4873692df25bc74a41b38cee19c40d99242a5cf1f2443d52e5862e11aa971c06710e621c418b85bb1a22310c461412182420252970c1c901ad36fe2c48dbea5bf078439952dd80ce1c940f38cf110ed393612a8e4ca37746ec38952db84a60a1a96cc2610f394b5e4f58a7711a14b5616883e4a5a733d44d988cd119219c417485811ccd4b461d1837e9fdf1cf47f752cf8ac21522966c5c3219b433445652cb9746087c5b452c98d261a240ca817ca58f01cc35d52c5819e05f2961c06711b2477c46a52c180ce005c4b852bf898615c295ece610d261a240ca856b0d754aee12a837ea5730e9c95bc3ed040e098a959c44b25654ad637d885311a94ace42a88d6a447019c00c801b002e2912906c51d0a3e159426251df839232228d4c04f0515452e0278288a2870bf43095137824a18c2309c0670c2544963fe883d17b9439e03386fd20ca006400b909f808601041c34fc591c23f1202ac33b00a942761c59142931f17144c75067871e48327c9c33b1f25206e3ab881aa07b1f3c81e4ee390023b8a570c33515c1415e033819100f141462e2867093530ff44d4405584ca0152017c02b005d01b6015806c931f0c744c74f93918a001a40dc53310353dee18e922291fb0e3447e4f45814e3d127b7c8e522d53c162ed90669df32ae48924131904a04c2774c5d71dd13ae623b909c88f711ec84f4e718b36414270cc847226d37763aa90569b531d648ef4d69909a156a5a4c39f22952d161988d6896831d348734b2d85ea2cb259ec5911df12aee3ba8aba953f080454f49778ea225da59cc51d0b16148259ac0671f252cc670c8b249653136c8274a39819e28e2592c067002e006c00c8ad096332dec4acc259181523ee0338da88c2700644ac437b97a2306c0c18be0864f)) (q (ReplayFast.packedGroup 6 0x50aca128021003a109424987bb0f4a30f425f807502fa1a3c34886bd0dc21704a10542f91ca2ff2a16c88f182150aea12842f013a008400e942702fa01d4a14c7bb097d509601084c30f8a10bc04e801d0042131403a817d2849509e37b868ea84b130c730842509261ebc9f7868f0d221af437085c1187a5086a10940ca8475044a10d4052835507ea0f8f7f14421dac5ff541f94f223344708bf4a83b3dfc3b5903d1722087c5bc541ba7ee302aa0cc45310ed5016a0c9405182d506646f88e317f5505e1d69086a82b30645bf8c151836301c5cb94138ffa23f2a08cc1918362ff4472888f281f31c4820540d9832306c5e98bfd11ca3d52a05c88f1815500ea018c0ca7df1bdc42493eea81323947e95407843e3f4aa02c8e117f1500e57d8bf518162f2c5c7931717b5500660d8be10d922fea9fad3f517b14ffe5fa86c917b54ff63aa888a9eff3dfc5ff53fb97c63b6c5e953f997be1b245fc53f79b5a23326edc8cd1bb61d9a9fac6c917e54fce1b2836b0762040a9f8c73d1fa54fbe34485d9098a130c2b285090b394fb628793eb8aca12fa9f4c38907054f9e34a9144a7cb01e429e8e2aa5e3476c97853e38392070c1f653e180ea01dc2114a1f8bca287a9efc38f1129074e0e98713036e04ea9cbc019272d4f762b2856b0e714f6e18693d9886e11a2056c31901594f5e586841b0d4a1a64525842f02f2118c23383a103d54f562ec90291ece1a429e9c83f10824b029e8cedb0bde17145ea534d80f24d249a652db84564b6a9e7c56b269138762de8e1ca79b0c944c253cb909a23729e4c88706d14f1e11a836c885b02344d7842ca0df03f483753c58e921eac3ce50cf82ba433a9e1c6fd0df6184a7f9c7491fe52aae19a833315554f063a487a926054efe0e3833107da404c16382aca77b01242524c5f8dfa1bec9de826118be221c19993650f45317e130838718be18b46ee53bd866a005c13092faa7770ccc04a53b99286058a9dbc11d276b0e841c253b39096235a9d8c63b25dd4ebe3db84d7186d4eb61868280a757006c26f9064a75304641c2536589c6011262fcc5f070e4bec9b293752746010262fc44d18bd3ebe2728faf0882110c3c553a7a2861e7a610c74918414e963aa87a3108a211c00c4ce5824a33929c8c4e5087210dc9c853a389c61e8a9d0c39f26954e7e12c839f0f624e6a9cecccf02464dd29cdd1df0b0d4e661788876a72f005c00d8a30a72b048c2f18636a72710e447d8329072e10dc9608382a72300649c2538f90a2213c960538d908a211c960495d92ba243a9c5c84311b54e262a2930aa70f0ca41cc8fbea70b138c272801700894e0e00d80170032008a9c0c32907324d2a3c5d32f164a1e2c4428636a6ff09847598636a6fb14cc2ce856509214dee20b81eaa6f3067c0814971909621244b852618a024984282537780f212f430253758eaa1d4c02053739932040c039823e9b2b0e4402488991b2a04e29b8cce904d14dbe1c8804912d54db63ce826116614dae2c584e6a6d319449878608a6cf08cc1b4536590ae2164960536395da055a832d0650bc218da9b0c44511b94bf637292fca6bf0c3c43a535d876e07a40a9535b8b86299a9acc56f26b2119c231819b077601e416483e907ca3f6c0dd83390d3205fa9acc56f059e01e40ca8abf07ce0bb419b881305594d5e3fa87f1041e0aaa926c83724994d561d08d74a6a71ec4864535191c63e4a91fc5c3247e223a9a7cfa111ae2124960534d81f20d9a9a5c259070537f632d83292552047485c8fa71bfa23ea9a4c417082a01e29a2c5c51ced4d069a0868ca687176472e93418d1205cc99fc53d00f14cf62f285e714154ce631e8cfca24b31dc89293389b23194c6c85339917622e4358841ea66f33e45435225845a1e0a8b4c22b06c94496414841ea1eb1e7487a879e914b12f42fdc2330f0914c69128a551a82175c8928be3266e313c5f088a5173a22342ee85db004622244429339040e07fc298825116de01545c3839706ca41841f78415268639145ec45318bae17742ed80230bb22f544528b9d189e2f848928be3266e48945298cf5267207fc4448d31119a45a45eb86bd170e0e5c1b2836903f217e42fd8530a67348945298cf50bae44945f19337189e2f842ec8bd5114a2e742ee85db0046222499c8425086e10e469888cd00322f5c35e85b522d22e1c1cb8fc30ca2490a99cca551a820dfc1cb8a73170d48962eb912517c64cdc44751258bae17742ed8023189e2f84912912514d6362c44885d70bba176c0118889071210ec710837f0702235c12d81cb26794896472922517ad44962eb8c4f17c222945ce85dd0bb6008c44288b1115a29cc1f78b8708761fec46c88d70b36212c892801917b20704119846710ca1e02912d3391096212400c843f24494cf64248018854b0a9400c533991aa235c0e686ed087a0062479c85911ad229645285d7266e2f8c2ee85db00464d047d088e517ae10d446b88d910921bbc00c48a5a67229544f48a5319ea175c4528bd911e64cf41f78d41189e4d1299ec5d717c617742ed80230bb22224442933d267e0f94100829d1c894cfe21288cb10664cfc1f581c502fd4cf62eb8be30bba176c0118889110a01cc99e84251196233441986bd23424c3c99f83eb038a063c67393478862006299fc207268d) (q (ReplayFast.packedGroup 6 0x29dc64687b91479524e2c491af0ee2512c9a39495039a39c400d9492a933177ca455497802e25cc00d8a470de6498c01154958b1246bc3b89347143e524e3dd9472a067179c8198016a91b071404a85e70d1951cea439473097d46be45c8437268e1624a4694510bb2523ca49801f002e40a42cd9441287246baa49c6bd086e4d1c2c4948d28a2524c2ec8425292a144c256948b013228c458281131be24fdc4b95495a3621a440be807500e632d49855493a68e1624a469451086e176461d801b002e23ec02294919ad22cd2a44c01b193e005c4728fd30f92281410f896901fe50fa8d7d1af29121302a47c5d90d121a348d8944128715236730944520d22b54a3386891ce2166c731948980ee4c1a56ace6115aa006c34884c5110a51ce03b930aa0d30bfc8349306a83728c435e8a3d1be24fda2c4c42f0b114a9651e93f71461376e635943b0d11363e00b859318cb179c6c74589917231943dc843b18ca1e943de8ddb097a4a943bd9347084a10dc2c486bd1be207e4a0d8bad272e1b8400341f986520e5c0fc83648b134d1c6328ddb097a176434493d51ece16542c4943b02e250fa903cc0b111e29546c58d41181e2e3c6048c0d174a0c741fa92071d9d51ae46f8c0c9be350bc37093970036005ca3592229bb731943dc8c650ef610ec6ed934728e61dc43dd87bd0f4a4cf4a4386bd086e4a94212888b06360cd4348815b02fa01d425f801b0dc250bc0038c0b1be22eaaa39c32927260e5c1b290678b36163422788769bb710ec9528c650ef64d1c6ed88890bca179ca398a31140628f45238a450086010450b83f5063a237c1c19067074228526edcc650ee24d1c6ed54878abe120425f5473a8660e5c2af8ec328821a3aa38c55f090250a2a13d1871521508e3b88f5ea54b02747b3944499ab335454e4ddb91161a3434480d3287531969a384250926509c2ec945118ca4f540bd83d702e62304a1d8689086210d46ed942328e2193c9528608a8e31c1c582859b0b1a12c4a1fd12100f1508e35e8493287e1b849cb801b284550fe35e943e9bb71af436f86f1272e006c9118a43143628244708ddaa87f124ca31543b9ece120404c4c6591723192965d2cb1701506631c948498cb3194a38942728a24d1c2128493086e044ca0c86bd0dc24e5c00d80172847488c50489731436237c6edc73d0ffa376aa0cd42718ca17648a29486a03b0e5c5314c65a8e2509ca289347084a124ca3986bd2846180480e87070b361634a0c94630f8e1eb432b8877062e113c578943b181a50fca1e8a27132231946038bad16ca2dfc1c58a86a03b10dc378863d0c7e006c00b930924464e4c4b4942f201a28244b98a1b07ea0e3c80e54238d7a52246689422a9171bc400d80171bbd522635e87ad28c5521e8d88688a90b18c467e92c10246137c02254838a1251e2a40c73d174d51fe9ea944123ed51f63908876a8f751049ea547988fe139aa3ac0cf024d51c6a1385d927aa0714a2094750dee234c37194772732006c00b817d00ea51c2a3bc5110aca16faa3ad42728e74f540e294410bb21a242af848128e350e4260546f84820b5aa36ccf51199509e2179426a8d33984635868928d217945228a3128d7237c51e54699cc2124c63586890bca130c5228a3d143628243d7888f28bb31c481e5427a68e10dc45c9426a8930ca470d54279cc25114a0f84250926509ca2e944915aa519c34494658f8a5192a2ed4211cc21a4434788890bca177c2f384c300822c14021851328ba0e0aa13ce6128d2124c56a9426a8d31bdc34494678bca179c04c5427a84e1a44347801b002e23ec91188850b82234c5238a1b14121e8c734903c95ab006c00b8ad5098950ee003943b1755519635e86e128c75044a0288cd14f229dc6c58d41111e51866018c111e3a305aa2fcaa7118151060649440a8bb115439c545ba082306aa24c4c3098e007c56a54218a221594263541f8a1211fc2615347a892507ca109451268d516611782d6a8af1f1443b856509815126a0f942128a20064a24877b11f6006417b874f066608426f8c88f14aa294c4cd8cf5119a2eb46f88b96a8a307340e28e5ca8935124a28545583ce01e2a29c64f0e0d514604d94210bb20074a2885130c1251049ea545181365084010801d098201d40be93d4a8931d64a255421a83e0084a1094490e9e1deca28801902f207343478f670a7a50a2a28c33705f6513e1518210a8935084a0f8e61289207349a3544d910a23041eb8690a8931a3c0bc9346a843507ca1087bb2891512e17f82f70fe55126a0f94210a223984a228019288f0bc417f8876a843008426184bf0e9e1dec03a855f284251160e681c50d1d508600e801911f605f417b869111120842a0fc42f2842507c289809d0bb2007481494410c11504e7c98bab16d22e8ca098ba6a8870ccca1980ff045e01e2a20c19102f9507ea10941f0bb231d2a17d405183250bc60d541f813a10bca108021003a130403a817d20513196470941f18ca2ffaa1fd041283a23845f9543d971623845cb543b800e2e045d692cb283d50e62898608a84b0c746f8542180425094a108535285150de2ef862e806700cc4475421a84a1ee4a10543598862302a19d34928630e5c1b2542b973a170c5cd468b804200742ef868b02fa01d425f85130a1218baa10c09d085e) (ReplayFast.packedGroup 6 0x5f2a54c6e30e5e529e34a8e3ea94b1a24a47809d1ecd528e5108d8b207a50b2a50c29f0926236437c86e30dee3a6c425914325820e1c61e92a5a54a0ccc19a8a3d012e02549828a44a93f300c5e4926317b1527610f93f087a70f741e9549b8f8a131a99cc6e10b3939c62ec93391ce218ca1eec32b07b951163dc9444a92b111c37b801aa91717942428c46a3470a843fb513597a633045f150698f7a1f242604e718de24b0253ac88b06720cdc6ef43dfa26a2f6214fc42f053d0f7619b824087af0cac8d143d5a06238fa1e9c3dd07a60b5a14fc3d507ae1dc41ef944b14ea1ee414f4a758042162473881cd00350a7e1eb83d5053e1764818429f87aa3eb421d83df07ae1dc4a2590690d2a4caca4a81cd14ea0a7c2cd948b0e0d3eb62fe8faca92b10ec1ef83d70ee20f5481885fd0d3e4caca258f5f0f7a50bc212800717562e845d48b69175a2e041c68ca714a633d46db88cb173a20cc21c8fbb2909524e34a90308b13179400f85450b110f7e1eb87b907bd234e0038bac87bf52541eb88d307be0f543bd856b292631140e687bd1af650cc370871d288e006aa4bc69b00f1525646983df039a1b8c37b801b28ee511a469c3d70f72234c1ea90690d3e0f5c34a877b0ad6524c0fc87bd2865524e3d283d691a70f54834932b0d2a0f7c37b947711a552465e885c317c15226196832f1bbd1a0e04b949687bf0f7c2f284810d060f52a38d47117a233045f0547191be2f8c5cb8b7f17a60e34660546597a2498c5f05451833e06841b5544d87323b0a1efc3df07aa41a41eb877b0f7a1e943dc86950d3e50cc2b581f8a86750bc946c00717490f7e1ea83d70ee241a42ec844b07bd41a61eb83d520631eec721501d800e2e6ca158f5488ab115439b4d7b865250ca660cd7b1db50f861cd8ec287bf0f84952888a87af0f541eb8cc1039a19f483483df184a166c00d43df87ae0f54660867d20d20734818932b0d3e180c34a83df0ad6124c2608511039a0a7c3e287c911a61c1c6f88e71254a1cec80e800717462ea49658fd291a7234c89050318ad638fc73180211ce2006a660c3d707aa32fc2888cc10c064a34a26429f853e00643ac9030a89b4cac34f86950f8a1f24a179121108220fc21c93090032001c9ccc32920394a361ea83d7197e14442b5883d184a51942624cbf8ad6513426343df87ae0f542b591f907be073433e86f120d2006c96084c5197e13021efc3d50ad647e41ef8513286d0f7e2ef856b098e46c435085fd27310f5e1ea83d70d2a4cac1ef9451039a51c4383858d2519520e9a48366a8e3514437881cd07aa15ac8fc83d70bb217f431992c105fe1a54a3b9465a2424caaa28d4650f8a5142a32c3d728a212b41ef83d50bb21a7c34a84370c061f24772856b26920f849529216a8a30f542b583d7289b17648d886830981507e12c87a29dcb50bc0038ba717462eac5d492cb0ffa3b929ccc635258a1a4a1efc3d507ae1a7c34a856b09260f7c0e688d30dee51dca0f9399003651163e284c0a83f1bdc46981cd27324d1e9118f89260b006c00c8017193e286c50488e50ffa382e7058e40a35f1cec3d18f7e87bf0f5c2ec83d507be007c240858887bf0f5c2ec83d5265615ac260851107be46bc1f052a586660cd404c51af909244821f0c3e11ece005c2c443e1813a07147b3869287bf1444a2343d787aa15ac730941f284238fc73184c7003e179428983d707c21a4c1ef81cd161a17948d7801b251b166c89051af839a1a6404f870725260de43194d058b863412819ca2518ce342452d8d8f911e2f3c76d8bde87c30f542b584c71c7e5084730842509260f846c781cd086e519400d4d8f87aa330671f85e51cc21a0e00f858987ae1a4a1f0c01f07ae179434983df839a234c37b939900350f5e0ca81c502f90f5621293470b1240cc1f087710ef6512c1ea8683096a51441ef83d71b1e0264a4a43d7a686397415083d70fe6104e43282d687bf17641ef88d30fe60f7444543df8bb239741ef88be87ab3304208841307aa01e42af87f68d070f843dd91af039a40cc2c483e10ee2512c3419347084a521ca49859b00365252341c3e10ee240cc2c491af11a6524c3f9868307ba22fa8d7d0330b120f84a3891aea347476c1b543e1a0664a942ec83e11182104420983d7234601e21f0d445254a5144819928d260a363c2c49347084a0f8425687c528350f86a2885d92362524c348859b07c21fdc3a88b34a88b4a94a28928d260a162437986f7290623eca485305888240ca946d2a528a217648198589268e124c50f8c6b2686397434480971412026403b82a107ae46c446085130a22488c982928d0fe61cec30487c512e64514a44528d9462025c04c9223084a20cc3e2897311be4a32982c43520654a968198589268e1094730944518ca46bc982949311a6166c00d92a5289a1fdc1ea88c0a54b1af426187c51be24a92a49c7f10fea22141f08690a60b0bfc6128096a35f1a24347888507c21fda819d1af292612f4a1a91af292612d49a394510b121dc4a25877b097a40cc7388425260a52563dc801728354c16a4994510b1246bc3b8944b268e1dec25a84bd206639c446986e30fe651dc15582c310ed40ce2ec944b084a3974344903302b605f42a18a0300e6064c98288c10fe62914419883d146207e44b494251336))))) (q (q (q (ReplayFast.packedGroup 6 0x539652a8cfb17b63b6c5e554c797ba3b6c5e64ad594d21eec25f8565290e034c3d28f670ef61dc414f8ad527c2303c81686bd0dc2532c6078c0b298e0c4443b846310660e247a654c78032005c50554a58bce1a2256acad528821a3c3708329072e51ec188887722864164a6e8384a8f7184c960838495ab0ca41f0866715a951ce6759110a03b51ec84d40cf819e01027b3c29b01a629a414f809d1ece1eec3d287bd203a176485d501d813a3d9c8c184e91a4a124c25f8565203934962ef8d24a03b460ca7e942f1a5e4074605540da2ce50328c1c1cb23054fe61638210a66b4fe460c518383861a3a8b3d16717a50a6e534877128e6176493d84bd01a61ef43bd829f298e0a6ca178d7b000e4cd498494cf2306025a14dc5d924f635ec99a87f3299e0a6c72e94a522420b1c18b872508cd529615594a5062251f430453359066210499a801926124e5c9118d8712d228f41c688df00aa338a14dd4e51c8a0a6ca5554c794d251cc25e80d30f4a1ef43bd94c7285e53266bd928ca98f1b9472e94c90376218c39a547394d21eec3b8829f290e51cc3f887f7040e20fc152820d298e53d41c354fd8dca1a3c0dd8734a9f703ec9b4527b8a8649eaa7cc30905ad53de0208043002553d60e5868ea4f3150c93c54f397421b245ce54f186523b12069c8b901a553be34686910dee3d9aa74c889070e184ca74804281a7516406943cd879e0f341708294a9db2e1c76d8b84a8b31be4341c29f11b1034e14f86830bb2034c37186890dc65164a6fc83d11b5334e6698a9881a71a0c2ec80d3187651dc5348771107a533c3f98877062e0c44155491983262462069ca690d0617649ea87710f4a222c069833314151a0e14f86830dc62362341c29f0d06537aa75c97300323d5452346838bce1a0c46c54e99112096c1c346838dee124c34188d7109625cc64f94e791ca488a341c6f70d064ecc00c4583833a160aa72c07302e2025c15554e3a1562cba341c6f70d0553862318467076e3f6aa2ccf6728b21bdc46d54df94d21dc43dd9487097e1a4403a8f61111525764ae822295a32c946ee8ad0a9bb031c02054db87560da2a6cc7f105f21fdaa6bcbe117a22e546b38b6282ef05dc04a53bb866a4eeaa6ac8dd28b21a22a3fc23506c90dae1b3827d06d5516e2e18cfea8b316547b34ad586d20dac22d873894d330f4534829f15aa221444485d90bce38fc26284c31cc201dc3d787c90fe21fdc985883d10ca20fc10082a528b21b94a5c5459a8660e5c23481dd19312b5614f945b15aa15ac71f932b294e130483483170f5e50cc9a4839708c52b56a2d8a6915aa42ec29e8e61236241a428987af28fe21943f694d32866516430454d383c2416aa2cc0ff01ee4d2403c9459012951fe5348ad5217646c43d785130a7a41a4730945b2992397430486e5286603fc07b947ea8ab50bc0034ad594d20a7c56a90690f9201d403b855f296a1a4482180cf003a3bec9854e7387ea0f3a56ad45b14d20a7ca2a883310824cd441f914327a600649cb9223147a2b5446f948f0d7a39caa66c389070951565348f130a221424289945b299a12dca4786092942150ca6794d10e0e416c8909454a9a318cc0638ddea99f1d6415287f2a99b131473080770fe21fd43ac94af055553260b6817728ff51fc03c54c7838605dc1c382070129529603c82ab01ea025aa50c689254a1a42789d1b10f9a20ec789547f9f760252a2dca691d8f20f474d4a69853e124ca508a690b8222242ec85df0bce38fc26284c32842398428987af0f9230f403a947f0d7a516ca5286e50dc252fc7638a3d12e60e8412d8127070d3b1e1c4946b1e9a416ca648ec6a97f0e041bf804104b64b02a52cf7f285e2c1477294c707020dfc72f8bcb01b252fc6018c11182e1ff4741545ba8b65042a3fc68f02fa4b140dd87311a5e3b92534cc3d14d14a960e3944084eb1e343e68399289a09d41c2478d91161e341c34a69a9420a7ca528a69254a144c28887af0f92529c249945b28fe532ea358c0aa8ff302ca5386e528fe124ca5386e50dc2516c7b384c50d2201d435e92c529560c4443b8833228639ce464838514f20e2473954c988be0c449608380a8b73064a2d8b7f18ce296c39c81e91e0e2d92952d4a514d2529c14f84c100ea4a92a62c847295d4a963708f670dca4a943e68691258a2d24a5554c399ea3c92952c691258a3d84a558ae584c20e1a534d4a529420a7c57285130a121ebc3e48493298612dca6294c714d24a9498e8ee4a98f50bca638ba9072e001aa63cf7f285e504ca634a69892653249528ee514d22c1457e838503fe0da430180ff20864f52a64c6f10dea18cc57092c1210a377aa63c397171d53162499410a98738fc2628e610d2201d482192c5038e00743198707013e098c1c294c1872e3b92572d42f092646c426084c300ea4c3482192c501a62b943d894bc95cb1f341c3878d15ca3b92a5fc88f006629542e18d9917b22f8481e8bdca97b302c4478a551b322ffc606903d18115296a5094b50f925294a5394b8a977301c60a8c1b28b630a478e54a5a96a4af425b8493254a3b949a48397294a180c1b34fef91be300c7f78c10a973144c288872ea96f2ddc5d28055171d52d68d884c10ad61a22a59c21f172952c634f8e3ea95f0c4443b54ad8dee1be49a354ab802e) (ReplayFast.packedGroup 6 0x1bc400c8311060220cc4648a771a8251847a68389297d4fa67bf9509293e53947f3888f2a0e30428f8c0d323060cdc342829f23e114468c1928d0d0a034c14f94ef02f214443e491b127de006442582a3049e0c3c1804511a51a00443e685130a224fa445c94a9092652b49f6c84b295d4fa6342829f29a94c166088c172a0e300a946c771251a460a949c6f129e947c68f8829d080a0f92946c0d30d0a01a28f8c6890d1a157c0b98078a307004434280d31bb63df46328a0aa0b3010402194cc802300443d28f138f5e1ec47894ebd871a3d32008c6850f4a034c3d794b5236242ec13a87b10986319414f8d4f1d7a00427b3d3f11c821ff47f34ebd8eaa01a2008c493147a285c04b8a091436281439e821f071a1dac6338a5b112237c400888c29903165c2cd87a295ab097400c46858bb21a1456a87b90d0b034c48a8684942b28f450b8a09140a527450d46859d7a176450a8e610bce034c8f8829f01a6285475e86850bb2131403b827509861f2412285df0a263984a1085c109263dfc6408f67285e41627b3d5051ecd41667bf949f2a123f9ca0e8a1d144a261468494c729da0d04a834fe7a9662df27b3c889110a53fc82c4c818bb2130c3e485e7092628f450b80971412025450294691be2501a342c5d90986144c262807700ea50842f38889110a124ca5488d9294e282c3428c8129593af62ec8a150f5e130a50ac5e711120a7c84f80d30ef6285428985d927da521c2ef86612a0a3d9a50ac7a50ef6179c2ef85d9111209d424987bb097e01d40838ebd1fce28f401f8a47142e010c020802327d2225452a8cfb1ace28540f481509fcf034c2ec94872a0a12fc2b285df1ecf2224442928d20593af63c685e70bb217042498ebd147a025c5228099012a290c47294ea9d7b177c2ec82750f1a124c75e940328193af62ec87bb097e15943bd8889110a034c14f945911b21bdc82c478d922a034a1eac2a907d909d6069829f06560f5413a856b0c064cac8ed8fe707ad09d61ea85d901a60cac13a878d1d7a144c300889b09820da44458077040a1f1c11f4ebd87aa176430480f701a609d43c6832b053e1f148d894b51d7a1bc48c14ebd84ea034c1ea85d90f1a48b414f86090f8a46c407b8f671ac91e36195840f8ee2222a13ac0d3081e0f542ec832b053e124c3c685130c023af48d884c118ca01dc13a930518b64a4c04b82ad24294a4e1958755252619a4993c32b0806505a982c32b0f9a47c47bf9305042608ac51e8a09148a50245215305a9b61f328f8cda9141509d61ea85d90f1a144c06986011d7a46c4632832b053e53f431c8f6704e93af63bd8921897a0f5a3c6c0d3081e0f542ec829f0926182407f80f70f1a24843d291f1236242ec3d88f13188e1d5499380971d7947c61958493096e476c03c83e51e660a74150829902f228f475eca4501324c12490c0d307aa1764249829f081e48b430480ff01ee1e3475e91f10abe4c347ed84b70f9a100c49051f18656476c03c83e5053a0a8451e8a09148a290c50d945d138d3af619587710ef612f472291db23e11e361ea85d90c1203dc91680d306560a7c75e95010f5e46c414d8f670f1954062ec86091d7a03dc916950123621f3402994b521761b84a858097073251eaa85c32b04560064151824f061e0f941af8280aa03176430480f701fe0cac25b91db00f247c61f2829d14153af607b80ff065612f48ed807907ca0a748f843d587aa3af2946c6e120b13af6a8080d309860a7c94687c91d79541e81e8c291d6d3af663284c500ee01d4a838ebca0b30064a27905905de21daa84d49f20661daaa83c32b047e080490a550582f21b9434751839aca0e748c194bea89f513c00c55018ef6034c14f928d18ca1eec25f80751d7b0cac20189891d79529e41e93e4a51b0cac2af8e6123b61dec1f28f3307ae05ec82b82a1053a50ea62cc18317b5034e06987ad18b13d9e8c1812698b3529c0698f670bb229a494687c5288a46c403a80770ad6532431e86890d2242ec8218707003a316404f883f05561fd2a64c5d929421822a55c26106fd529e0698f670c9e47dc53494a70bb21f148d894a0a92753748f654238cba34e2946c29f01a63d9c53485d90f8a511446c91b100ea4c3446b86f90dee212ca55503186520e74761888b040a298a7b3c0d314d22b563e284c294d31ee4069ca6901a62b5434f903095ab29a43d280d314d22b547b39493285d3d9e56a80d30ad629a43bd87bb0f7a390c34a94c89ec31b2c2d14ad581a629a414f8ad520624cac7b08f67109640747c488d8a03b2fd44728c0c9ec30a7c0698a69206217643b88f6111b2222c7c48333066a025a7b0c29f01a629a456a903126561a844478a551a823d8479a8c0c9ec30c5c2338f6108c53d9e89088db0b1a51da7b0c3a120ba388256ac0d3292629a2555c11925811a2e555888a81a730f4069429b8bbe1b7c34440d381a629a43d287bd0f763d9c14d877b053e2b54345901d286629a456a85df28451a2e34586df285e4a341cb832921724722345c4bf00ea521c2ef868b0d1e4b147b08637070e13a404f826295ab034c534829b15aa1e94a809503981651ac60755018f4a1ef43bd84bd1af6481e60794b7240d53fe370872ea9fb19449164ad581a629a43d2849315aa50bca7a54a58d1e52940be54f5a816)) (q (ReplayFast.packedGroup 6 0x9041ec440f896a103c069467ba6561fdc340867a87b30c5c1ec440f8bb2103a049c0110ad6024c417889b8f72526a417c093002217f46684411a31a0fa20c7c2f51939024e61e80930822063c7f180110ad6363c35d81a103360a7c9134411802215ac6c780930822063c41786f70df2377a417c493285e104c41784c7293e40cc3d7903d29ca50b2417d42f09261e94a7a40938dbe1b8c008856b0d3601e438f871d031e226c3728d8f08220a7c249830b10ee20cc55384c70f9236e47d68f7108d24d241f78389012620ba7d6c6e30dbe1b9435e84132976232453b8d4111620fbc7b84aa7831e226c008871d0ad61a6c03c830b10ee211c371871f053e1ef46dc8aa7230536e6008856b0d3601e433f829f0cf5363e20880110d3e363c0c784b50d2a1a842b5829f09263eb437b8db929593eb625684b5285e47c43d88ee5269243b482e8f618652505a6c7c29f002219fc995867b8662391a242d42f1ec25042208c18f090a0084008867d0ad6124c6128c4924f25364419889b1fc6006c208867b261601cc16388bb0d7520be89a8c188cf71be435e82a1161a50bca0688c914f227cc6c58d8e8827519460b4411831e004433e848529b249e400d8c4926560b0c16381c1053e119a0c7c011053e034c0c7841329622c34208882e882715ac20994290989104e33f8fad0cf64cac34a90431c8e0ce4249840f0825410e19b829d07d9104e04b94ad0825103e198840e831f004414f80d3066219fc33d83ed081e0a849958e3e802300440c784810bca1a227f7c64f0e653f8e37886f5003539c631e8e7091371b84372801a8d0b1a147208b908d0b390481f8b7885db0f941768462831f00442408685031e179400f829f0f8a1ee444d84c700ea464244dd4c911361a4448c9042831f004424085e5031e1a22049c0931752305c6018b7b17264cdc7f7409391be22545d58b95180a3f9c0494ee788ce21bc39a418f802212042f2801f0d0a063c34890bb28bd2a9e3d29502831f3f8c34280110902179400f829f0d2242ec8218aa71dce063c7b8942ea3e3124ca5e51838dca1af47b893491816303c4478a5319ea52dc4664fe39fc61b8c37b94770022179424090bb27da006a7f1c29f00221a142f28481217612140808691003e2a9c821818f1fc63dc423290ed0f5e1f241cb9432a1db119487687b129813dc63708f70a1db1f3484fc319073e11827f1c4b5003e12042f286912086063c85d8aa709261e949498f71a44e006a792cb85043e2db2773c6f70dc6377e00d8db9a8ee4fb264ec2ef05ad1fb68ed83e48f1b20e44f891bc8d0b522c0084511853253e2261c31500f10f762c6859b10ed0f668c682d68203179485d927b29b2006a008c0110d0a1444069868507ba3df485d80110f1a040437b8fa1003104061ee829f01a609d434280110fda1e347be869107b205cc85d8c650f721f1426181010b36515c22c8c4704160dfa080d0c70202182464e94528fdb0f74008868501a60a7c3c6833707ca083c623478d8f5a1ee43ad8c4687bb004434283dd0a231a242af94448827377c58243dd853e034c6dc80110f72034c3e291b118ca43b2008c0110a221a14069829f07ba1e3414f80d30d0a144400883dd1b72104c63286912176025c1ed87f5117220f46f844138abe46321eec50911860f746358a3d148a237ca6f8a3087bb14241ee8c65217628f4522809711ca37c43718a4287bb142434383e707d20ce415387ed012a235c6f8401180220a7c069851107ba36e434284129b7336a434383d48827104c4438d5918ca427a6acc8870d0e3dc2008c3dd0d7a144434280d3053e1424008906900ea01dc2af8c65217628f40218041012e026482c889114a633d42e887ef910e0e1a2e8d4a727ca3c949cb4509866e3f8a008cd5907ba14440698275053e124c008873b110e0f941f390130fde05ec2e88a3d142e501c5044011802235643e685090a260f74288868501a609d414f8db9107a235a6dcc6bd2306157c3438e6107ce0fa4304833905425344582807903ce416a6acc7bd0ef61dc41ee85110d0a034c13a829f1dce356419b82a9041208426accdb90d7a460c3438d58a307319485d87f10ba228f450b8a3110663af26dcc83d0fe21a1c6dc4ee78ee20f74288868501a60a7c209c4130abe0cc4209868707da0a84203807888271a441ed87f687ab0cdc1ea43dd8d0a1a242af90691dce1444069868526820a8414f840507ca37ac1ee84129dcf034c288868526820a843b887f30ef6104c28880d30d0a1e3620293408a2322e43c680110a22540a3c6c78d0d0a034c8f88f7d21761af4008851123060cdc946829f09264fa43e48ee707ca0a8c00c86f10dc25044a318f61981a302c44794591efe223c52a8a5b14a629746cc89d119ea284c5208bff11921d9c7e9903d05d220240158aff17ba2eec7b08bf69dcf4fa48348565251a14448f886bd0022124c1f78319260a3b9c9f7545994aa3504457941597fe50263fe8c089dcf21dc4198ee6a7df301c60a950718354fa6288928d04ea034c34291f11efa1a440b990bb0022460c19b8f7f053e124c3e693e907ca0824528829d041e513c03c86f1096e5424a4f94e51fce528c4478a6b1e3a30429f4cf7d0d220f6c7bf941502e642ec19b8493080a01e425b83ef0d7a0074445820b27d2) (ReplayFast.packedGroup 6 0x24fc4668afb166e2f6c7dc81b50e19052614d818f0f76302ca3580110d7a144c2ec8c0d111e29545298a5d166e2bec55c8bb918122e3c6a08cf51426232446682e9084a34145fa890d08260694302860d0e0e19a40a5858d0b2605242b88d8fa31a1192682c6bd111e294c67a88c91066176434a86e10dca181459a831128f9332634a86048a27532c605888f14aa294c67d8d4119ea24fc46488cd181230345dc8bcb171e2f6c17488350b863ee492d81b50a252c761fd91b68a273bcc45880e707f63be214dc7bb031e1af436f942f0536177c28946c7911e295452e8d8b1a82284ca718ab9181a2ee45fa8fb3115a43c433dd333116112fe1fd88b08827233446482e9265622c438982b116390a6e605888f14aa294c52e8d4119ea284c46488cd29c60ba45c7829b15f62ae46068bf50d8e243214dc8cd11920ba4a718aff157a304c5dd8bf7199222b20c7cc0f097e063c2ec87bb0022104c33d829b184a4cac11d87850e9a1d3c5054c258c0a183407e86688cf7302ca178c0d111e29545298a5d1a8233d45098b3715f62ae46048b8f27fe2f6c5fa946d119220dc365890c85370cac2ec801d02f631ac07b829b0d3a08ec1eb44138f76063c2ec92990e9a1d3c20993950cf52a9e723932a94d339741f482d1265512fe0c785d900221a5468e8c6b0d121814306865120ee29a4607946b097d29a69928785047608cc82b8539147912fe3dd87bd01b2223c52e8d9316ee2ee45ae8391009204f40e88403085e3b9a0c7c18f097e29a4201832b085e0e5c90c8c3907ca2a841b3846502f608ec1198103027e0ab417a838494d3500c60744bf8bbe12fc289c3971ebe1dcc55044bf9816177c0c7942f0f761ef428984be913714fc00d4513911e29546a087ed181a22c41f7842f06620f9444d82a304124954289838691370ab417a8387276e144e08585128fdb01dc96346838d92290a25fc689167a12fa33dc17d0c6d12fe31b862f023a19aa14dc6930ac2476c79983eb05ee0ab20c7c7bb0f7a12fc14d902d0b7616d42468173031e01e2289c513171d103e6be8ef8853712fc2ef87bb05362cf4635840f0c6d144e5bb8bb917962d740728d948a2316d489044bf8d2e1a6c03c87bd097e063a22ac5b508a9063e2178317231a119c198926d03c2391c1f29475053a0b140c78386897f177c3dd84bf0c5e366c59e869302f6103a25fc697231a10bc25f4413967a37a4022440f82fa4a6214fc2d107d105f63a6874f0081004613a87ad0021024e1d78a62802309d4049829f27160042069c5e5003605e434940118022034c34f82750ad6104c33d40d384ea024c008829f0826103c0698f130ad617942408693032a007c0be81bb0cf61a5425687b11dca4d24876440f8022024c14f86830bb24cac28886811c8e103c44385128a231a0c2ec80930d2605e413a80110ad6104c8fc8695285e0a7c99586030fda124c78987af0f6252d40108241231a0c5c288801b108a16742cf846703a2226c5bd8c03182e2fe46088b93043e1c647ab8a211421226e4478a5514ba3664509871917e63d9c5fb4683882600442b582750cf71ebc2634513854219ea209c7a504eb024c14f88d904e90abe5e5926317b509d613a82af1cc200442b584c50bca024c2098693003e1a94289817d01360274586868318920b1c45d4683a84236e2289c01108264584586441384ea00442b5889b04ea0abc008856b098a179400f84c70a2650847308093257a1a4c34d8683053e00442b58275055e13142f28093082639843498179154e006c42588da882700442b58275055e13142f28093257a1a6c7308693003e131c289942108261a0e0be81bb0e6d104e34180110ad609d41578e631cc213142f28093257a1a6c03c91a3098e0a7c24987c9231a0c5c2318389072e3dfc2099471179e2dec6018bdf1726087c6824413882640cca0e949e8d0700442b58275055e398c94c42af855e00442b582751135063e0c78262855f30f415744bf8d361ca44058078855f024c34184bf14d212042f280930d26007c008819502fa06ec13a856b00f211fc010877b053e0abc6128c4910ca0b1c23342af8d2606540be81bb013602742b5807909260abc42d8d8f062e11a416b83892692303c60583a1112a295467d8d4129ae237c79a4d8f8ad6065435d8079258a18d439391208ee31cac23344bf8f721dc494c82750f76521c008856b012612fc2f28693032a0a7c6c74ddf8b6a4ce26c7c56b00f2124c18b918d08c60e246058bcb19822f6a13ac093053e236413a8093002215ac3dc9445003e1f1465a91b10d2a4cac35085d90d26363c623817d013a026ca3b8db990b644823f6c3d706560b143f64d8f84ea1ee43e291b10bb2024c34980110ad632d4a22932b053e309462494d9107e2194163801b0376119a64ec83d18492a9e42488da84eb0a7c13a809311b109d613a8093002217f42b58aa723f250da553c2750ee212d494c80d2890b01140208634881f1a4c8218e47067250ea13ac0110d3e103c34a942f26561764049829f092609d424084ad0d261f3455394bb181a302c4478a5514a6350467a88ad17fe1ff45fb8bdd0d9212146db4aa7862e312416394e084eb103c00886950d3e50bc995856b053e124c069827520d24634417833107ce0f940bd829d142920be8c682a10a12))) (q (q (ReplayFast.packedGroup 6 0xd74011881710d233c499581f907a6001c5d28173080e37121e9d32b0bb2145407f943883f3193439c819723ed008e01181490f9a410c1ae8897002207e45bb8b05000e2e3c5d2838d1122294c67a83d2960b30345fa8ab915f62cdc0088e850ee635045ae83911122294c52e8d8b19ea284c7d988cd084a481c1a48ba4905f4634217868287a723244668833084a225c8c691eb07a620bc2848887067246ac9a187f10a8a2c120fcc011029233243e6402382921f34821835d112e176435e93e727fe18ec01188172656398482b8608804705243e6904306ba225c5bb888f14a633d452d8d6314aa350435e93e727fe18ec5fa86cf0d9a30342ec801100462e94a2a91bf0ee62ba45ae807907220ac445688071df249e410981f88047004435e93e727fe18ec44b85d900464634432883f10822cd47118630912f205429e85b9096e1a742b84683866247aa011d18d0d7a008c1e99343062e0a847dd946e87a746349959135105e0c5c1e940238d7a476c1959135143e225c9a191ab1f761a0c0115135a6560a8494687f486bb410c0a487cd236a2ffc61e8c0d15722bec59b84f106ba223c5fa8a5514a629746c58d4119ea284c7d9907b1192233424c880710120ba489a435d911e2954529835d2526350467a87fb10d6217446688af25ba3a02949c5bd14a60d7467a86e50dc2232459a8833295d361e00b8d86a51b1a041f55289a37e438293dccf1287d489e420831108624b742335207a3b60cac8f5c3e707ca05cc62451b5987a460c35e814920861f342788b3715f62ae45bb8bcb181a223c52a8a5b14a629749038cfb1a82358c67a8a1317ea4ffc83d86cd0d9e22c4403880923d6489c93c8391236a2d7293cd157191a49b616e82e504d1489e10b87650bee3d540c68ebaa3d72bec59b891723d63be2903c6bd06bb294c67a8a551a8216f48f8835d1066219441f8841191a2cd421281e11e6a119a8f8c815002246428f5c9df0316169c38c51b7872e0ca426c84d527262b84a5f435d8b7a0d7440b912086bb01e40f3835c98930a8403c402385423eec6248022a323205429e86970ae1460e0a48bfea2c31564456513580ca312c4f28c2d0b4e49dc38b4cc98bb219346644da1858a368233dd07b1f660d2433d5043a0863022876d20f116141a625188070ecd410e0a48bff111e2954799903d987a3032819cd991a824a227f1c329072e4a227d6c1e91c393dc62de86410e5d3dae4e084a49ecf087c7ab4f339a823c72789c3970b7621bc2da93492726118a60fd3930701052661e8148946303dc91c47738caa1dca3bcc11500811dce2ec8c1e836f0654349414982921de43b9874b102206dc7998785047608cc98585451e2628c27a8c04916c93cce60d87bd183220443bc8b7f172e2eb41fa831d0e961e141c6821323d53c4e2f38f5e836f1de40db877310221d2c3c2823b029208cc98585451e253ca604a8097072e51ea789d33d1ea2282a28ac5d901fe14520dbcc0b029251ac78941ad836e06b2789cba5111e29546a08c0d1dcf29cc5c743cb87ea0c741e54ee5871a0e445a64773aa061dca0d6c1ad02751dce60787731819231e2ec869529f91dce77281491816223c3dd8ba514ba284c5298cf514aa350419487bd177230241cb87731e2620d441b88b117b60fbc1fb83f906ca0d9c11d8233267a231c46686bd0dba4ffc77c8de90a9a415c34648c787f20fdc55c8afb166e109421488c721c243c47738bf49e272f6c64688c9084a109c21493ff0db622c4773c3ef07ee0fe41b284651df208ec0f3854d00f11dce19485df1ebe1d343a7877329264f223bcc77904e93b960a487bd2a06481a75ec40505920f920a4c149104a35240b98e63a31a37161988dc49cc34cac72e4df18dee31ca547c84910ed16be2d78876829330f40a44687a7fe51b22e8c3391ed51456995860c882705ec6358e4707ce1a4c9958de90342158435d435d9bd21cd428a87328293303c0a4874b0c461b1c3de8011082617444b98179039a072c1ea82630d0e3ccc1ae87848d0f07343c2829f94a20a7c11e45d1882605243a586230f7a0044343832b0f0a08ec11982630ba207340e5901306bb0d741c245d18d7a1d2c31186c70036005c6f8941b084a223c5298cf50ba205cc2068f32947b0eb49a646878e96188c3638a8f18921fcc3fb88330d0e28f40e6833107d928f635e8019002e25a46f88ebd1409104e0a4874b0c461b1c3de8011082625cc51e832b0f0a08cc7314a3d8e961b1c31189730f0a05e45288c49147a08f422183d4947b0b4411883eb067228f24b9c01712e5104e0a4874b0022104c3c2823306563984731c8bf0bca179c04a4e618e96188c3638b34882751ac0a4874b0c461b1c3de8011082529a621288331e51104e3a5888f0f0a29443f987f710663ca42128e61082605e444483ec882714f45288e6102f2104c3468a69157e1aea730ca51003208f41688d128c4721043114de98d2e525a6dcc6452485341696a823c8d8f150c41f87f0882705e414f92fc82930524607429ba0ee0fb20c7c42f276905260c787bb00220a6c0a48c0b2996104a289c431244d104e35e85130bb22cdc57d8ab9181a2ee44478a5514a629746a08cf5142634145fa84131849144e19d86bd077e1b1c37086e517962f6ca058b350b86294c16c8d7d19ea) (ReplayFast.packedGroup 6 0x2f5a9e7cbab11ca2e829e6c5bb26914c4e34493130d254d0e21e9342a76b08e4a2653ad832601e29c4c3ab29054d3e1898460a68711344b95341889623621aec5e706b9008e011933d260b1be437b93051d3506ee0dd9440a67f08ec9958c24a67b3884011531d92d20fd49844e5d86524c7261dce5d24720714a2041b78a864cdc0db8c3a94b3150c52c4cbf997e523a99bccf10d8d4c96226844b1be225ca986c33126194c861c68a86a61b11149a79320954f006400d8a088cff19fc553530590962cd297ec1e70e694bc61db8468a5c3111c1e98096a5ab1b8c71041018eae1514080451580e61452963c6f311a94af608b8040a53341dc9ea529397020e3c5a7528d961a0c4c231527b8caa181252cca5903f148b6324906f245a12b4a44522da0de46d49e79416849f093c9d6421185520842903c19703320d9a8fec0bd01d547c6785888ea3d7230c23581e318a1008e0118c0ea36b195491651aba1d24f3447351919b323a1a8c1c33707d509ee434827b18a137ce0e68df2a26b0bdc1f340238046302a853c31d13094246202918d1bd2403a82bc31110824b72821c0d91de53eee21784669dcf1a7c63bcc77214e22e46288f0d03264f5491c4ec5873e4f6a75dc65123f93a8683b92389d3b32cc7b94e319056106c4614c9f8036327a545d18d0862119a011cc3d0045290e6cc8d9d212227aa505c01d0205008ea3580228e5b0d140194023987a008a38cc39f0af708a457094f685af2e7418e8b86855f2e8418e8b8a84ff02ac053871882930e7c7064023981605240118c0d14862ffa13acf3314a9008e0118c0a84530ccc545402382922ffc6d6802304ea08a446488cd05d238c44478a5514ba350450994e315f62ae46068ba517ea40148df8a8321e23f12011c229119a23244198023084a15ea13acdad04ea09fc1148023119a109446488330bb20c6416b88150a7a4c343fa83db29c109d613f82290292008c6d687c90bb21a5413a82af1192233441984250e5a282a13ac27523623a746784e3180461f245dc4d5da31a47aa396c319231a119c39681e724f5282e2ec860484ff09fc605457b873e0c643e482af08d2118c0f381e103d201e493d805305a216d414082550c2509fe3e782290292008c3e4827f166e2ae45dc8bff179630345c7888f14aa296c5298d9919f635044e88cf5155e401c46488cd05d21a0c74a89f1107216142bd84fa8d073b3443e925a8cf70d142f942d7a31a1a0a13fcc0d04fe08a40a480230f9219ec59b8afb15722ee45d2888f14aa294c52e8d4119ea284c54188c9119a1094174842905ae2fd42d188b08cf70cec3e48ab516662bdc5db888f14aa294c52e8d8b1a8233d450988cd084a0b5c5f990f10cf50b5e15782d6912f2a0c94442d786320eac9a48462855f16ec8f8427f981a008c16b822902921f2413f8bb9179612844478a5319ea23244668833084a0f4c903807527ca1d5c5058897055d09fe19d8ab516662bdc4478a5514a629746c58d4119ea284c4668425240e153440a801104fe19ec5f942298452302a534c5f70bde039c75d42d7902e0b5a114c14917fe30341148a43911e29547998c088697241c4f0804b24c109f604c854884530d2c52180110d7a09f41148c0c84fb17649958e610d1214f482b92388453223c1148a551a8229a452182290d7a008c13e8d5d0bce1a343448171267d357652a8d411d4222c41f78a0b04560cb4762436b9aba006213ec0230452290c52a8d411d421af471888b1065e0fbc1b5853d00f2067c13e945086d70cbc2f3869301920daa13ec27d06cd33b61098cec9d4300843ab93889c6329546a088b100460fbc505822b065a5144196822b27e5357642094ce9487303411480231486223c52a8d4114d33b9c5d24a43846a01dc9a494f08c470edc2e8c1e908d5104e3ab854514b10f660f08df4845308a41a5c88f14aa35047708c0c84f7066439a42298d7a052401186230696301413d81f9111e29546a0822884f705241a58c0500461f2457b86bd0c4600444478a5514a6350467a827b07b24fd445885df07de08a49a0841305520a9c5048a4302f61aec29e8692882738c42e886bb1412102e29e8da8845301dc11443d994aa3504602862304fe0f646f4807918d64d040b9840b14110f663118229854222c41f783d90ba208a4504427b980a1af431182d704f64fd445885df07de4d0453482a9054e28240bd86931aba104c29e819f00f10d2e35e862300460d2c0fc82a1181a223c52a8d4100ee22c41f783d90ba208a4505434b80461f244478a551b3233ec6a08bb91796303425088b10bde17dc1f780d920fa084c1a58ea1171d290e0cf81730d26150c59e8413142e291c5218a45012a010498b86372705104e19c841325c2005a718c17303420cc41f546238eae1514363862301a5342e0cf836c94d30cac53485d107ca14f42128da90fea29144198c8c94d30cac97880788817221415483d514d21fca13dc01104f609fe2dd919084f7342c13d827f23b90b5e205831505ad342e19591db05ae01e46f48173143e31ac1f582a90082010c68542d7854208d416b40238046302a664cb0d062e4f5a582c1791c8e398244bc5df02f60ce42098d5d07da1bd4153801687a71d6419b8e3086bb0ce420941f9a6564d0a011d18306ba313c0a487cd2086)) (q (ReplayFast.packedGroup 6 0x2f2c1d78bdb0b8643f46878cdb19a22ffc3e28bb90cc63f0c25092fb1f4e0fbca83870713aa302299bc9f30be127564ea8885266d50f69f9943d17014b4618d92d0a87b30f45ca944d287a001c3e39458a89b1bdc37c8fa512d1465ea1189d498db33ec6a089eb1e6a31b287dc92901d140f66de8c0a9faf0c44408884110e536f6a268dbd1fae1b843728b3506220e8c87e84371efe415c23447cb87721f2c4534fd7a89a36f437086e5207a2f2c5ed85c3174a0c744c28987136e342419d83f5020e43ec5ae8bb901ca359c736834f09422ddc1c48fd717fd43ee08387c50cb216f42d2805109dd041e87f81e90776197489f87c715da05640ab81152582041c18884370b053fee1dc8ffb0b493fa63e2865921f5381e3e285bd1c0d36f6a2694571c5a2f6c5e58bf5174a21f435e833b181a4c146078f5d11c236f48cb8a731fd229ac5dc89f3135a3b6c2798616a8b30ee418c90250e0e07347fc4e2d988a38b47bf456990f215a44395457a89a1af457d8bf517962ae45ed8ba50b860c749828c0f20f226d44db8a0f14ee29ac6849359187a0d2460654539a1e001a7f4c65f009e1f2c8318707039607047f44a19802e006c00c8a18a89f0b3443b544da7e6302aa25c313046e46a2a24c0e51ace02c41a950218cb616f48105325a64a23626e8c5b91ba14d6607385f0869323841a449118b8a2442486c837121920864718820961b1a64586528d803a4a329a8c6f52931317e2258c5ea67f1c2c9a85319839a4d6245bc8b71fe14bee20b9318a58f171433b491d8642247290cc33525f5103620692189b6321349638751150a36c446a86fd164a0bdc3fc944b0ac623ec98087a2a1573454688896c9c97335c7258c42869342ac1a44911805224422d1d0ab0b452436470890ca0ab176499f4fc1a0aa3f027fbc8e11fed01564628054a51b0cd49464cbf872e32fa13dc06704f532c60548cb085db10c417654198bae52129dfc5d72831317e42c8c5e8f174b043c5535981364efa45bc8b726b1439e37d90e6a63301cc98c41b78dee06da794c0991e5151160e6948ca8770cdca274dfd873637f2059c8e1016524762e4891c9cb7098472d522d8bae48b2970c85525c150e641591209ce70c7473945898b12287aa1bc1cd29293bb63aa8eeca763175c9d852f38e924bca4abc64512ad4be63a792f883ef0e340fb521986524862759c2611d6538ce3ac8e32a8670e5ca245367865a4d9a97fc09f25fd04c63a48130a03f18a480f406785aa019a8d4c3b7235150b60a091ec8b7f21ec81185bea853429c4c34ec98b9e3b22a11c74b1ebd475e11991d6a84315ac3bf4dbd96ba29cc6de8e8c91471974451541d904e1dfaa0dc21306d950461198c96a81b536454f87f6a1ff197487f540b8992167c28b54078b8609de1c582769ff70c64144828b03fe4ca4121846b05a63feaa01c2d100f14fce1d19313113d0646179885a819303240c8810298db0c6c4408c6d06cd4fbe2b7856710f53d765d28f5d18194fa64e88504a7cb22840a78662a51b048c8f64b0d961a1a9435183a718860c4c946846b087207aa99ed2010bdd4c4e61e81baa3f72e5c5e08b7f22ce3e427f7cd15161a25b26cdca6511651c0e3a78702954f176434a864f0c0901ae196806a912f12845e046c7802e2a9a0ddd33d0f721f1c44b8a89174a303436385d9037627547ae46c7981a4cf444b8a89174a1f1c3e286c71fde366c7ae4fef974a2e3c1fa831d267a1ee45ff87c517722f2c25087c716ee2f6c7ae8e491fde2d72724c38b1c913d766078bf514db238400346c7a67a1ee43e288970f8e3d7499e87b9112e1f1c53686c69f1b19747c64f5d9b3634e41ce89d50cba179c2f28f5d23913fbe1d187c50f8e2bb40f4865d02ae056439981150d36041a7e1c4a11bae0c6c4c28a1d13de329467685f29baf12841b3836501b2084c6eb4f5d9f863b2e0ff804290d347ec5b746c7875e1f1c3dc87c519a20ca44ea8663110a179c2f28fa709d632fc2a1883f0d8e21a42ce4cbf86524e4ca5f4a6d8bbe27561d78b09065240c444591ed0eae537244bce21267a1ee47bf87c70f8a19b465f8fef174a2ddc5ff8bf5181e30245dc8c0d11c21ff498993ff000e1ff447083af26262f6c59b8afb1572431c1948b5d206601244e689fd141e29dc7658f5d21e236dc2128575112e0e044ea8a6d021614b4517861b0fce173c14988eaa627238431e88a107120ebc5c783f5043e3b3c70a8a6a9fdf32fc710933d0f721f145ff8bf5181e30245e58bb9181a23843fe84a11d073c746148e4099ff2e8c83c8b8c997f4cf43e387b90f8a366c65f81bb17b63dfc5d28bff18122f2c5dc8c0d09421ff42e183a319fe3a0c18d831d01b20e041bf8b8f1cbe024a0ddc5d90d2a34743278fef03761822955d423239132fe99e87c51b361ee465f92ab27ca10dc21c93829b37190c2ef8d9b0c5e2cf498953e59efe10dc21c93932612488c00c8017003625a45238a191412286c18e85c309421ff467f4cbf8f721f1434a8d1d1876071465f52aba67a4aac5ed86430bbe366ca1b859126254aae9f2933d0f72044c1d18f7f0f8a2e945ff8c0917962ee460687fd0b86128467f8e8306360c7406c9483171d32b69558caca7cb027403a86970a6a52929edc2cb05a2119a74bc5d90d3e3a5a9ebcbe111ca) (q (ReplayFast.packedGroup 6 0xa343f245558aaa1c3a61dcc130e7a3012618c4d709212c163a98755012d2ace2ec8605156648e2572c7b705052a162ec8ea10d19296676489ea942f0e6c1c048598476209c3c34857862640623c5c59f1de106de0db8e2084631d3c1188780836f06dc982475ba9ce327a2c4c31505160b4c43a427d99d614120e2c6f90dee528c00c875a836f06dc6d881b70de6176413e874910861e947ee8d21038a51f213ec1b710863f7422681b70de616244218fdd10ae1a742ec827d08961e2a13ec6f3013e13949ca827c90af16240db88431fba1bcc2ec8689236230ea2c4c1b70de6215a17bcc05172a23f45be41b790b21d4450b85d905ee4f2c2c481b709ce35a422688fa85ef216442687510dee1be457282f70a8a139c6b488fb15090bde3a8949705ee2a120e2c09d0389216668c88590f4a296242ccee71be21b8c37b86f910b2441c7c494a31f3d296637b86f910b21d2464a84b52949285e50b8751109a49445728a59279611245924ae58dee1be45924a17942e215a55dc7531862006a50bcae50f4a37c437b86f90dc6216450b869f15762c147c48f9f802e1b1c64f92231436239474c4b05888e3e7c04b4abba86e353a50bc6f90dee21643718ae50f621e944218df10bb23e1458284e71f423e2400b8613164a1b1c64f8d872446286c8d78abb11ca1ff447e8c25142d2c162ec8753188d2b965728857a5ea4d84222833110ae2c1479f4f0383ba3c0a572c6f70df2210c57250559822300c3fe8c16992b1b8c37c86f71be21d24a0e8783294a4f4c82a823d2946325412b93c4a94b1bdc37c949aa593095c3d04f9f867219fa572cf9f265d071646e81c5259a1a4c2438af49137112c572427da592226ca41827ca9471bdc37c801aa93f005c00d803e9f0303c43054abb957600426f8cf811be23e9468792c11bba527621d83a3211537763d68ddc9f031be47c0510b90a2442aa4dc4e727a5526612c83a727354dce9b98a62a92f21443fc4ddd90864cba42cc0210032139c42c8ddca5eb111c97a549584c21e82a49c09b012a0ce41794e4f9c9e0062694cd291191523e2b584c6a91b0b0c156548ba2ce4e9aa1ec5970b361e6a179d43d07d90bbe17982ef0f395226250821f16d5521615088170fe551b67ab946ca90716542c88eeca8fb4f4c47d8c890f3951ee2508bb0a8ef3d240835475808601143cf4c3189c230c2a38cbcd17ee2f747fb8c1295c3006c00c8ae0a8db44ec5dd5465813e02742f2889b0d114e9e5e98bc1172e2dfc5b28277180d2b469d38ad0a3f71cf48fd5037874e40da9e9c79f22861e6a81ec5950b221e6a7fdc3a72571041e20581070c8633426ded3d319e21fd2083c40b1fd2041a1aec1bf0e6d041e205888d020e36f481e8b8e820f102c083832b08060ebc1b3842f080630e423281e90191041e217840b22aa3fec04f809b020e0e8ca328d7506ba049a95bcff51a913fee20590fd11460cc41d18f8d1aea0dfc51c92b691471f1c7fd88a300a5501e5f08bd1180a2efc5ca8b7d280e2d8aa35c2d3048551a6010911286130c245454197832e11aaa33c1e703455196668842f07461c8c234932505de51ea40ec74b054220743fb546380a60a2aa30d41d0efe158c03c53f38bca519c02094e881a7026c04e80d28bff10d446c440b881642d42ff93f30dea1bc41d18d731669517e07283529ae70c4421b8d72a8bb2af457f8b3b18992c3655a8af716663132570c045008218da2ffc42f0bfe0cc41d1840b21724c942ef8c470416098c17782f507da3f6c23445ff88160e8c6ba8125085e2b8499283312172177c2ff92b90452184ca7b853f0d261a240b98b0d0d76159c2b783190f8e21eaa2cc30f04aa0a22034c74f00d144d689a83eaa6a3220413b52cf8ffa2e4295dc125258144a619b91288bff0e9c95c92bb074e4ae42ff52cd8d264b3c34645ff8de21bd431286130bfd4aee37886f500324d4295cc33108824aea900c2370f01380e08e8e02a1ab15b42634d7388d2118c0cc81ea8817102c5ed4c57a4023a2a476c8e118ad102e44688ed257243f461e888d11da0efc2058f7f17962fd45ff8c0f1812303447087fd259a0c6c6b983a3085e43526b9c5c311c2060c6b989fd19f64202205c88d11da0cc42178d5d102a102c1d18381264a343c66d8cd12166098c3e28097022a198a45bc8b71f0935ce364818313fa26b467d8d41142229e47d98d7320f622c4a718713149a36dc999927705d226a262bc6c9119a315c77952b99f4a37c495c8f3e9347170c4d15457904a3f1a8eec07304762b2a8edc32b23b647741b3823b01f201e2a26c78500221e0279fc61325820cc479f543d9c8e0ab2992c33106fd4b864828e95009a086c13852b98df2496622488d88bff0cc42ff4f119e224612928d251067205ec92c40d38a8a034a928c855054e4b843ab85450ff100c601884cea4630cc41c092b9070d462e46688c9084a20cc1e950b38eae494281ed3f30dca1b841d78cd106524e4c1bf8723216651ea7f7ccf110ed23b64768c0a9def33ec6a092311db538b69928df11f124d0c9d949d58e96462a476d03d27e61af44ea873b10fa21fc716943d17ea2f2c5ed8c0d260a303c4708ef719f635049018edb20f62ffc24987fb11d93bde4fe8a7703063bdc46649d5a7e62e3c98283291fde30345fa8c0f11c2) (ReplayFast.packedGroup 6 0x196c1db83190f9230f462891eb2192159c35a4043876e093c06c8043065e38dc1b340438f920edc12780d9009e0c341158cef24f60edc12780d91fda077470f92c9009e010c255900d11f6134c98e500da4f634ba71bc24f01b249ec1db8fed08a234ba186d27b076e3fb41b6845d2351093e24286490caa196c32f927b049e13246e08bdb285e0c345e7933513450c3671b8bca849f093c0778e1f076e013c3e48319051246a40ff8e04849f387c186824f076e013c96487c9063216b4912851a9c3f49ec1db80f903c63fb2186d27b009e0edc0ee814f0f920c648d4836108723c0a127c3b7009e093c077801725920c343e48289228616e4982424f8f92013c1db824f1c0b0edc0278e0500f20edc02783190b72452c28d84ab0085121693d83b7009e05549af8d6901de077470f92e9049e12149e593e727964ba493d8d6903ba013c1db815501fa1edc8069347003648329f3c7c909de14742b28e0500f14f2e93d8d69009e0edc0aa80ef25d2077412793cb0089121631a84d509094ba693d804f076e055407787c9076e013c18c85b3051246a428f81ff09a6010a70fc04f25d2013c1db927b1ad207741278e1f0e024f2c9f3424f8456093c00c53e7809e0edc93d815501de010c95453cb9692006a380c70101961c1a9e3c23506261f248d453958ade1ad29afc3b701f24bc60f1901aa4f71f2493d52cd8be249fe2e285c317a949ee08c927f076e013c97892cd160a4b04269811524f54bc693f83b7009e03bc07c813f26be5374978851d09a65164960535f804249ea978d4dd09564d2403c831325e14d1e12b830d05114c8e26d931d8b5a146a982c51b25eb15b443a527f82860edc02783190f9246a497893490456045402084ab009e1f242dc927f0a354bc6144837d08c14b5604f809b061a0a2447d8460a59b0edc027901b0a3e14740f1856525934d249e38078a4ff0edc027831905120ca47d3811504aa4b04269927b808249461158251050d48962b6887aa3cb0e3c19080db06a1470e109940d0e761daa8d7c58f0b361cda884c5c517e14396318811b15c140d6443941ea0332e7c7678b888d3f1a7c3548b9f0d862e8263bc69918ed40363a487ab27a5225e5e98897180d1dce3b98bce95bb205c56e88729fbb0b3c16a846681974b540654f9f900620144874a1b8036005c00c8a1a9f1307749784f81886a353a77ac7b51de93cfe24384e69e23277430e4ee782f24b32752c82710e93a3e42493609c5b1d248724df1892617da6eed1e51bc21dfa570c01715c1032e0658e20997f239c4778e95128e0a3c1f88165079d319607793b498671d545314ab3858a0ab21d8c23907620d9250bc329142d28c612c93c4942f046450b4a05807a00e493f8aea913700f401c923f15d5216625080328ee72ef42508c028eb72f1c6198bf28df31d2475246f7959608dc03c46f38e7a299a065c0cb0dee1be47d286f31bba041a379c6f90dee3e9400c94a3002e327c7c48c3d24463cfc9848cbf087625a482c8f6e8dc700e47bc44478b8629545298a5d1b1633ec49f8a131f663bcc8ca8fb9239e1c3c3898577088d19f60d48f788a2b118c234918d26920b54247c1990845111e0d4812b1e890b2639e90a6852f1edc96441b7a8f2444a065c1b701961b8c9f340cb9d8e032c71041c597e6239460240cb9dce37c406586f70df23a6c42581c4828f119c0a38462838b1d6c71640cb819638820a6ca9708cd032e6f881b7052e053437b86f9002e032c0e2932b061606dc25d884b08963c4413087a10602141c1648874838b032c7be81b7096e1bdc37c814d002e212c6f8829727aa07140b88079061621e428794c8852f1ebc01140cb829a06dc06587bb052e0cbc51880f726563e7c3b94297836e053406587bb0dee1be400b884b052e1a849958d49061621ca14bc1b70f76212c00f801d0bb2071491c80f5294235242a4878700ee16e49af823c81971bdc37c814d002e212c0db8df10bb2032c350932b0616441c21e802310e6019c2338f8120b9032e0a686f70df2005c91c80c70196226c78841c5803e06dc63285490b72158c9f6414d8df21bdc77381b71be2071424984bb268e06dc0e284ad029a212c04b8297036e12b404b86f30bb246d433e41c5829a1be437b81b71be2145422394a30c260064022949f091e008c28d85b900f221640e2477384761e1a0e2c5d9038a3d7a247c8430f5e1e82223c14d0a2a1be40db877303d6111c995830b087a10542334447829a48e40db87730de62bf42ec844729423d7c2c1848f012d111e223832b07020e1c1af82f507c9053637c86f71dce06dc6f8814d092612ec7d29346852f4cac18582970896096c180467d95fa160e225825b06660e1a0a6c6f90dee1af477381b71be205347c494a3193e488c00c896914360114a4f85830d8e1eec28e851b0caa167c80691091d21160e00c949f008a25a439e87fd11fa28143e4851d0a3619542cf900d1d220e3c52e88b514260fbc98e871703a20c64747414d909606dc6f885d90b061a84995867d06162acc011843d10e6019c231846720ba05340a3860a960b0e94027945895672c1461880a304ba025a2c1c1b7156648e4188843d0b053e7e03393229f0319547c04ef18f864892750c7a90e9250726b4c3b720692a162ec927b1509325611991c28fcb))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x52d61cf8d74a4bb110492e4c37986e4d2a047ca11141e27cc6a09211011e22c2a59c6fd00313cbe47086c31e5d52c635081069d7b0f9c75e819500f103d607a809498d746341f34a1f943e31ac04a54ad93e64b345e54fdf9fbe22b2a09c329073a47b404d81c904c626e28e6c7491c6a1e042b691cca40f481c0f5525f8b8a48442f7925b01c6037492f51838552460a9fdd20511593bc62ee85db012a2214428c4bb1de10a9626b84ad0a2d097600c825d054a214418053bb8ea6138c9cbc62f0dce18cc97c862ea6ef4c3c9bb53898f021dfc11d84bd00f14de607f86ab0c114d96169823ea68f50f49e94c318f5630c279bc8891e6d4c063a8856326024e5a940cc0717e61b0c5f35225909e214400c45e78bce10641d5831918a237d40cd91ea8bcf0eac2f38419075648944b6856f2592066c6fa5225812e4de44b645e7865e386c0798c508bcb179c2f280949f0f18dc31884dd0cd538ee0e68f8698631d2471d4097865202642b6856f18620eac04b8253045633ce3d88cf2986303dc2ee860c812f025c19480990ada158c1d580950ea6176c618938901fa0d84029928087b34e4c9c3409786520eac1b3836501ee08ac04a87b107b1025604a809687b30eac194836504560d9c07b9087013215b42b785630ea6176c61884910c0a014c2709365268e006496d83d90cd102661d590612692489204bc099012e00629cbc7eb0f354e261d583672712019c2b6860ca707225c9fd524790761d4440a88750aba1fc2919c16d0d2146d69878738a18b20542dd8870a127463421984669e5307a432d8d689cf309643d88a329adf1eb46b74cc7908e331a6c3c7350e6616f43334d2b9f5218da663c8450031327e31c862e9913310c2324c17a826234a519c75114652cd65aa8b6f17622f0c13b8bd8964b305c6948c1895a31bec37e84dd052e0062523c39b217129165298cf514aa27a473c4a1b8b8a433250cd28f198e4a5a00ad32b2369002610c8009002a0d340c690c488df23ac849846f0be52856518921904b2308464481c90706138c9dd4a0990fa35044f4907b14031f5c338497791920ba44664973876e34aa40cc74b103225a645c877f0d8f15ac6c1461391ae166c46c43578ada1812022c4a116a100fe923877e803743d4244879e80332cd400b9199272d005e59a94a11b0e51d44b980190036005c022803f0c26237c4718a45193e0d5c4b4838d12ee286c50a8a09043e1cf444a8a551b321dac2498035143232945234613a8ea25cc5009223111e29546cc94a11b0e184c4bb8a1b1ece1b1c50acb350e92006400d8017008a1e945684a03900622b24bbcb350ea220ec5924613a8ea25cc4478a5319ea2cd400b8a03119620cc30989771649184ea3a89731402488c4478a5319ea280c59a88cb1066006400d8017008a184c3d08a551a821e9478e8a0894073ca44b44a01a942361ca3a89730036006400b835712d2436c5298cf5142a280450180551195280650081d514352b861a8834d031a0afc9194a01942a52846c3947512e6005c00d801906ae25a486d8a5319ea232c46480550d7a280c20494ad0d8e392c64f86c90d864e0c5708a00a95b52846c3947512e6005c00d801906ae25a439e90d911f9285600b801b00320d5c59a94a128ea011430988330f4252b43d787a51432282450a84a1148f313c52354ad9066005c00d8019166a0114309855a8aab15542f74ae18bbe2b82a54c8110fe53ca600d8019002e10947944ea9885e3aa2704c64d1c1132de8538cb6a94f12647a28712a94b239478e52eb8b7a4baaa51c3190f923f22a50cb350032006c00b803f049f1ec4127549f91be223a880d2970da64402a4bc9f31e6151fe21d83849a371f1c68d547599b61eb459a54378cb21f147044af98b6e2be2a0fc5cd0e8627aa651c1cb024e407c651541d8c82137431a47bf8ca21efaa06c3291c754f9e08d81171c9e010297cc62d03964f4a488c91111914b1e0288520a433308427182590f561d248e28a31243251d41998fbd25f24aea7bcc8e516293c2629886088f9719643e54c718bb612d430680670f0928de44a8c711ead20362c6946481772cac0658b468017350467d85c5116222b42f782bf031a156474a88f500ca24bc4e08a37101a002c07483431ef23f1c4f5400b801602ec784480d99f617142f7855913d2128424a880d1ef203a405d80b913d61f5c9634f7999f617bc2ac912f1ef2239a9e5c64f23ed4f1e82280cb25e94dce60d86c317dd4d7e95889fca5834cc4960531d83fe031a982c5d91115031e53180c726e549fe5eb85c3178d459e8b380cb1f9b3f3493f8bc2a08b411460d52f597ce2fbc3fe8beaa5d32efc2508c048207040c0cf88c29f9b49fc7e642ef85de38f296dc7ad198949ee084813c815f09540575225a8fe01e2906c23b00f1452e12c8cc2a01b208c7a34fed84260d527e3d1730e8620327bcca7f063e20343a289ea9d971d443da94989c6f40f42a449c983961c02267c8f71392170c7dc86171ef2002c267431385120a1c18982429c3f1d246dd8c211c0b10e46444cef89ae12bc28d448580f235547e3430d809e093e18c8e5680870edc027927b1c3e010c3db934725b64f1c03c8319015a46a4127861303ba053c0778e0509ae3b2a127c5b92646211497a40438086106470f84850caa) (ReplayFast.packedGroup 6 0x33e478f5059a27a313c66d87ad19332fa42e28bca832f01dc03986b51c61040ea198329032e040c64c4f8f908221da59acb35170d3a6604e809b10b53a3e5b4831d16cd035e06b80949cb73c4446c4d73a2922e3255fc43f08cd08360ca8abf07ce08341564cc9863a2e6c13b8b4e823f2eb418e8b968083047c0204ca3980e2f4c8fd8c14962b44245e944a989522f9a55dc45927dd227e3dc88231576227c22c88ba8d8f1b1c45c4abb90461ee443d889d117222ec39393ef034216fc03c850f05a23e3a406c329255204747d38e5a8e47026c6b947078f76515a376c56f05a633c46a488308cfb0ca421d837f0cfa3c4446d938b1092450c13181e103fe11a46bd91c910ce1a9c39a467d88763704194831126824f6484284630dd21c9439181990e3e4fb46518d4926ca48a22afcfa529b10456188843d08d104061c48b67071e2d2c3768b7302025354471811d16fe51fc7108fa5278504063768b67071e2d2c1c4810116d2001c21d811516de3e948cc9254822b10ec30894d11c4104063768b73085e0e245b3838f16960cc485c8b6f02022dc49aa810b23e24a2a080c6ed16ce0e3c5a583890196001c5b48331085e040408a838082031bb4065800716d210bc1c483311992157c6e283e502e605e4383810116ee52ac33e8317053a0064663905927e62aec008880d10e91c1e6288cf11a922df45bc8e9916e919f6a55837f04be0ab22afccc90dda2dcc0658b7f16ce001c5b4842f07120e3c5a58331217222341f7918d08122df433e8b150ff61c1c29e855f0a722de404a87fd16ea04c43a780230efd1c1e3fd85d901961a2434890bb0e0e16342cd83db0ae21fd425e8d5d96f21ff45ba467d96de1b245898ad716da21a44588a6b14ca19f45374cc98dda2dcc0658b7f16ce001c5b4842f07120e3c5a5833121722dbc3648b1315ae33245be8d5d07de4634458869d14d629945378b6d10d219f64f989ad19ea35f4509912f1f7225dc33e87129abb1bb45b380cb000e2da4198842f19922df41c4838f169642e45b78b7f16e62b5c6ae869d262e2db26aec6ed16ce032c0038b69085e0cc41f28a511b8a05cc7478cc916fa2dcc5bf8389071e2d2c85c8b6f0d921aec03c8d5d062e0a745bc846120b207443898a0f1a823c745ba8b770e923af625a87849d1f15bc0338ebc8203142408090589bff38847d38a19a8d2235a376cb67071e0e24a6f8b4b03d24f643768a190ca24c3c18b846b08d2019c21c80190b6a0f7439b4a19969607a437692a116fa4f645b69067003216d46ff810b023a2dbc50c807700e60c5c35c846b08d2032c1f78067084a2dfc8ff912094334a845be8de916e2286423283ef034222c42118a6b135a4a5c7dc8b7f0d7a3a3a50cc425087628645bf52a1a5ca34426ffcb4b03d24f6483380190b6a1bb45b38b7d1bfe11942358425087610bc18b8b7f16d237a45398b7114ca33d494788cd16de1af46dc4dff96fa2d2c0f493d920ce00642da86ed07de019c6ff84250876113c5bf887723ff20cc9504dff83422d2c0f48dff08d1419e5a586ed03d210e408c94e108ca11a40d08dff859a47fa376c1e927b22d9c83386ed003210e408c846508d20b346ff865b15da053c0ce91ffa6aa108a6ffc1e920b64d8a376cb7d03d22a5458985b50e721cd432286510d7a1b843768b6f10d22dc45bf8dff140e29ac53c86730ce222c4456928f12ee154c0d889a8a0cf07a49ec94e125ca00642da87390e6a191432886ed0b26166c4348b7f20ce1194644840910522da49719357063a2de48758b770e7a1e945ba50678d7a10942179067119a2da4411881314f20c745ba91ff16f1537e5b3838f169607a41c494db16fe237c5be93d929c200642da94df085e2da418e92e51a22539439a52e588364b92a72cc4f16da392c5ba85b50dc2166c5b894391a2253345b590670ff6204c81d8b78a0cf419c46154df87122d9c1c78b4b29b62dfc0f488df29be2df2a70c1e90872537e64486ad19054f6618893d8a9b707a421d8469062253667888e20a9ab2dcc4718b7f1c4210eca68cfa51d36210c42489c92115533e0f483ad083237d423592fb062e31446889410a99b07a432d8738808b01145a954cb8d52230aa08c41911854e5645e9395117537c695a92b31f060062578cdf10a3505f6010874f2821040e1b08102807f04540be803f0129065e20c8c51105621ac0cb8af0a20722e488188ba9cd71d24735432f865a0cbc04a53eb81f20e6c1b340f381e60252283c50727d53c463768f10a99303241b354698b361c029c6d20d06c93c46377801886730ce404a4db389ce4dac6d94ae58b2e072c00c497da8d225f4a64839f050d162678889b6850f09643d88fbf269607248ef938d26ea1d543d08123022a2b949b580530b12090c1434ae584b21ec43d0933100320c3ca2c8ae50a1651ac43a54c9a8d225f412c87b107324e049c381c923be4e349ba87a1022a02b41ec84db00a551a612c87b10ea651a41cc832923be4e1aa34c7b104b21d4c3cf84d70f3a331c0109468a7530e949d4546984b21ec418c839f062610e4679805326523c0a87ac0210eaa43d28e2d1c50f3e43d4a3c9468908320fc4208018a98f52dc73f54c1837e06f41c354bf88720062a5ecbe511c22fc2a5dc7f30b2a1fda817c84f205d52de2f185e10129)) (q (ReplayFast.packedGroup 6 0x243c4b1875d14a633d452d8d631b320cec73c8b6925960e343b5874112f2455c93688caa29b15ac2604ed3a95e2ea44478a551b3a36645d28e790eba0ceca578ba916d24b2c1c6914c920b24146278b9a8d3f24145cd94af1752223c52a8d991da647845d6890517361d74a578ba9111e29745098a551b3a35046cc833b10fe1cf45d28ba71cf22da4965838d248a40fc1a68bab0ff6155c1f794cb11822e8434f870ea3c352bc5d4888f01962e7c52e8a1314aa27a47d2855f1742388435e93090e1e2e742a791e09da71d9c4038c4f17552416a578ba9120a3b4c4474905a95e2ea45a789051ea946968ef837e920b24142f5875d295e2ea44478a5b13a2295467d8d9906762a7458d8adf10fa50ac0258fd3023a2e6496585f7009e19241d291a4920b52bc5d4888f14aa33ec07385f68097128443e8fd31d0e087c110821921d2241474a85570bee1414072804aa9d349dc0ec54e7899213eaa72c88f1a86401aa70c3a10ba1537e3d89212a9ab1944307549983d225ca7eec3171fba21ea86bcef30bde44bc86b4ecb874e285267fc7b529323b2c87f83330652014c67f51858ea24612a68c1c9024d2c2658480949a6f193c69b54af9e922e92a50c1ff04793b2e19a8eca8213043406e85f3021204e2a49c123024a393aa3fc1e7258951eea0693b523ae515e3a680949d6b084c75a541d84324cdc53f53f383d20e8423453eb944a342476d4fa9a96e4aa494c82551f514dee18c843b1b824f946fb81bd26f54c2637d86fd26114f9621d839f08c54f2e18c85bd0f92528c43d8813104620ac6288c5525fa079c2cd8df308ce0bfca5053c39b9e208c6219105118608dc68853bb8dd6046ca0e53af81c639da9d5c25f008145864498a551a8245847a953a7a4ee075a9bac6cf24ee1c4a90ec6cf24394d8e3d58e1f0b0d002e67d800b24214d6e19080df06a14cde43e888114854c0e3a9875529b94b9631d9302a5a301040b480d6a56b19443048e7b01e14a66322911ca4f713cc2f74fc7a4f617c2002c0051f8d34aea5b8d2aa4bb223402a4e038666380a80fc1752925376e2f28dda98cb0ca49f545e18bc24eea00ac5d900290f8e1f18338948f0cc492e45dd8652291a19ad3af01ed05fe2ed833481ef0ccc0bf409581ee02520b7c16f012905a60b4809482eb05d404a412382460252076c0ed012903c6078809481df03bc04a417b82f6025206ac0d5012903360668094866b177404a417f866a0252068c0d1012902d605a8094803f007c0bf401d803a05fa093c01d024d25c65be936f177d1c0e5b18b7d1b2a2efa2f1c3290bc6291c08e92a9089a112c9d593c326fe1c0c1318c650129178e4448d5f024a178c08e901f087625c446e528d845a0a0414187c300a54a0e07d86ab0976183a940c339117d495606c9210a3ff4acc54492b50dfa51d242ac8d911ae21547885185a30a450404a417182e20252079d1d701e60d9a6b8c5c31ae2224a8fdc5c31af93d4e2e18f5311250ce619b8338a3eb07a432d8730966300644278b30a27b15bc232846303360b3c03c45e78832179c45d510992da15bc45d5103910e0e0c10591eca11703e4a19444794a6111c67a897687c303f41f04c4d82be3132043c087011220e2755c8e10d923b6c4f78cfb13e633d45078a6b119a25dc87888b10d9626a26ecc43508c9228632b88a0822f045c9ba4d539bb20d32553d39108721e7c9a3837d26fd0ef60e6947c87671f1c6a9864f114e354c1de83b3154e4f2a664c8871d563322841d0f50625416666387a0848751ac12180770b7d33fe3da83a719fd2a9e553869525313e2e2d9851e9e1b169445186629aa7354c0834cff926239541658242952f11ac23181bf152d33263a987550129330e2718af499470fac89a82ac99272dcc13b8bf295fb094c66148b78a52324a081cc4f0206310244fc31d136d21768fa8b4a8f8b420c338462797fe44245dc44eb87020dfc57e801d04c50dce39492a082070e8c66d84eb117622e408181438d5a310a081ccdb074613ac45c8cd10bd644f43d687c7028642d4391910318fe159c081908b0c4a04943138019152e167443284688207227c66d87c520b2050c85a83730f8e17ac1d187ad251a040c9d3913d09d63fc4212843910ba20cc4208f7f19464a0466489b7267a342445b4cc99d1e0abc3618bb319922e22651c8d114f229dc4f985ef19fe22de2f584a1008a2ecc7988b8289d720a44358c4305af30fc2354143a27a17ac0cb83a319a20dcc66d87c520d61bfc33182d71946050c08c93d9003213ac42e882910d6310c23544eb87464f6466d87ad20b21f143e3889f116e11942348c4310de21ac63f93570b3a3dfc26484eb0042098c9688bff267a4d6ca3d4ca385ae0e8c2f5913d19b61eb43e38ca31172440c42e8567295e422a651ccd119b61f142f5866318a2078c66d886b074617ac3e287c715da4f94786846a90bb17ac89e88bb1172440c2278f8a85af334466d87c50bd6198c89e837320d61eb41d190590f8e2bb444f883310ba21946558ff1117647ec8a4883f1efe328c16b908b084a114446893e514f2036499b42d78216050c234842525ae234494182d6a3f70bfc17e93d902860e128a4c019023210e4845437399b61eb43e383731f4a388474d855f293a21244e45109971e2ddc13b8b5ca0cf) (ReplayFast.packedGroup 6 0xe4061887d0b9a2024403802f00ca3dac7e9479f8e62014407b87fb115216f43cf8a5720aa381c32c8d3700323d3c0e093dd0989295e2de87af0ff6295a3cfc5bd0e62014407b88a90f5e1fec3cf905514af21c416688a90e62024c41988430f3241141c388df084a338a3cfc5bd0cb234dc7a78e3f0e5d0b3616684d709b613240858647028222a439880930f5e1fec6ef879f20aa295c86585bd03c2072c438873510f64e2c4198317208a37a446f910125e9295e0858141115223b44e4938b208a16bc4708fb48f3f377c07b83a31e024eac1bf42cd8216191c0a088a90e62024c3d787fb1dd62bc408c81bd0392072c02080510ea62bd43cf883310860dd482282cd11da16bc4708a572202224c97a905514c251da166c7af286e16f47048035095611946c3887b29d60b348c68ac695e31ebc3fd8cc70f4209848f080188c8f1ebc26e8eeb0c8e04947cf464791521fec71d87310f5e137477594b722b60144a768093199e18dc31992230d7a190432388ed20aa23949108a5514ba33ec5098d2f0e1e4b3c2cf80e515e138ee3d784dd1dd652dc71d8cc70f42478447d47318ff60e7c285c25926620cd43d78fbf2696072400c8cc705e2516414b850b10e912a646f88a909e212a4449809304b21cc468ec43927511cc6454809307121cc2254c8df111a050452a8a531a8233d446588c9084a1af425493f50db61234944473180a602b2246c33102f2391c1798d1d1bd23ef4a82848d023206f42ae86670e614a266008803100a2ccc55a8af711be4a245d15409887617749bd53e78dea1bc400c53c790e6408c42d53939e925052536c8ed14da41127e3c0e51f8d4d1e3e98670a67322a49b988931b1623b452e8a1314a624fc67a87fb252a1e3438790450b3e385a84cc6c92132032c82252959802200c4028b33156a22a47d9806513ca1c3c2d385771b3e437c9e3527d862e4c3a865ccc7252a3c023cbc4e3272203dc1c38797111542d621f938a9f3f331c66181229e03331c00c831110e5308e27184e52925045e61186330c5e046c08b93469847221461194b69cab138c27293e69c0309643d049ff80a639523c6c8df0b5e23b44498a5314ba362c67a8a1329c63ecc87884990f1923b693e8bf28f1b237c4498a5319ea23244bb88cd14ba284c49f8a5b1ac6362c450900524ee06d438b861f09ee1e346008ab517fe2e8c4028f9f189600944b1897f1c0235723c6c7fd10122af43c648a18eb63004404945c8eb720143fe8b0c827f16d499c86e1224214d409f45af8c221b24a04413f80f237a497e409393fe024c82a90cb114216bc19490b5071234bc1bf813f07de3c046a790448b5f42d486589ff0126415445083291f4e331c1c487fb084a10ec9c9904511be478457685af210e488c476880d23aa223c97a8a530b8a3d5467a8d310eb523b63fd88a1216a432c4ff809320aa0ca47d38cc7272616bc8f0843b208a237c21283890282223c5298cf5251e23346db92f50d7a23b40f49409a4fa4fd22d7d349089e16ba476c329210e3ab447683170b6a37a481648eda44605042e188df15da19840ac80d911da1d6c0195373838a239493ec7fd17ed04fe2328463027e0c5ca0450b5a82a27fa818c65b20b5102e36e927c82832f743fe8bd8812722848658389216a4b6c6688f8d218e102c04985e926e6050481853738652440c4454093865250b404948a193fe35741c492cf071a415486089ff21963574967838d20aa0e244509223227e455c85a8f7f020e3f347c88bfea4472f343fe8bc8a2af2eec3fe8bb693ff432c1c48c3b180a2df44ff8b951fce0e3482a913f177e22845e892e9194a28946338d09216a2f44a4885f3067e25ea4ffc38921960ca44ff8ddf183e046491194ab1819377e21b94be983f0ca460f4dd7a72617724ffc9ff1bae02746638c0c9baf1fec8f08c0c93ff30344ff9199183527fe865838929de2bb4606937317c20ca47d38cc720aa30ec3fd89ff295634bc1bf80190216097c3bc84e11bae2f4407e8a629baf231482a85c31bae2feca17888f1e16060a6ebd05518760e242da94eb0a66377c2ce92f50d7a4a5c4fe915713d527fe5df8be106523e9c6638389180a53bc212939313fe16d443b844f210e2f44a488dd6a8134a141b649ff918a2feca1789ff111d4dce82a8c130bba47549c8880d08762feca178caf25ea4dcc822888f17a2171452250cba9ea53b46ae839120aa0e24860940929ea3574a76839120aa0e2486552cfa59e2e32a7acb7d16c60e4482a838b172a53be96d8c0ca9db2d7c3fe8b5aa9d74d24232846303ce4c2618b8078a4db3c4446d51578cda2df4440831b180a304c40087ff158a2d0c58387fb13fa26b44ee89e914f2297444a8389071a0e445ca8b6303d24f6460691571f4e2eac00c8cc706460c942b991990b6a411443b926d07020dfc12f877908da433c47586790aea1f4c468526d8636109422788d1210e1f4c8288bd0a3c31ebc2d9887099ef33dc698515788060cac2068397085e35d41bf8ed307d20bd41038ab315413b4e76981c300393b4e06781c3003d2afe31c84e50c5d25e60f08abe920b490c9f68f108d3f1a7c5d394af1752223c52a8d991c821ff44828baa8d3f1a7c7638bac8d3f2e9454e8905175652bc5d4888f14aa3504557869f16363b4c1fe89131306))) (q (q (ReplayFast.packedGroup 6 0x15452981a50dba33d449f90cb119a102c21281b50b86172c30f922325ea132434a8011027e006484485af260648e202ac5a911521fec06184f1091a062434f80931aba05040e990450dfa237c6538a5319ea24fc03092cf059a015439088a080ab223426686db1b1245ec02a842b126a26aa166cca714a633d452d89d111be1bf40248721114213346cf850280c31fec06184f1091a062434f8d5d1152074c8228093194e296c4e88d6314a605043c688df0b521bf41cb82cd114201843cc94ed00921d6c109905f1a4e00ec6584799872e0ca43fd80c309e212340c4869f1152074c8228093194e294c49f8cf514aa33ec0a0878d11be3e9c0f490cb27b23c4c00c87990d7a1b8446692f50fdf109464392968f33490c3289223241e240a2d4c8a90ff6030c278848d03121a7c0498d5d03a641147a4905511be16a46538a5b14a6358c67a927904261c849678797872e1d6e19483650e630fbc481472187fa240a2d4c08b010601f40a086fd1152237c653878d0b52296c52992cf1ac633d44bb86bd0da64bd493c802b057a087c74a8c01249a323421290e105ba0b945d1826f009253b44dd81e921211a7e3d8812d06320ddc3a98fb08b53050446f889314a633d452d8d63072e0ca4045808300fa1bf42d488050ffa20dc55a8c8d21c20b741728ba304d2100c94345a99152237c4498a5319ea25dc36992f514ba364c52d89d10f1a1c2c16c807d0dfa2af46008809189625344f081d90b521a7ca76804918a51a7e19487fb1f4e231c00c922329ce04fa166c93f1152133434f82cc8dfb201c4018c008d3f33d426691fb1b3e140c9118049118e53b20e9c48d1d35062624688a903a6138c07b869f0312411446e8c5f21cd06260e984e301ee1a7c0c48125070e09646ae87930702132424680c3074603dc0928387048e0e041c487fb115241546538a5b1ac6274437e8fa729d91bf6024826f253a140a0c4c6fd0d3e074c27180f709ca132406188a91d6600641c3837f05b2042c611811d07121eb43d894ed20aa357402488df194e365452d8a5314ba274467a8d930a0604ec6c285571b3e062237ec69f03a6138c07b84e50992030c45486fd1d6600641c3837f05b2042c611811d07121eb43d894ed20aa357402488df194e365452d8a5314ba274467a8d930a063624466813b0aae06b40c4c18911411bf60e9869f024a3ef4a5b87968d3f4e440e946479dda048c1be87530f4512a637386eb00310dde3d88e0083a7123477680c31152074c085811d024653b43a98cc3025a1e8c3d68d5d0126091c1ba837d20aa012444a8a5b14ba358c6c9826f217e04ea0e9c48d1dda52dc3fd88a90c6e18cc25488ed03a610946ef843b0b1a1bc482292f506ee4e84049864720aa1eb4438464799ee329a1bbc88706ed074e3fd848d1dda52dc31b8633095223b435e88a91a5e4b3c2d793e725ea074c00c86fd208a23843238887206a0cc43cd80930f5a415499f8ca7182e2e9c5048a548c8f23840d28d2f259e030c45493a11f4e33941c08d5d012653b412383a320aa329c9b78a5b14a629746c58f4d043e274467a8a131f66429460089770d3d074e3fd848d1dda52dc31b8633095223b44548d2f259e1af406185730df64114470864727420e041c38d5d01260e8c1d0824720aa53b4653804926de294c52e8d8b043e33d46c98a131f6630044bb81d30d3f43c43ad4647910e40d407b83310f3641343d6849320aa4cfc34f8ba28b5f09843f7908889531bac3738721298a0062246c845198e12340a08125095223b437585af0c6e52dc6ef8fbc8b5f12340a084e301ee22a442190452726415446f8cc7091a050409288330f320e0c1c38389084a46e2254c8a9108641149c99055198e12340a088330b5e049407b84e3095116be454939320aa331c2468141024a210c822883319ca1e64254cd251e824bd2246cf491152210c8228611198e069442388451066030c278905511be12a43fe880915fe2cec4478a5319ea29344658ab7119223b421292f50d7a1b6c2468ba7084e246c4b185af0f6209649d49387073e014c84145af884e1094454905511be223c52d8d63034a35740498055259e32c450b94ed0092428a166d00125e9030e3fd915701860a9642291e08187455c16687310f5e22a4061875309ae2bd49e98843054a4b6c2d78a6d295e0cc422183a3070116bea1b912d00a10a9645484d70f5e2bd442190451066191c0a08731012641542d794ed14ae0a944764a5791be405a152c8a909ae1ebc57a8843208a237c32381410e62024c2de865b0a2e0a942498f53244516be45484d70f5e2bd4421904520aa237c323814110660b3439880930252224c0288a5514a633ec67a8a4d191a23b421280351c12124c9118d671a5e4b3a061d1570f5e030c2d78cc7292a00622d7c7310b5e0144a768647028222a404987af14ae4b3c530939320aa2b1c01a8e090926488c2e18a92958f191c4548731012635743d793731d2229546ce8ac70ffa2a1c5d34ac791da05044549099267129863d78eeb0886407a52bc397059a307a3cfccc711f61e82061d157018616be1d080f7059a377c1c040c38992455c323814111521cc40498d5d0f3e23b49c9905526e6224c5298a5d1b1633d449f8d931426437ca1392f5019641142d78d711f66187c30b929529c6) (ReplayFast.packedGroup 6 0x33ec19d80e51cda228c434914f16d5195e03781071b3a0e8c3d68f3907ea0c7487f88a716b61964a2f8e6d00a6084c4988b7480df0e8c037465387ea0c741a78ca906762a1c4918f2480df43044628d9d1a820fd418e865700de2f145f386530cba2d5c73687c116e119763dc90fe80df195c84a8d4107ea171445888e120f21cec1fa85c5063a2cec5f98d9d19f60cec1d1806f11462dd45768e6d16b6197492a89ec967735041fa88b30ff633ec3dc896f9e861dfa32bcd4107ea2ae45e58afb17d2326445983cd8ffa201c40483b3133636741fa831d20f229fc39f8761219e0f348b8896e8ca752f453943bb8ea229b21d9c3b316460eec59f8d9d167632a410985a51626087c67f45a58b4a1f1c1dc83190cae194ca314b3ba18e343c587838b16250eee6ce83f5063a2cec06c834f22be237c4728b4707762cba59dcd4107ea31cc6ce805b00ae01f403f805900f63e745869321162635041fa831d1f462cac7cf8b2f193a0e3c5878957164e172c4f5873d166e39e459d4c9d87ea35047d18b2b1f3e2cbc6ce805b00ae01f403f805900f63e74586932116260ecc591831d19523b3c4f585c10b962c9c31c90b10c1615ac4598a73059a237c5a386db193a1302767c7610e7a2cdc7678b3b11be2d1c42694de9f4735041fa866d1f4533ae675888e9f473c3c05d4f9f91ca22c27cecd4107ea3e744594a4194b627445204f9d8ff601fc03e807b00b6015c02c8d9d1a8229cc46f88e5168e2cbc1dd8ca90426441477c43bb871a0e3c5898b0f063210ec9f943b39a820fd418e88b314e60ecc59f88df017617148958b3307762ccc709c07f00fa01ec02d805700b21e9477c43bb87662cfc18e8d4114e6237c05d85c513d61cec1fa88b30ff61dfc2498f9c876733ec1d98b2b0b8a3a2c58783bb227e2c7c7cb8cd9166533fe87e8b328767350453985eb1b3a19b408380bb11c22cbc1d987ad01ca43fc58743b38bd6041c03f807d00f6016c02b805907ea0c741a7835307120ecc587865d1c262c3410f8b130f6a43fa1d9c5eb020e0e2c58987c107661d4467f4f9d9a8233ec53985ef11be171405d4f8389761934305888518e61e127b5c0cb15dd11ce23991509e9f1564459447b862207a42e8846900ce511a23ac4750ce246542a8847b21513c6ea5b915a9e1b0ca4954927121713c0619492169db32c0404a4e5b82f60faa71fca8b003138ee6438b7f071a30626edc5e51bb63df43484e098f4a008a4aec329286100c615d895d1d2a0e4401789c3021a00c49204e078e9a03ba700c7411b9b0c8c4c24d8584b20a0a238c8f5121e25244778471036535de2f281a1033a48cc2a280d6955752ac55583809acb062c0c6813c9abb03c43054d5980421d642a34ccb900e332c8344d558b6e349625c852099ef3b6c249870f28164652671c3391115328e9a8909c990f3d246074c738ff622ca638c1e12125151e3f987f70b2a151a62fc3e51537110c2208018821f043c0868c2e83d7118c23581bf153607aa629d35f2329308e04a8366982f221c3aa8753012a30ca578c0e51db92b5644294b70f361e742728ad495a32b4479e4ac78ea61d5404a4abd89924002549c10b1b81193e3278d38943f0cc485985d9188e450450f817b148e1a448148019288a3562547cddf29560062536c83b0fe5288e1c880491a4d11f6511823b08fa182c1b384b5065d288e1b48a2306d9295e98294769447221c638832e905b36546bb936e8d831d3ca2b45a18d821684387432780ee20b41934a179aaa230a44ecf1124b20062431c7830f0e1d3c3a68d49104e101c0b78ca28acb380c7d4444b80f24c3c39785650c090d7642a844b113a285c46c82ff1092218c1ae8018942f21544258f1091e7035476c485591aa3e8c788444d83c20062225c8550896113400c8f1118e5215650b88f3295e196432e864f0c86032c5f48a6d171e345c42a831b198a0e744dc8d6514ae472242ac8f30c86193c32e8659295e032c5f48a6d171e21543278bcb01962fa432c8bb90206303485e8f7f17fe0b345114a6d96ba2f2c0818c0d06763dec1c58b770f823c32530cb5701ca2f1252bc7b92639285e7d08e5a91e723cc72d49bb8ea6048a49accdb1a1e1eb45ff8b77218e044c66d8d0f19a218f44d587ad126a30224d5c7ad07461c8ca4e8e211d36166c4e4493599b61eb4668863d0746431c08987231a1e364460783a316ba2fd45dc8bdb27fe01244708935065240cc4fe8a77119a10944dc8d6509d6098c0ff810b20724a2c9898be8926b0e8c4548b8f1eba087c7b3838b085e289c99289011b991b562e586d5021e186a476c04f24a216f432d90210a4211fc46ec0ef0ef20552463c6eb226d22862cc885a8f9718f469c4799838e48c23c6c7cb11451d6e07881548e430e7c324804f1c062c1478c94b703ba4474831801881831afc52a8a5314ba350449f8a1311620afc06046fb8df652ca060c9e90b96186c78d871304fe27ac33981a901823a541e393b88db70c6436d46fda61e451236dc5bd25cd16be2da8dde8b534c3c75d448d803210ae2da8a8e859b0044a0a41d39f4a3e747c1947483133e8478888d48283078443385bb212504fe37790b4818716cc00c40618b8a01562508f5480231fec45480c309e212340c4814103a6411434f80931e92415446f8ca70f1a)) (q (ReplayFast.packedGroup 6 0x2c2c01582130766350467d8005109a243c12589eb11660f3c829484d8cda38ec1a780d91e9e22cc2ab884d17a62c542f7484d96fe3e0c5e08aed0afe2d943e0c65113d915fea398f06800b36741fa848f002e0f340378c1916fe4c8460381fb042635045f880051166200c4268c14800b123c00b8d9d00de30641e68b7f2642301c5f88e0907ea0c7471d834f01b207ec10a90b7067622a4a2a8b0b0056084c1d98d411d2a22cc3fd800517a647dc31c878117c61cec52c40058056244c51a8e95042a43a406f89eb000a267a1e6c3cd091e01bc6a083f5115250bc45843cd891e005c18c8923079a2d941db857f29310f3624781fb002e0fd44918d4104261f0418c812907991f0663986da8caf124c30743cd80a6195a10dc6db00ce193482d4017843624c400b83cc8daf1a5475d457f9276377a1e6c06f163201bc5bd83b703f6084c6798c0a802f086c1d0806f03f624c410f8c030afe0fd46a0821b00de24c48af88a9091e50bc13281fb043e300c0f493d90dae00ac1d9831d06760efc3e08aed002e16d449d83cd062e19448da401783d24f646ef801727e6119408c83171a7e053a3e0c1e91152196c4b9905b1bbe4fcc68184648daf47545768fad0f7625cc37580168437350403788a90436501453942b3873e361210dc1fb00de0ecc1fa831d0dae24c41598b611a82084c10f8c031b3a39b41c5834f01b21d1c801821b0f8222ca426c81110991f063fd880312ad086e5e7821f1806086c581802b042635044cf87c117da426c4598bdf283e414a3e0d11b1816425c60842b380de24c436b82b311520cec1df8b7b073e1f024abd13318210ace15986d7926201bc0fd89570dae2dea4abc21f0afe300a498cd4107ea3c3a1cac7b11df10ace6a083f51e1e16d40378d9d1a820fd418e8b6105662f3c7368b7b063231cc43d42b380de07ec18e8213072a2dec10f8c0305661b843738bed17be172c4f58c0b0e7650f2159c5b50566408c3c38317097a4c3c97e8078872b0c641cf8959050507ee247806f1b3a0fd4454831d06760efc7b983530712457ca17893118320e540fd8b6101ca0e2c5e78b7b06321ef43e09023204a16d4159c8271a924c3c97e41fb872a123c037831d07ea36747b9835301b2457c4988c19115250bc0148389076607a40fd815312ae4f6408c8017056615fc1e6cbdf179e170c4f585b51606350467d893b062e25cc5de925b079a40b46f488b317da1fec1e78871107e30421e6c5b5079925ce2da8fad079b166c6398870856716d432889ed24862bb42cb84bb0f76145a0fdc8a9091e01bc8af942f03d20e5418e83f51b3a3dcc1a980d91262306401483890766266c6a083190f7a25cc49d8425079650940c280b903f6005c17f8c7310e507ee14681e912e62c0c6a08cfb039a07247d6935d177a19443228bcf17be170c4f5925b0e7607ec15988ef283e302c608883b29510ace48782b311650e5618e806f091e0fd46ce8f7306a603648af89311806306458188a9285e00a41c48d4119f636641ca8b7b07162d840f4895727b2054c08c80170b6a264c7ab88b318221fec42091211bd24c3c1e64153829e054c32d8aec879b2fb45e78fcd0799264e0f494cd0e721cd432886e1179e1dcc7e685ee927707a41b185d0872b123c03783f51b3a3dcc8af8931183222a4a1783891a820cec1df8319072a1b5c3e08c7320451f0618c8ddf08d21f040f086db002e24ae02994588daf1ec4605439580de123c8af831904ca0c741fa8d9d1ee60d4c4988b03115250bc014838913363664094949903d217441ca84251bbe264c4ca942506c624ac0c280b90f9203ac8b986d6926322a4a17838906760e341c788df02022d9418c949903d217446ef836312471ec460743638b6a408c43c902500ce0d8a453c0410031214e07b888a909b1d2ca2647d9909a215208ac1151e210f3e3a28805079d1f0623193e10a2911369a08849089a0d8a3c6c8db25fa16d4a3e46ef8dde2352247c55f091d19765818ac1185d190e09f90ca891f1e346ce806f0cba2fe43218bf3091e44145fa478d9a820fd4639448f87ea22a419d83bf04263dcc1c6838f02022d6418c823708764f9424789728cbb01bc8af86431a820fd419d88e5180622cc3fd87c10cba30443a5883d0fe63f64528465d9a820fd4037915f1166239440188050f1a01bc065915f0ca615cc3ec84250cb91f660378ac116060ecc4cd83cb284a0a440ae8c4c8f8335041fa806f22be22cc3fd864311ca24ec601478da68619766a78c0a8cb31ef418c8657873e0a2a329cbed11ca2f921e7c99b22361f641e746439a820fd4459875d0b490f3e86783ce8b4b3b1c166406f9a8201bc87e83f511660b343fd835d133620f46f888d511ae10940e683cb0e020a342c987f480df01bc64343bda87a0ef2097c8d7293a214c4e4406f825e044c037412f80de36741fa812f21fa2fcc2d28f730c86343c5b9464387162b622d2c213043e16945b9412f9a82194a037cd410c8601bc097865391c229ca037cd9d00de041c6a0864314e623848608d0f07122a1c5b9464380de041c321865321f22f22329c64300de041c6ce833b0eba1eb487f878d16a6194c1c58b6c8c8701bc0838cfb0746195c3d690ff114e1964321865d008a3b6c5aa465d9b3a0e8c18e83f50f5a229c32186591e72) (q (ReplayFast.packedGroup 6 0x3bc24184890a3929060548b1314822ccc709940c94db3cb4115817e91db02a4589832914da05544768a411666384c0be8e07281923b60548b130f9202a44768b1282ab2c8c0548b130aca2c9c03f807d00f6016c02b8059276a2c34520865b009e055408580a9162648fc26492ea94832c8c58f888f09422902536c0fd1e5a08d49b44a579d821c5a4e4c4031bc5256635e8fac8f1f0cc499d467d86521064a184505872e536c33e42c79e2207a49ec409186520242135c0a5014e2c8c120c5c51f8d02a603d807d00b201fc02b805b1df2141458b80a900b201fc02d807d00ae01ec163945d04ca3d2459f826b161a29b45a189c904060902135c505162e3d2459f80a91112221c135882316861e3c8b68c47163509ae3d285051e922cfc13580a9110e09948828213040608f44ac80770f1e360c5a1478f91ca237c3c749c5895a18123c7cb2f168e1e3642188548a0b0ca4054426b815209ac3c68b3e84d70e341948b168153295c3c78b3f01522c5c1c68cbb23c502a60548b4314ae1e3c59f85050426271461e841907120e4470d8b0f01fa03e4a6793948153016402d807b00fa01fc02b8a57161a1e3c59f850504260b1ca2e80a9014a3d5c5138c671202296c8ae826b0712091c1bf843b293e2d1a3c7c2c700b2016c03d807d00fe015c52b8b0d0a0a084c3c6805900fe016c03e805700f651748ae878f12cd2b3659586c3168d1e3e6cc8f570f1d295e52b8f49167d295e52b85050426271252bc7a50a0a1d241c68391162e2c3c11d8fa7147a331c729882510e115769ed823c8a0b016403f805b00fa015c03d82c728ba157458b8f49167e295c5a18a6d0a0a2cca561c38d112929b61c6821f1ece36d48ae45058f4a441471a8f49167e157458b838d14ae2d0c3d28749015202942828a5b194e2d1c4218f810f3a2c6c123800512ce09ba282c4930ff61d247a48b3f0aba2c5c1c68a57168602a40528d6313a209bc1238505163e028c5a388df1ee9141605280ab0a09295e2ae8b171e922cfc4e4c38d00b201fc02d807d00ae01ec78a8b0d043e271665d915c8f1f040c5a1478d871243022aec55d25b62cfa2aec05900fe016c03e805700f60b1ca2e926501b21e3c5a1878d161a0b3439e89c511be23945a380bb165e272458783ad0aba4d241b249c9872237244e4455d81b203f42ae8b231f562c7a4e4c0a5014e0e4409e49c580b2016c03d807d00fe015c3c68b0d058e1e3c5a1926528ba0ecc1f7836501b227123c6c78f1686499406c80a5014e1d243c687a5239a0e244498a5d1b262b2c09e80f9161d271605280a707120eb44498d97161d1e363a488df11ca2d1c59788430f4a2b2c09f879b0f06514407f878d08fe141c1778f108f1f499406c80a5014e1e3c20c8365075a372c587478f871210641b2455d83d2196c2db94cd0e6e11ec78843b3911e350c75b42c78aba1e3c16383b325b62cfc3a880a50156267c3ec8b47111e296c52989d1127e30742648503163e0ca426e8b2720022cac44585e51076097c3ce499f84fe2cba4acc95911210ece5a18cc5167e239446f89c8858f267c163909716650b1e1638b170aba2d0c3c78a33048e29b44b383b316360cc46b18a5b0ea23e042178dc5168e296459f8a57074635d41f5c9191da50b1e1f5899f162e01fc03e807b00b6015c02c9097161a0b1c3c78a33165a2b0c4e28b4695871e3c2ae8b4307de28cc1238a6d12ce350441d88b111c22cbc862918c94b30e3465343eb90762c5c2ae8b430f1e1d4403f807d00f6016c02b805907762c3452c83eb158629b41238a329587259c1d98b1b080e2b0a52cc05900b601ec03e807f00ae1e3c1dd8b0d0aba2d0c60e8a33191e121c123833914da2c6c002896687d7016402d807b00fa01fc02b878f07762c3441d8b170aba2d0c3a88a59048e29b44b383b316360fac64787f319e205cc9804a6d843e02a4052826a94b31e3c519499f8ea20994528899f048a0b4c53643bb90220eea4cfc26514a21e3c4ea877d07752566674915c8abb1e3c3a8883b10261fc4438855d103f310c815478f959a267c52c83890f4a1d441328391071a2c3c58b841928664bec1948365103e3e9c6d0895912e61e3c98a499f933e2b345a18b2f139f239413fc88f14ba284c13f499f968629641c4805900b601ec03e807f00ae1e945868265014a02ac3d68b3f07220e345878b170fb24bec5a388df133e196c328888f163e2c8c52d84a127d1267e1948fa703d21d444cf87fb0f5e3c4c9ec8aed248600644f689591901267e3ec8b4711be0ca47d388ad14d6273c3d7899f19e22bb44ac89ec94b32964566c7ad167d296605480a5112a296c6b189d104de091c4cf4a35968e237c5a149c9968e1f64597499f8ea20294055883b0f5e2b343d14993895a182a4b9c7510f464e3c1c149598ea21e4412f826101de00642a087f092af02940558cbd0a05248e3068493238521369a48f008f8f1d448bb45798af21c4a1e7c1e10e563e3a1dcc3ad0ba1090e1dc83190f8e346c68b828b03fe090a1e6ce1f2931005e6a4882729f500161fa88a9063a0cec6a08d9d00de123c0fd8213002e30641e68b7f1c765154990834f180e036400281f10d8a2d945e986511f062bb44f640059b3a0fd418e848f002e0f340378c1916fe4c8460381fb042a42dc19d88a928aa) (ReplayFast.packedGroup 6 0x1bc56f408184fa2bac1608afb1a6e2bcc0818b07007200f436488e10c3e4ab44fe89ad142243c402b8d4102062c1c57d808301022a0496d8adb135222c2160c2c115a635bc57d463d9ed62c2a160cafb05820e2479c82c1071213c4094805304fa2bec5998adb07162b5c3da825921050b0613e8aeb15ce2bec59585c3006e00e40728139127224fc8e7427d95f644e416080530c9618f477a827c8c7b0b045698afb22722b8c3258af715ae1e9c31e8ae719462caa3d3cafb22722b8c3258af705822b4c69c8adb071647a44b38d99074634ec7138ae685830b0457d464b87462bec3d38d3d0c9651dc577464b95f61e9c3258ad31a7a2b9c01b8039165e27e44a08b3315b6039409c838b1d962b5a599d2db15f52cbe57d8f3116574b6c56d43b5876a0e7469d91c8964f38847d286fa96470e947014b1f8b3e140a58dc39125322b4a58bc23929e20eac3de823906320a2c8eb9349082e209456587870e9a4f2425c80ef00a52c563a68f5e9627036409c8ad2961f12d407b400f830e003a586c6d30d7e321c1ae8af294af1d3c3a68d5c939f225478591ce92af1ebc71e82f11a9d24c630b8bd4913b0ca412c938707324e048ef930306cd16c615482a102ea05ac29d807889f716c427d47c3863a315a2d8c813117620ec40987510fe231fc62144fb8206302a1e6c7c924250de62b4858b10f109f6451824284d71b4c4d140a98f0611fc64b405780ae2cfc0548d0f162508d652a8a531a8233d44578e81191908964118c432995069e44294b703fe1e020aacc43117502ee2dd9352815b16d400c40ab8d4e333200dc8850035029e3e485bd18fa3c44a5186db0632212400c81e112f2019c39a40a583123e84424889c80ff3bc4850407d8db64f2c03dc8291885016e0b7807880af055458b823501522c4c02b8b2700b62cbc59984fb11ca238c5a18b4701760c646278a5704d62c3a02dc0ab02aa2c5c11a80a916260294053805b161e01ec44a8a5d1b2604f406c80e516463bc425d864d0c1501ee0548b13073e014c59b82590159016e05580a916262cdc3d583cc80b307a41cf865b0f863ca4027901b289604646aa8079033a067c96a80190b62418c8fa405780f601f402c807f00ae016c05580a916260e7c50a8ef8827724c411240ab82aa2c5c11a807f00fa01ec02d805700b22c340558889066203dc58d889514aa294c0028b4302762cbc050945d0e7a429c0d38b271b46255c5a38b3b06f2377c3738636834f172c2e18b2b18ee2c8a09dc0ab06622c6c0aa8b17046a225452a800516862974509813b164e069c05d86bf162904ee05580f71112016402d807b00fa01fc02b8b0d12ae09f45878331163603dc0aa8b17046a02a458980a5014e225452a8a5d000a364c5a1813b034e042c5a38b4920c909f608e8caf0c662c8c324827d163d255e11a84c909aa255c58f458f873e0a1c3a9939e815708d444a89cf168e02ac5978155162e08d40548b13014a029c52a8a5314ba24fc6c98b3b085e377c58d800516862cdc9d0810b02762c3c08e81e9164e4a5c59586990dc2519439a87790b1e162c7764b3b94ba364c52a80a916260e7c0aa8b1716aa2cec5a14b5582aa2c5c11a80a9162602940539499161e04f40728c4f16452cee11a80a91626237c4988b1b0632118c23483ef231a078445a85bb159b1fec7c782cc939f02ac59780a9162602bca6c493b800a35e2055c235112a08d405280a70156294c52e893f1b26284c49d810b02762c3c08e8b27251602ec47186c90e2d24ee4e78b4301522c4c1cf81a71abe2d1a0d3ca5d11c6069a1cac5971bbd069e50980a701560e5458781a70e2d0e565098d9302aa2c5c11a80a5014e02ac09e871701ca1af45918e211d2e2b320aac0a9162601fc03e807b00b6015c02c839906520e540aa8b2f00862c7c59d8b0d04fa2c8c84383ef083224ea59dc0a916260e641ca8155165e08e4a78867d07de24ee49d8b4296671afc36480ba962b029c055871084fb08d405280ab094209f444a4395961e08d40548b13014a029c59b93810216372409d427f8f7a51ea11ac235165e02a4589831904fe2c5c1c78b0f072a238c5a38a579c4210ec7d288d71f12267e37d946889f7029c0558a56834f01fc03e807b00b6015c05580590d7a38845a388e30d921b0c4cf8b2716562c8c08e85df034e311431b8649161a132458f8ceb09f5267e35e86c91e4124ee47280a701563c9c45848ed883230fc6fa427f84fe08d40548b1328120ca49bd843b1bfd0e5611a899e84ff2d1c11a8b2f11c609fa11ac389072a2c3c1c78b1711da02a4589855f046a2d1c5a188df127629044474ad9908a0f62520c31914aa294c6a08cf5119610946fb94eb08c607841f78841115e0b3451ac7bd1b9d24ee0548b130abe2d1c11a8b4311be0c64476888f14aa294c6a08cf511961094a7584630b760fbc6ea887691db02a4589883311da528c58f80a500fe01f403d805b00ae02ac02c888f14b6274428184c906ee3be211ac3190cfa106411a8ead1a22079c628941091db02a4589832911da2d1c46f90ab168523b621d80af24d9147619a9362872b0e240548b1300fe01f403d805b00ae016418c94991bbe0e5449d415582aa07a40548b131bea157c20c8a3482ab02a4589832911da221453681551482196c3e4804f24a2))))) (q (q (q (ReplayFast.packedGroup 6 0xec01b826f0606080c0fd808112722c1c0378b0315f6237c76b8b0a8407020449c8b0715f60b343d7883b1f9107ee0378b0312723dd458341358102020c3268afb063216f4a518cc703c2086c090cdf30e6d02060378b03026a225409a806f16062bec040808302422b6c04b8ad712720e241c88ad301fa0ca41f094172636418437693491a9215b4942860f0122223c328942e826b01bc5818afb0102020c0908adb012e2b5c49c8b0714aa366409a838907222b4c19483e120c2084c6a48cf115ee3d5c57f413594ba364c52d8d6315f60204041812115b6025c56b803b006e09b4109808302422b6c01b8039072e0f845898ec2824324e45838afb026a2b5c090813f026a2b5c18c8afb0f620cec040806f16060e3c56987b30566163c101946a827f01bc44a8b02826b01bc581838d112a04d4569806f16060e340408939160e020c57d803b006e295452d80051ac62b7c13791e9060604c46a4842f074246340f18460826b01bc5818ae315f600ec01e8f071446296c109821f13a22bdc87787490f05048652a8005004a2b7a040c1fb15ee2b8c0378b0312722c1c57d8039007a0204579812111be226c58587b1019602943ec813f15de2b7c57f8aeb0b961cf42c4831d0a0a2b6a090cae303f60204579806f1606020c01b8039007a0484575888f14b6294c52e89d1127e364c28185010c3a187c2cf84930b961af4577869524721b5c39a80d915a6074409a412195c607ec0408af301062bec2eb8639045a07843758733015618c467e930f0d56046c0e484e3062e119c2608121269248bc305422d95c607ec0408af309fa08b400c44fd8106175c57d86e7157d08b657d8ae303f6020457990cb0f622b5c66380830c72175ca62859f0b7608b438e8605196a47e4844422d8106175c0378b0315ee24e4583803b006e00f458d889114aa296c6a08d6313a222b4136876509fd04fe04185d715f604fc3748abf26820062040caf700de2c0c49c8b0715f623944478a5514a6350449f808115d608b45858db104fb0b34456422d80de2c0c0418939160e23944478a53127e02045758037007a296c4e885030b3e14042498a551a8200ec116887104fa2b5c83d876526de26ec569906f15b508b649c8b0700de2c0c4728afb10763c7457f41fb95c62bec01b803d0e921e943bf849313522bcc0fd8cc7045a167c88684fd1a42272c5758603927e0202116cafb0f4a21c2079c32f01e507ee4d4860301062bec3a487a50efe12d48828131013a44340fd8a05161608b44e78adb0f6a4e22502ce1715f5273e1098083045a26ec56b823700f21ed60ed89ce83f72bec3d2889b01064414109813112722c1c0378b03269246344388adb15be210c0fd945514aa3a443da49a995f61e9444d860301061d243bf84b5220a084c0988939160e01bc58190cb027e078458589a900f208b40bf80f5139e4da49a4918d15a62b6c56f8e9103f62952116c213045a08cc56b89bb15b5273e07a8169034526ee49c8b0700de2c0c01d8037071a09b46748ca69353078404e8ddf27b5226e49c8b0700de2c0c57d88df11ca2c2c3218af28c072bec04191050c06226c168930e8f6b1ed4569489b95f6020c88282130f4a04c43a48939160e01bc581860321964c3c09f81e1062e4774585846b21262b6c46f8389010a2b7a301c08315f61d243d2877f0bfa180c882821302622b8c49c8b0700de2c0c01d8af30b7e239418c831715ae2bb403c936f1136066c7ad8ad292d716fc46183171b8525060378b03010614c45758afb0e921ea49724939989e020a3c1c4930f4a1e0a44dc06f160600ec01b896a85831d548ef40bb89ba1edc1cf914b186e3bac4dd4083810601bc581888f15f60b0456b87b101762bdc0418ae714aa296c5298d4113a224fc44d8a0515c613743e38aff1e3a2c1c18c87b105660e7c2858eeb0bce51aa05dc08305822b5c5738afb0176294c49f8a05073e285205dcafb0e9201bc58180bb15a60b0456b8e9111262b6c1c4940c810701bc58180bb05822b5c0418b0b15f6237c4718b0715e61ec418c807d00a6395a406c3190f624f0a05dc2c115ae020c585806f16062bec49c880d11be238c5838af30632188c6218829017524e65738a5b13a22bec1608ad714a624fc502811715c6226c57b83b71429226e01b803d228d2036037888f16051ed657d87b38e921ec412c812d1c3e4ea4663430d8f620c323d3cfa70c97331c9b6463da3ba28f2160c08316162b9c0378b0305822bac44d85c3139e237c471838907220e345838af315a62b6c845841903d2533c9508a168583020c585806f16062bec1608391071a2b4c56d811d101a375c95485dd15de027c272825f084a34ac579861991c636b469842c180de2c0c44a8ae7007600dc52a8a5b14ba358c6c9826d04260b0456d91e90c322b4c57d927515be001478a8b068c3300dc01c9208858300dc01d8a5b1ac609b41098a5d1b2629546a08083161601bc5818afb00720e5c33e8b0711be0b04577880d15a604e4303c0d90e620db2160c083161601bc58188df15ce171445883ef0c0e0db213ec7b115f5045e3db84dd0c92045a041d19915f501be57d806f0f662b8a040c039007a187c94586c90c7901be13e8aeb15f600e401e8103160e020458580cb21822bbc2e58b0d0c3227f41d78f8115b6) (ReplayFast.packedGroup 6 0xb7e412942083f307e416f88c528ee41aa16fcc870d7a346416f41f9a1fa24d435e8a89190e07e47a494af118a41ac0dd86bd26263314a2941f9918a41ac35e94771b2207e2417c4a11a0e44ea3dcc1931da5104e06f80e714090f8e08385d9232d0b7e5fa8bdb0d921afc64380cb124907e606985d903f244a442088170542104c1f187f51cb636fca2741bb98ee336c63b82df115241ac35e87ad03761ee40838935105e01dc0fc4c7791520b7ca17437986321ec41bc879a98e710fc7c44c4b81f6312a638c39f066a09649cd465781b2195a359c6b318a1295e25d8f47110a295a626c38d043e34344484c4b876e4bc24acc4fd1305136e26d8f8a8eb704646b445ad809e0e942d68079167212b497682510ef21d6a2d6c4b70b5a148201ec03d023a256201ecfe917da196c0f4905b07424a8401e8bef11be2fc24accfcd17aa042c7f48bed111e294c49f89590c350f061d68bef124a2fb45f888df188a29545298cfb178a0f045d98aed094247549e843c1927e33d46a0892517da237c0f48bc5007238745ea8fcd0d7a47ec2059203119a25dc45883c10e193116492888f17d930f61c58e26873b0e7496d864f255530de43b85b50b7631c400c4c2f80ee0c5c1508d5928dd0fae1d18d75085e0fac6e24c2d91c2491250ac9f3135a2852601ca511a091dd63a6874f110a35243ba80f502de183403383e68f33111446b859b1f4a4c340e58798825f47fc959835d087604ba5bdc32b24292d5604f809b0e0110860cf842106cd08963a4900d04492d1e3a490f70f011e4659687f50f2249ba5a1c9e913f925ae8388f3d199e1ebc42292f8844b208c09887a5188608944b54b418d7a1a3c8354b3f83fe086e199821a967703dc09191ec966f0254a0992f6966705fc3064b2f8bae3d7a595c70700f1275e28189d696370cb49fe4b13812a1822586c751109e1fe2585c09f0136526a583c60d097a4d22536c88914d92c0e62888c31b860c5c54b4aff82fe175c00dc25f00352bee2718b4084a7094c0bf467f897a19fa129c25321e90dd607b837501ad2bde0398ea505962b2a496c92d08f511f62eb80fd073618fc23e4af3a41a35ea13fc39904fd17ee44285fb02fd2bbe6908cc725b20062575c7bb22f90a461488293021d2b9e1978ca095c72f8431c8bfa95c305ec6ed4adf8e9a1d3c077467f904a1e1a1afc58d10e9034e33f835f0bb2034c2a2875721764cac15091a305aa470233fc35f004205e404d833108860bca2a4ce7504f90d7e0bc835f1cc20ce42198e4686bf0d7c19c85d9039a072c33f8adf21750d7e2ec8339013a3b9c0e6867f2176152403a817907da407c10390130bb205e49ea860d03960734570835f07092b862ec817927aa181430681cb039a48bc0a5838495bf05e41f38e470a7a0f546bb807895b701a4940901e95af3e644664ad3900a200c1894a8197f22f7c99a86bf01962fb2534d115116d285e95e8630931308cc4c44a15942633da040c8e114220202358c6b11b86310c8794a058b1e0c4a32ec5030625015e02b865c8063015c8294015802a015c0184471802a015c238404b802a015c025400b802a015c005410f802a015c08749cf80ae005486b48b780ae005445b470d802a015c38649cb80ae3aaa237c01508dd002602b80089377005402b925e9223005402b8910899f005402b84ce9353005402b90d29327015c570494180ae005465f46e380ae1b8a49cc0151d91203e02b880e9237015c9704917802a46aa1ffc05707fd244e00a8cb0885b015c00a842c921f015c00a8a68921b015c00a8e6691ef005402b90ce91eb00548b948f1802a015c92648ef80ae4cca475c01500ae4b4a473c015262d208602b80151041226e00a805720fd092e00a824a8b4700542d1402f802a015c017406d802a015c03647d980ae46f23dac01521d11e0e02b919284cf00541334575802a015c2ba46ed80ae005487046d7802a015c7e24649802a3d121a4c0150691187600a88f08c2b00544754603802a23ba2c7c01511cd162600a80571859145e00a80571235140e02b8015122d140600a805711ed023600a8057011913fe02b88f489fb015c489406580ae019223dc057121d111e02b8c4a8627015c74a42c180ae0054486426f802a015c732401180223dd2116cd991a8208b400888ac845b30145e88c3b25d21daa10dc38329a20dfa101d30f216107ee3e48516807307a4324803920b504561978114827f185411f4135840a03bc3a6823e8107032c1d68403065634cc21a80831232077400f801d022b03bc1b3408388063762040c01512ee3ecca53403b8caa00eca0b406f91c6111a01ec1e9022a3eb201dc32f111203f44c940398b7a490c23d84a8806f07a48184015810600ec01b8389010201bc5818afb002a2b4c1c88ad7012e142a00ac03b0652020c040806f160624e45838039007a48b432a80fd07c2505c57583ef05a24d2400a84b715de183c2e586a70c3a2bcc4fe8d411f3d00ee01b8389010201bc5818afb15b60e341c78ad715a61edc02783350a3a09642c382c1062500de01d8037010225045758939160e2bec3e382cc806f01bc5818939160e00dc57988e5185604fa01dc03715e604fc3018a52806f04fc529893f0102020c57d8039007a193401b89412782170430e4037826a2b5c09f8a5b1ac6)) (q (ReplayFast.packedGroup 6 0x40144bb86d69a3724943298d1b1a470fbc6a28c449a371d6c4928bed18962dc4194839116ae194c1c4836706ca3194a0b80d915be08cc5798bc5022a12cc68692cd1bca3112686cf0d023a375c2ee9391296e413431b4c4b8eb6312c58b8be69a0b17bc2fb80d9283641f2681cfdb213d312e3ad8329124a194c1c48bed111e29548198beb1cf22fa23adc92517da2e241c68b711a0634145c445ad8caa312c3ad86550f9216b23adc1dd0eb5341649286531a0a2fb21a3c769068e22ba683c425293134165f480251a09340e4928bed071e2d5c1c68b711a0624945f69499085e34168b78b9e9a0707a44928bed11be3b14a6c8bf099ff0c642e8495f867608f418c85132126408c00c461d8c3a25420f9c92517da170c0f98f54844f1ebc2de887083e724945f68aad116a0af43b284fd0062257c11381f30e8a43aa67bc92511262fb2675c7650bdd32fe5f380cb180d269627f8031134a3dd4200433791be224c5298d7d22c21972108c3370421028e3a48cbf01460cd44454a858d7a41ac9958a84997f1ea43a484bb197e33a61948333222532fe3a480a311152e4e66386f881473bc425d8ea10f5238d465f94a125e635440bf888904261d246e987fb19d2208c09890ad0146393c42f886129822e4c29083a100a12e4e1c4864d28aa50bc8498bab1eea2e4c0428ba899d31ea43a491a509763a843d48e3504b2097ca50817f1dfd33462128439086e232c4198ff2997f12ec0bf82331c6921463a78850996320ec43a4b1382fe2c4a656ca5d14261acc24c870c8103362c3598080837f0c642318df5242606fc6634a0194aa27a46a088ad1402030206dc321021a036c89146578cae0d52508c0d90c1d0d265088a6b14f23ecc38788ad11620d242ab88ee993b0ca462d4a578caa295a50cca191c4132666a4912099072dc40658b7e8a1b33c442088712242143403c85370b392a263208a88804f009c0158270960b0e4488749c983d20e6c4e44a8989ba1ebc77585e1296e048c3194a47862221849364a1f8db6526433346fd862e424a246c5bd0c9a4fb478886fd0e6e0c5c0f0848c94131eec25d864d0b7a01fc290823700a101fe3dd84bb0c9a16f4987807f258d16b62d68b05003126e6293867092970edc81348a3964652da359ca5d1426294c67a9374869f0e5c2dd85b51bbe53aa011c023069e1acc45d434f8d66040c60588330832310c2048b8f0ace1ab45d2887717ea0c6499f40239c62040c605834f16ee008c621807911861fec4118bff1efe228c5fa88e311fa4bec5c748a3869e008c62188c310462ffc3fd8b771812040c60594cf23b22e3a011c103181620a4461841908122e3c5d2933f17ea07a40118ccc869f0c641db91eb1906310a0fad4391a21008e41980231a221c9ca1c40238c8a313c0818c0b157220cc451854d105216ec46192e3282221dc1f7840900462e3c18c8ba51f9a2ddc18e838d112a29546ce90791ee60d3c85b81f5179630243a184129147040c6058c43286a1fec4118bff1efe533c5c7862316ee0e343d6c21f23a1188e18c86228d671acc3d68b5c8f87128470546b398a21a943598823179632640cf8f7f11462e94a1987c3171d228e0ca8a4a8f5b31443578bf50206302c47181950336019c3d68a4b17491eb6462908b0742348c00347998f7a0c6495b9212820f431c083465f900641ea313c9770e190ed619880d30bb244a44208a1f160252c464e932a811f43f4047439d818e307a1aecb9101ca2d7a047c65f0c4e4b6c5ff83b5177217ac083808f22ea0ebc25093d113de24fc492835d190e2f6c94b810b073a0ca46564627811e3e342f583b50cbe3d2408389250b8a189a331d03d1e7d197e68b808f076a228a2d2c7550ea603bc61941df833e1ce20abc1df0232055a1f5c0190b6a1b9c6dc43c7894239021dacfe9011d0ea61d1842f07d60e041bf84071da60f54523826281d30574074861d125d090e01680290be9074e97d8e2a825f26cc3f0408f825e4664047412f99a2074c09785eb1296198a097ccd10cbe2ee409783a917fd04be0e981f9011e032c49285c50eba3e5c4f789f3136629ac3398243295e0ed41e389851a1e3dfc0978a88876b169445943a9875233620e9c1d3011d090e3cc85fe811f090c64388e10bd6336c68787ad020e2494361808f000e33a2047c243190e17ac66d87ad020e249436185c51a1e43f41d188e10652023c38981d127b20ed463b89b9084a233453c8a77196227cc6a089e918da17bc83d88b10ce228242a8875f057e32fa1dac243190e17ac66d87ad020e343c1d188e11d4e3b0c1da83ef01b222c4a568a6a99d317aca579477124a17141f583ef116234a45328cf5136623344bb86710ce606c42c0870c999f29441f44cbf956a00c265ec0e50015324e67a89b3246d090e4a58bf51ade090c5c592db17e9090e2f5824328ee2492121c5c521fa014c5ac8bb50486324a1fcc3f90dd92bc608190c290bb21745b54a7d8b8a2bc2488c9fd135a33ec53c8edb0be2126c4884a1594f2285453e4cbb848e469265ac17507cd32c653b89e914f227cc2f881850ce532867cb8bd0993b33c4150817b0fea291c2a1801893af367c4eb4c8f91ea1daa640c06513c931f69da91ec98ef07fc13149b1a10a031a224c09b08920bca240c74d09021dfa196c32d1361) (ReplayFast.packedGroup 6 0x545c4892517da0c642da886f10da2dc400c92e308662fbc5cf88df22d9016622782f1084a00545c4892517da0c645b880590d7a3c445f8842f173e0dcc5f383c117de237c79d43c183ea32e21b9c92517da00545c4821f06e62fbc0fa88c30ff6204c8e98bea86e7237c6488a5880b30c645b8845708a624945f6801517121cdc39a837317de37ec5f888df21b62954002842f173d00564928bed095a0f0400a805883e724945f6803d0a9106b652a8d4104f90056256803d124a2fb41a78ca7002a0c643158d28802b2fa4256813d178a06a45ab8b71124a2fb401e8ca714a624fc67a8a5b1ac629546a08cfb1b320cec556879717ce06b45d9846117aa3f3492591fb21da458400a92791eae0cdc4868a830e19005601e892517da2ab40f9821719d6005439f8c68835b04f45e281a916ae2dc44928bed094206b47aa4797895a06a45ab8b71124a2fb401e8ca714a633d41cb83290f4a1d248e682130f2e2ecc65d8a228f2f1d241cb8cd10e0e53aa38ac43929d518ae1d58a408c0f201c223451783ce33c2064c0c91b8912b68558bee88c32a245f4427fa96e00f44928bed072e3cdc035890b04262f9c1c18ce5146e18ac5f5897317d107be4928bed007a224c6c58aad06922f920d6c03d124a2fb413f81ad08762fc20d6c425009224945f6803d112629746c98a5319ea296c6b18a55133635040f781ad119909fe1cb832906fe34bc123810b14463654109860683df01244928bed0b92171c440803d155a10942178d89191a2e7c17387150a2e244c301905f03de2c120d4c92517da00f409e889314a633d419481a90b823f34954811d0bba3e9c6e0842517e2233435e937f17d106a64928bed007a04f45e2889314aa33ec69185f101b23c0209ec329007a24945f6813d0ca606a45ab8731282d06a6492813d0ca60e5c194906116e209fc5d98461042612b49a48af300f23c045f38da105a608bc06c81a9012912b64928bed007a04f45f2865316e209fc5d9804908c2084c6938247012212b45f8889314b6358c82f82db14a633d40948aad0a9a240c181833b07de0adc10183ff088e15cc8028588895b224c52e8d931aca240a230c92517da00f43cb427f924a2fb401e813d0ca6224c52a8d41072e0ca413f8f3506c909fe4928bed007a04f4329889314aa350413f8f351e0109fe4928bed007a04f43298be51126294c67a8397065209fc0ff809117e20dfc2128ddf1b6e23345ea86bd276109fe1b083970652418404a827f0d821c1c579427f895a05fc109813d124a2fb4094803d17ce08fc51b82cb17d61d5c10184d31f9d080e1cb83291bbe118490381bd183d04f61cb832920c22dc410190871e020d945ab805101b2084c09e944315e601e404a936517ce3684165827f03522ecc256834f10ee146470294ea835324945f68397007a01245118f07146e091c52e8beb1b261d5c0d4427f924a2fb41cb803d0c9a225451b8bb314ba2fac0248a231b261d5c12381a98272042c1c28ddf0a821fda09ec21316ae1c2c01e892517da2ab42a6827f0c9a312c5d980491e0e296c52e8d631b26417c09c8d65027a0adc0d481d909fe254213fc6a704262d5c1cb8329124a2fb453881ff01222fc446f821b105a175c6c68bb284070e5c5b883ef082a4d24987827f16ae014410180d918962be42eb8605096e34cc5d94af9a692105498783ef16ae080c06c8c4b14e200841cb8d33176612dc2db8af90a421cbc10d8793208d34ce625803d124a2fb4783804914ba364c09e81d10155312e01e892517da19345d98f07009229746c981390216370459f420396ae4c3c1cb803d124a2fb47618203042615943268bb31446091c0488b3f97e21d7e46f89028acb3b0c59f8a7084ff1054987934903d203f43288f230c1e12dc576403d8eb61d7c2b2803d178a0e244928bed0abe2fc401d8b5707222dc4194834f063209fc04c8be7111e2954520903310ee20545f54a7182fe355c589403b83d219440558f23269237d401d8aec8acb1d7c4928bed0783237c02cc55f17e100f63ad892517da0f045f3803d07222c5c5b8403d8ebe1d6c1c48b57007a01642b2863d95da475202ccb570eb60f045f38b170bd63f345ea803d17661d7c3ad83c117ce0ca46258b9f155a14146228bf114aa294c67d8d4119ea24fc8fd925b21da102c1a780590a0629c41894059924a25dc5f486bd0e921e9481682df0c7900f63ad875f07822f9c1c480591bfa2f546228a5519f607a42f5803d2086054a1e0c75f0eb624945f683c107220d3c2af8bf116e20c643af875b071224945f6888f148234a643c8d1b8f622fa2520c83314810f0645485eb0ebe1d6c5ab8d1b0a0a0f0268dcb570ebe1d6c1c4892517da15940218bd5176612849314c4b8eb61d7c6258389080634162178e0c989724945f68b71072227245ab475f8eb60e244928bed17ca194c6258b7107222d5c68d8d29178a223c3af808324e62fc4835806f17a91d7e68d8be70eb6312c4928bed16e20e446948bc50712194c4478a551b3233ec7b18d0509422ecc4a2875f0936350440382cd1012294c5ab8aad173e46fc189891703da38047e687c71e1934a64928bed17ce0ca45ab865317ca2ab499380fd282e0f849cc8b9f269207fc2a6809125522fc4835888f14aa294c52e8d8b1a8233d45098fb31506))) (q (q (ReplayFast.packedGroup 6 0x1e5e1cb809117e224945f6801517ca238c3928ddf084a0ca41c18c4514a633d4465883317d21394323475b883240aa392c39706520dfa377c425124a2fb41c380131a5e0cc45b88b8924ba2e7a357cbeb002a2f944928bed11e2238c464468b807a33da2d7c5af17d1185e0c9801c8b5f466400a8be5124a2fb45f888e30b5e109430b8bef007a224c5298cf5191a2334419906b27223bb230bc5af084a24945f6801517ca2fc447187590d5e224c5298cf5127e008434585c10a62468430b88cf099220cc77646af924a2fb400a8be517e2238c01083890666097c34583830b8214c48d0810b23e2186a2d7cbf10eb200841998fbd04be042c1bf83890dde2fbc3578b9f07a60aa42d746ef924a2fb400a8be517e2238c34585c10a62468490546af871224945f6801517ca238c4498a55000a0e5c5c44449838e1122315cf81173d16c642193608b5f4f8c9c7454791464a6228bca9f2209130e0928636895b155c2ac857e891f05fc4e28b12891b0cc462f84578f720fb2226c92517da2fbc6488ca683e70e841988aaa80b331242a3401580b2005421e81f317dd10f642f88611052314462186af03ce119c39a842b85fe07342cd801883e7016400a8861124a2fb40f988df17e2212c4248f1100321134033897883e700f400a87fb124a3dd45f64015887a10ac5f781f317661b6c2de892517da00545c4845714aa33ec6a08d9d000a2e7c256848f091a4c3c5f88317080a237c456887b0f7630bc16644ad88562fbc4928bed002a2e240f98bb30db62dc41c685bd00b220cc7d6865b120a1af45f888df1e99123e5e2892517da2dc41c685bd16ae01445308f170bee22047e684931e3e1904290821f0f762f9a22bc92517da00545c481f317661b6c5618b70887b2fa42158bef124a2fb400a8b8903e62ecc36d8b71071a16f402c88331086331c5f881e111be24dc39a442b924a2fb400a8b8903e62ecc36d8b71071a16f421588c3299a0fbc2048b57189e2e7c5e2831d196639b2215c92517da00545c481f317661b6c5b8838d0b7a1aa46888bc508360c5c43d87bb17ce225400a8b89043e24945f6838d14aa4cdc78b94e116ad07ce5f48059002a2e244928bed198e07cc1c6838f16e22d5c21c949883e7016441d8beb087a07cc5f7892517da2f9c00a8b8908ae230ca1a83ef081216ec5cf935308562dc222bc92517da2ab43548d11178a0ac4250889514aa366467d941d1d62243a229d00f286907ce4928bed00b2114c5f888df17d220ec0f9445380b2210c5f4443d887a392c5f7443f863228d221ec43d17d60164419892517da00545c4870b155a00f45f488430f4a432c5f881a503c2237c7a68ca70d7a295452e8d41000a364c58e8b9f0866050439a887b06320c5c7ba88b116e24c3c40183ef07fa2f142238465129a07648f383a116ad10f63ae8059124a2fb400a8b89155a1f3c8e3883d0e9621045f78bf103c200f446f889114aa35040028b9f086622c41f783fd07f6269423385090a9a219418b895f0f010dce2de87bb10e101662298be900b210f421f879916e20dcc5f78015171224945f687a5219621c443986ef0b760c5c5f8807911be45b45cf816b199e4412229c92517da0dcc5f78059087a10fc6a481e708ce291c5f888df0ff600f47ba443f86e62fbc02c892517da10fc0f988df11ae2fc221fc01517120dcc5f7805917ce114c21f8a55000a2e7c52d8d63087a00f422b8deb08c20a9c15085b50b76006403c816b1b8911866f5850917ce2494438887706060c645b887cd043e09a43a882470fe2016c1f38339090e1e8a22bc015171201641b98bef087e29546a0892517da10f40028b9f08ae2fc446f8ee088a710f41b98bef007a01644928bed002a2e242de94a316e2087c2298a5514b636646a080051ac63d9c5cf8beb0a12115c5f888df08c2123c233830304d23b8412385091bd60cc46e2805b0fe21d5c0678386891f528c2de805903ce0784678801910ee44848f0845f00f2098c29b8e2b110e0dfa230c3110a26145c43b445791b6489c936445386e610fc5f7443d86e62fbc00a8b89087a16ec8c68b9f000a295421fc03d124a22545f6443d87de10f43fd837317de00f44928bed116a237c42a8bf0887b0fbc1b98bef007a01644928bed10ee0c449368b3e86e70dcc7258be686e701641e0843d087e0dcc392886d08cd10fe21e8059124a2fb400a8b8903ea230c3fd881318a22fac0f3873d08ca119c1c483190f5a2dc221ec92517da00545c483ef0812310c5cf85bb105221dc18c8b71071a10ae10f8e9c87830f0462186ad0b7620a439a845d10ed0f06178837318a221b47fa43738b764b8ca1a886f0ee10bc60fa88c325fa314202dc2a7054216c400c853725fe016a13dc1f70f6901ee6218c8908c6079c2614059924a2fb400a8b8900b21d6c1c6838f17de2dc45ab8ddf063216d443b807b0c45016600a8b89124a2fb413d8bf105e22fbc46f80590b6a2a6c8b58b9e80b324945f6827b17e20bc45f788df00b2005443b87fb194e29546a0842f20310bc613d8bf100b210942d7887710f207d4411882918a22f9c62192fd0d7a0dcc68d8b7084f7016421a843f087a3c445cf801905e216d4215887903ea09ec45e42f1924a2fb400a8b8917de123c6bc405985e201641e0843f01590f0602c8bf105e2) (ReplayFast.packedGroup 6 0x294c67a8d99118a0a7c41b8977191a41ac212802516e23d9c5f387490f4a2bbc52781251f7a407a14fc01517ca24940968bef0ca62fb401e8be9112629546a0813d1712065c8038aad17d6197c58e806513ca13f44c1847b12c6111c0028b9f14ba284c529893f19ea296c6b18d99060e0a7c0d280890d9e49dc4668717036a00942d38b711ece428c5f384f70e921e9430f8aef17a90a7e13f86cd0b11070636780871191065e5f4813d171204b45f78925002a194c5f6803d112629540028b9f107635043a888ad11621fec1f781458fe21fcc154805b1b8901664928015025a2fbc329803d17d204f45c48bed00b205145f840598382065c0e68925002a04b45f7865317d204f45c488c50dfe01645cf92191f25016600a88c50dfe04b40cb81a50d7a24945f78653027a2e245f28aad00b22fac345827f94aa294c6a08cf50582232202cc1c117d21e943a48197039a071c09e881107aa016441d87c70fe2521ca6f829f0f0d07060cb81a50d7a249400a812d17de194c01e813d17122f945f68aad17ce1a2c52a8a5b14a635040028d6319ea070410f886517e230b42269279155e401c27e8788838304f45c4812d17de249400a86530d1629540028b9f17d22dc40e08f8117e1070609e8b89025a2fbc49280150ca61a2c52a8005173e294c67a8d4117ce065c0e681a5013a1af45f48be5155a231461686ff155e401c464831310661abc18c87b1248e330c8c6827e832f1af400a886517e21c142b9819717ce2fa44928015025a2fbc329803d17da04f45c48be5155a1a2c2268f4d14aa0ba46cc8d41000a2abc6169007173e13f451f802516e23d9c41c4197802a2194382859b032e2fa42728e2c832f249400a812d17de194c01e8be917da04f45c486ff028b224c52a80050c5504b65f4801517ca24945f6812d11c646645f8412d97d20054096814517aa065c0e0809f1ab507065f4812d028a2f540e08379039a486409681c106f22fa40a28bd5032e04f400a8007173e10248e08a511e290de65f4812d028a2f540cb80150e0a13942cd8e2c83832fa4096814517aa065c4928bed027a2e2400a8be706f22fac39e81c10e0a331c21a8b71071a224410f88fd14aa1fec6cc91e1189e1dac3dc8bb2886b0c643d89024838304b40e681c11a962fa4096814517aa065c4928bed027a2e2400a8b71000e23f45cf87fb1fe10de65f4812d028a2f540cb892517da04f45c480150ea220ec40987c718ba0de46df8593111e2dc4003908f14b60e345cf84331ac610242304197a20e1bea0a2c01517d204b430891990dfd04b60cb8be9124a2fb409e8b891a322fc40a28bd5086a0e345b88dad17d200545f288c91b6e20cc2128587110e04b221ac14517aa2fa468c8bf1032e24945f6813d171200545f2889314a633d449f843511020c746db850992ee102c6be870c886b1fdc4928bed17d2224c5298cf5028a2f5468c8bf1032e35c4264843517d6487c464873d106638b45f3443597d2346409e80150ea239e441d881318ba001c77687f3173e016c5254145924a2fb409e8b8917d214244498a5519f634645f88197002a05145b88007173e10bc1989275243629446278f15178a29845f39131189905164928bed17d214244498a5319ea0e7c05d8259119a10d421286ef00a605146d3419797d200545f2892517da1af468c8bf120d6142447181968a132fa409e8b89124a2fb41c4838d071e2dc45ab8259023a380c9db94b7272218da21ac24f17d1065e627813d17d21af400a8d1920d610d45f585090b5e2f9c90c8007032e2e7a2d7cbc5124a2fb409e8b891126296c4e88a551b3a33ec6cc8be9155a1cf42d78b71004a02ec5cf8bb30d8a012c83c45af8e7a367467d8d99043e4cdc3b5935b283a3b8c9ac89a88a1324945f6813d17d2224c5298cf517e2005421288cb1066377c272842f06ee001c5cf44358d7a2fa400a843519ba41aa21ac6bd17d204f45c4801519ba2fc421a8b9f1f261d4412c902f1bbe161c00980f7024a4e3c9d1443597d200545f2906d081210bc1988509296e316a13fc50906720f9c1f28175054e423a0cbc19708124e547c2902b187e144c10641ef881210d446c88d728d237cc4308ff083d71ac44df40598b5e1d2c40889d5096a12f419c805902de31aa0d4c977195904f65f4919917e20ca43ad8bef10aa07ac5f5833b002a249473c813d035207bc35e906b0f8e1e5c13f866b0f3218ba3adc1eb0eb62faa05bc0b70c2907ae4928bed03d62f9c42a888f14aa36646a0886f1fc62fba437c92517da07ac5f388550e7a106433e821321b23aba42ac925002a194c5f7841912da449488486b5033e50ca0f5c015124a21540f58bf110cb46645f441eb802a07ac19d8be520da21940f78bee90cb07ac00a8be520da31145298cf5127e23245f488330f4a1d24112879b1f9a132449842bb900a0aec45a485f900a0fdc45a48558ca623a45f7483d846649223fbcc4f17891ee62508bc483d71e5c0f58be90f330e5c27284e304be09849c28041183d07ae3cb87cf17d2097ca5b81eb124a2fb400a8be523322fc44718bef007a3bfc2a441eb924a2fb400a8be523322fc4471879704b22dc412f82470cfa07ac5ab8dd7195e21140cb8e2d047d07ae33e821308320e5c00a892517da04a4622839114b6358c134830303d5)) (q (ReplayFast.packedGroup 6 0x1a6400a46978d2e005234ac6950029150e2a180148de31bc400a45358a6a00522a2c545002914f629e80148bcb179400a45df8bbe00522ecc5d9002911c6014847092370c744a049118b962442013c027123508d61cd8d0c8013237c11a4003800600221d5c749238906fe1d581be943300845a3486393aa218a1fcc3f707f11dd621d8a188523221c3ba400180020a423d3c7af0f4d04262e4810892e325c448f4a0587424522381c703123d279646f9160841b0684106428781ee0a1a4e2c7fd1d050bde17b891e91a71ac44694165a96e05921edc3db0cc91bde3de86f6937317144dc49ab872238a2209c029082526a607b92d0934b0e6c786410f8002043a390c7c90e41267e3a88b3092f3157c9bd4973805a26a24afc749186524de447891e926b12a49df4445886e3932199c333088904f6197813c83df45540f741f39bbe07ca01dc3ad0075094e2eb825289b71ebc26d47b78f6e31c2498c33118bd24962eb8abe92430e5c60f490d8e92305a485c0672279241632a928291e7211459448e987564b223dfc7a919dd176e2ed87be91b71eac70f430980ee0c22451c751221510ae1d2842a911b210c37c486f8eaa2bf20e2c1c521a12196949852690ab4f3c293484ba03a12323fbd3d70bfd141e23f8506820304040fe4335809e196c0ab83348917331c245433584b2013c19a442b823a2c8ca5b842a8f9b3b1c0c446898d120052347c68f00290cd619a87b726965164960442b84b24d2c1c2888701ee138c9d1842b0c6d1a4e349801489171ec412c8377278a36ec2458887050d1e66443875504c21d4c3cc47cb8e9a1d3c09147b9862221d23ccc123070d059695e81648f2f1d443cd478986fe0e5c1cf8006811f023c50f4773811e2a023b1c08f1f0d015e04780568eb7023c8c04705811e361a37fc08f16491bee04787728ddf023c82a46d5811e3092367c08f20591ac6047942e8d5f023ca2a468b811e5012335c08f163119a60478e588cc3023c3304667811e2fe2332c08f1581198e04786648c9f023c6084629811e2ef230bc08f0cd117fe0478bde8bfb023c33345b7811e19aa2d8c08f1f6d169e0478bce8b07023c5b0448d811e302a22bc08f0f9911265a484371a5e001a222c1251bdd0f8e4bb86e287b700b4552926315510ea60bf80951626453430542f58cc61e6a161c63f01f63c120b1c1630ce9032e04780cb002a2f7c2e58a810ce109e63018980838f032c00a86bd0df641cc5f041898312111419880cb038e026c13c83870b060bd413083e507da23cc0c9801e84f3071c065809f088a123417c8e9a838f071c74f85ff03963c444cf41c7a96a0cc42228387038e222c1058f8104c5071e1988445070e032c13c8263040e0ea41f681c70bfd09e6198844501963ef417980d505860ab41f2819304f10d7e2db851a858711147de8331019601cc13cc01f089216c20c4c189066211141c383db04122d1417a900b055a01dc03982c3066211141c383e304f21bdc442874d15b60064424835f26c10f6e198844503120e1c22b820705ea0f6c1794457831252d459380a5066211141c3845707c60bf45aa936088af0cc422283ed01960ea40e388d887c7098c4218e2d0f4a4d842cb9319265d062622283310196062422b83e483130f8c22283310196169c17c936103122d5409186290e9a311a2d3c2f3055a01cc76943e3888a0cc406585a705460f8a2d3d3e307510f8e2ff83310196111434592af03961bec1d7c3a1024d0ea61f2861707d907e619c8cb480b71fcc02d87f082cb03b406b410390960062069c5ef0be2038c4d4408f82ca040c86180d325b6345c85e808f07c624d20b2c0d3011e1f2c96d801502ca172c5ed4165811e034c3e583af25b6059464380150c9e040c86181f9218e345c85e833b16ba2fd455c8bdb11c224d41a483a90f9e26b410d86d503fe23ac7538a651e690596069808f218e345c66287cb0c9e26aa069cf4901a5044e54b88c281a7169c5e5888d01a611848638f2b02261c2c66d8d0f1355034e08188c502261c2c06994af21862384a29411397ea169c0898bca811302240b245a5819600521adc35b1db10ed644385a487530ca45318b3723d9096e12d84a8874f1d5c98543a384022aca1abc56f06ad041e2b785610fe9034e198808f075217640698b01230a0ed2069c3a3011e0ea419885d91116034c083874f0e921d348818e7d29ba0e9c2fe8ae0874f0ea4198808f0bb2222c3a7874d02f6183434e8e62820f040c8618935011d034e2178ffb074e0ea4198808f0bb2222c069903704520e04179817b091639c40838a388d17081c22b820887530ea457842118eb208421d4c3a319b23d2404783311a1e0ea449a46538e92311a315c33118b5023e08190c3011e31022d7cbf518b22f2a2d3c08f15e1149ea578ba888c3321c60c444d8a56149c502443586520e0c48591ec883f1d6459043798662311c62d87550ea6407c091937f070d052e08e8331223a18dc2718faf21720e1c7de814b06ea05d475942a9a53e22b214fc39b0652107c632938c832f1b043bb8920827b1d3c3a48adf0ef20e6c63e403390fa1d8c019412d9c02126c48b40598e9a3af201ec3210c0500565f48059002a34645f84015825a2fbc0cb8beb027a2e2449280150ca62fb401e8be900b2224c52a8005173e) (q (ReplayFast.packedGroup 6 0x16942308667063a27641d083250252220443f831b18da189c4fe8a0f200a2a5c24c823505f6177c21392a91f4e4dfc2464235910217fc3b983e30c350456293831d13b204f41d08323064a169c094831b0cca1064a19867d053e0ec406c8233022a11b42598615046a24cc2ff87730cba179429c86a3150119764408ef313de24fc4d98fb90ce606bc088403f8582022486887fb24ea10bc1d0831b091a07cc3a487a511e60e0450c803e8c4f220443f8a7914ee27cc6a08c6d0be222c41a189d88beb25dc24c840b0dc50ff616088810112434432786650ff617d4313865d264e276418f832124ea17fc3b986f311820ff2379c08921a20b042fa865d05ca463232ec31b0a4e0c741d089d9210e03f49a49367097a2cca313c5f501124344160831b0bb2189c293831d0742276484380fd160d189e2ec85f5058249d42178a608beb0b0418d808921a21fec2fa869d058a149c72e831d13b117d6160831b011243442fa8527063a0e844ec908705ca4d222fac2c111020224868864f0cca1fec99389d9063e0c8493a85ff0ee617d452583fd923e062440286b114ae0ff43148ad3089a163c3388b43233917d6627819501124344172866c85db1b0c1a442c18112434417682c1072e0c6c3fd85f5110a189c830817f114a2bca313c8850676247c2c186670cca169c03594b70bfe1dcc24691990f4a11843588ef70692283c8dd45f59dfe12322beceff162a2cea1a0c5b91a490b761cb906115e612f430686050d823d1c597861685830b7417689d9063a149c0c486b108c210bc48f85831102022486886670c9e15f41608e8b0b4e01a473182e582621232034c5d920ee183425a806902f50b0618e852710fe0c6c333866513de33ec4f98cf51452283c535921d11620b041f788c907ca1af43b9828d0bbe1fa4291868885bb0bb44ec831d0a4e06243588461085e247c2c1888101124344333864f0cca17d42d38e8b13de27d467d89f319ea358c5078a6b09324874458900705820fbc19e834115a6232c6e285031fb60b9416e909f04d207f22fac6b113b20c7429385830636199c3fd857d058b10bc34e86a1231a398c03c83e5058a0a7402c817a8afb1184190831f063a247c40288810cca1b0c1fe844d0ce227a45078a77243a126431388cc87fb247c440900707fa299437f89b3268d0bb63fd8ff1153e149a097c12f13dd02263fd875d0dde02247f88526859310bc1f2878f05da118c104948c839b1a8c03c419fa46a1f820a5c5df0296109c22088470f324b62044c75d039a1bbc3fd80890cce11843618ab281131fec32787ff10021d7437781cd148e2a7c2f5873d091a02244ec819f0591109e37a86f10031067e20c867d28662acc0df88c3033e1a4403b823f250a4aa450542c988c217fc2e189b713ba3ee4085893d136a281c33287fb25ae1974559408988c220043ff873d0cca1f540448835106e0b242ff85c3136a227c4ce8d0913ba4d647dc84470dda16240d783d0859320dc41a883310021ffc39e86650ff6109c2be94df03fa087c8b884470b1206941648a1d194a18a415287af1b5e377c3cc80188afb1cf4a1444278b8a2aca044c7d508c220043ff873d0cca15f421385f50de617242e38aad11a2086453c8a771316266c515917107a2019427f89db1292022475146f388c21cf496b45f58e7a1994534442790021cf433287fb084e10a455985c5104e160c2fa8f31116e1f122fac5c50bea281c88a457d88c21cf433285ff0b861bcc4da889f25ae28b46848c8526b215f437647d588c2200439e86650ff61f545348ab3917622e43518c42904f10ac0fe8f910c521ebc41345f581ce27cc4c585f50eca45c2556c66525ae23443da8a79062627cc4c591710eca243a554c38b0b0529a62e289b525ae281c213842914d219c254bc10b023a2a5a54fc31d1956276254bc1830bfd291e3ae8a470ddd2a0634492a5002929d63aa8a7494c30cc42468c470eaa1d4c0bd82f316aa1a3232ec835106e1f4c33a815f02ba19720e6c75d0dde0734523cc4f0b4d07363ae864f0dde0734520cb270bfd07362d285c50e7a1fec3088a4113b2123468c8d4f10862d540e68019054a163431488711f221ec40fe4a418ff632aa51ac9e9146a14ac3384a3593d227ac3f0832311ed287e2708e2c9413191c31b43b58eaa1d4c194839b0ef24d2c1da497192e22d8a482cbe1123e35c45e8482789ba3bac78d47a98f521d2426e92a7298d01fe03f89051a92295a03fca0900fe209c5754a018876353c5c746138876184a4afc8e50b96295450088031da9250619d838f10ca00145b148fb91f62e4a1dac749076924963aa825f23490bee95482fb0bb9151e254854692231b4c48840c191ca030211ac0210469000e18f8002837f1ec40df406f8d9201ba106c0730419016e20f805a903b221c4af413d8e9a04f20f7cb2703dd1ae637389248d6f01cc40e466d8cda1ada35ac66d0d711a4633686b4803b19b400e401f8cda007a2f4c66d0bd1152e336854a802b1a4400a468d8d1a00520bbc177002905ee0bd801482e305c400a453f8a7e005234ec69d00291a8635080148d4b1a9400a46818d0200520b6c16d002905ce0b9801482f305e400a45398a720052351c6a300291bd637a80148dcb1b9400a46e18dc2005236fc6df00291a6e34d80148d33) (ReplayFast.packedGroup 6 0x1e9414e90cb03c21ccc382808f27e63e9c43380f719d211fc71641918bfe070c2e181908387169c0e1841926920b9437741c38b4e1fec01f81c30d524c3c377848d05a244120e1c5a703861fec01f8013228a0ef4a1a86ef091a1e947359105143251e41688c2104790ef655193e08387004c01f918d080a1a9c2d4801e832300fc2af85eb002600fc3fd81c313b210641a793490dde064414ec7350d9e117463d41918ad639ac0678dcf032221c20e1c5ff07de00fc3fd81c30a4e463420486ef087e07f414e8583003e03941c5856b1d1a27e406789911fda1e1a14ec1f30919070e19d85ff07de377c009803f0ff60efc18e90a713de261c0e186ef053a160c0f483a127e64f6418b80190846046448c81ce853b512473687bd03f9070e2f583ef188616ec35687350e5e07a404785831cda07f2009c03f0ff6004c37781c31186344438f871d03ea0c5c2cd82419bbe119a0e1cc430d5a22e2009c0cf007e1fec246874921960ef40f081cb1a5e3ef4009855d0f01004e12c8012824f16d42ca92fd287d007e01f87fb066210bc48a86ef003e049c3dc8dc507ca05cc0e18079062e0a6414e8c37003217942cd85950d11070e2178331024e0f946e287b900ee16ec17c82ad003208243708535070e1cbc34486211471049e0c4842f066246342dd812707da05e40e18a390dbe177c312868905fa14d400c41c38b760e041c3845908b60bf40e18734826704cc4ac91ca803f1fec48a86ef007e007c0c4833104824d8c3de8319088a4f1a120d18d0b761f5c4ec858303fa0e2c275862505fa12a439a872f03a2190431c86290b4e012412042fd86220bf443b4625a31a16ec21783310f1e0e1c22d8ccd0c4a1cd2275d18d0b7613aca62848c89d746342dd818909d61cd40f0845d100513ae8c6842f0662070c22c8d7509d6072c22fc7a52195070e2dd8dcf10ee0f743d2885a824f46342dd8405085e0cc417c82ad0386081c10d838708b6049c0e5873485f30c4417c88768387101415684a9040e1cd422d878e803f00fc3fd89150dde10bc1988dc507ca007c18b8311055a0824164838708be070c51c80190952339a00fc42f08ce079c0f0801d085e119c0f081e71006007c43980cf8f4a123200fc09f0662450c17c838707d2007c0674803986e0064422848c8faf10bc1cb84031542118c11d823306220ab45bd47d58d2e1a6c984902310f62a6c3b847d182f21b940f0868d0bbe1c123e2c5b50dc21cd23dcc1790dca0f9c444868c8de71d0c37947ab8a2600620bac175039d05ae03c816b07cd1d3e2de8c7a8dff1ef418c81e11b9e424a243c487231d1bce3a28412850b188c3de83191fb2014c9e382fd0509190e3d28642807f00fc246467d8e0e47749a6430f8b8a315a08ac8870e9a1d3c59387751f4a098c08a42318b9629020a5c39b23ae269208ac041070d00fe01f8089a332118201fc08921a21fec246811513b2052c01f82332209052e08a832913b100fe044803f0c9e08c42d3814b0919095e9e98197824a24820a5d0d10e921fec3d2877f0926065ca6388c50ff617fc2e18edb267a27bc3eb89b3061e19c433e4115891a022486887a50e92193c01f823104ae149c08a85a7029617042e281ab19c51976349868d0ac238da160c3390032393c92782c08a1f1af437a84270e1e331c2cf87b88357293c37a8aee829743443d28749022a199c0a586bd0d86293c2ef8ce2829704543fd88c50cba199c18789ef035629e453b89b513d21f5c86887a50b4e3a2c338814b0b0506ae1878a0d13de169c46488cd12ee20d49ac8e8b0e2606ac32441158ff6231432e85a70cce17fc3b985c3022a0c3c4f78a0d1db61bcc7cc870f0d9623244bb89d709e61f44533430f99ea26143e888c884af0224868848d0e9223143fd82570d621e944b442579f26022424686670ff6095c470830e84af0224868848d0462169c01f82570dfe17fc3b990d10ff6199c3d587490efe537c9a98833108a44342878a1511911bfe212921884af1fec86882570f561d242d386f31a42006446d8259024a004a379c6670bfe1dcc56b430fa1a21eac3a48969123d095e3d58749108e095c18787a110ea141c3bf46a38f7a21ec9e3887305fe0be41f483e502e6221c72986f68cfb2acc358465d9fe21ac2129c7cb111508c604490d10ff6313c118848d0e92028c09887a50bea197412983190dee186c07a867d1f62308233ec7a50c361d246908e191352006232ed1050a4e231432e82330d5d19763d285f50262149c46286af012a2132118c08921a21fec246874902621e94882918d0bea189c100cd211536080432e8aee840344143d282310402393c03c816b07d1197604d817507460fa2313c0a302621e942fa918d220a1e943a4842f161628641d183e902ea05bc663949b00f238b42c58af68c371d3c71c45f58e9a12d43bf43fd8e921eac900405d8f7a01721f1c6c11e8d065ea63877280bb08e402e81970f0d073635281cc858305ec1f6429f8bbe39fa11ac1890a4d04562ab855900e2379c76d403f910221fc04490d10cce193c33282c102520ff42d3803f0a4e0c9418e89d9022a247c4028803046a0a7c2ff8773146a27f45078a772516042c6e084610d6217d214fc667123e0c744ec83a1164e177423086b1084a1b0c31388cc846b247c2d385a50d62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16243868325064602dc371846f13ae04ac38b4a6d924a1792520c21d0ed100b67588a40805725b468a81cc805300b4014802b24562a6240bc5df102d19ee6cc8cfb13d619ec3b64a69893a125414e831294cf3ac477186c50f6a0c4a530c32112e619ec3b54a578ff631443b3818112e5291e10f85c50e7a22548938a55063e0c846cc8cfb1dc61dac51a897294833b8c1894a358b8a4d6222dcd1108b617bc158849b082501b63fd8c510ed21d9c0c0806c945b038c64043c98b8a22548938a55079227a43f047a18f4228663a98db28d8f1e943a486c71cd5285e5e6873d179128360bc86e50d19282e2ef86df0c5d27762ac8eda933b177c61a496988260d424accd9919f627ac33d8ca4816f24fc2e1919d1f72216470080b692971b9400c493d8b8a4202493c4950a56132c49343158bca0c5201ec31f0079236e4d48cc6917708647e94755811a42ba221c40b0e190de6623875506f11106317863109c629d495e4379988e0de43a984410886048c9c286368eaf1d5c29d87f08faf14f400a86e98fae05e4420454b82e6152c306860501f6185a1b7cb6f1d1e0dba368c5d70c721ba445d41938bb206740c9854b0c19133626686d11ffd0d661ac88da92332c443b74917a9062c32470cce1156e23243618bd68a9700547be868c811f023c271854b0b2633f246dcac71115230635f86c317c522ee31892c30c5d22de2eb817f14da086e128821a914b14e404a484f83d21944055484d843e28da0dcc1b924d51c7612f821a8d5b1b0c7a646a98abe3052168c881079219ca120c5a70b8a1f3c009866512f626d45178a0704de1f8a067c7cf00261a6435485a70b8a123412090d1019e1ebc31486fb1cd20f1a067c7cf048212340678d11105634d2067cd1110561aa435686990e3a16f42da88050a96033c2ff4241891a34444158f150f4a0b2c1688240908f0c74293481ba7ee294c41a82e90e1a33d449f840a872b447c7748395195d205e45c88bd05aa1a243468c7f27590ebe2a1868886ff008419c842f04be0dfc1d78386900b004c327862921a2169c37d93eb078d1fae010809f10360ab2240c74d28c2120403a87eb0a951f9e7b4891e83bf01e451e83670bfa077a296c69704e64d2418b8817079e11aa141c7e70fc620d4296428185020a0c3e48052865f0cbc8b480949007221c3ac875718451f5e0b987b91c6605ea3dcc5450eae1fc23c5c7551ec91a0615091a315361a0420847878a862a6a323c6450c8d166e32284a9296e166c50b46218a861adc6d486208f032a343a8841f0fe2150c2a2853d153600648c681f88c671d4442786328ddf1fc4a42853d00f1191e25490e4883b23243c5870e85a70c6420e8c508517013c3e4926905a60a2a1a3cd991a820d1a321c1732306068c2f280ed0a8a005231acd4903c6101c23241dd83ba3c0c08d82d5275a073a20ec41d1295040e18c92132046040a319c5430fe118963a48d208c4309cc2f285e18a861b8434445a9880a101c9bb459b8c8a17822caca5319ea1b0c04044ef8a7a1a22242c41d090913ae19d838d020111fe54d83e682bb057409785ee88b7484434c4453a956114a12dc633070e18d412d94b688a74aec1c043bd8e921e8c3238eed211234aa18ac17b0d190c2e00c8cc721110b968aa8526853b373448b419f80ee01cc35a40cf8b4e1a642e28d11151218a437d948f011e03dc0cf9299019e160c00c8cc70bde0c2c4fa887710e627442cf87b1222207f20cfc885296e22ec12f82d127f1033e0928a890c52169c94c88c70c6e160c39384c90bde27d44e890ef03fa0c54708408f80421d4c27194b7092100fe63b8784803f1d243d28aee802700fc3fd8013003e169c04786a9261e1bbc18b819f27e60a74067819180fe1aac3538af30d52394431c86310386231c0b0845f2335033e14e803f003e169c047930f062e1aa437786ab0ff6033c12082d103221cec565429d877a023a0e1c6a70d561aa47288c9e833f0b94047c03f003e169c3fd8aa30ff600fc37781c3003e169c009803f228a1fec39a873308a60d3c2da86390dde377c24687a51cd6441450c94791842157200fc013007e1fec2f5808f033e230c48f829d0e6a0d3c2dd85b513b2377c2338465062e0c441c483a100f200642c1801f0e0a149c0928f7b02da073a14ec08f0ff600fc0cf88c30dde070e0f081c2833f023c009803f033e116c39582f103c20a7222dc03f033e344418b808f08ce0b961de8dde848321ec811872b0481067e04785eb002600fc3fd86ef123e123417287a50c86432c6ef846103c2427c2338465062e0e241d0839704e6160c4ec845b0bfe1b4c7468f7b13de149c4d98331033d116e0f087a5151204945278fbd1c8615743c342738d2e1a6c03c41438a3e1664277408f811e050c24641a180a6215c03c4143807e050c37787fb0e920682047c08f0bd6004c01f87fb08b611fc2468a890e922bbc21c81e1024a486439a8d2f1f7a293c2dd855d04e511fe067845b802600fc3fd86ef08a6078422883c1053b331c246408f8bd6004c01f87fb011e16d422d829d0d9e1cd4377845108ba310c6e883c1297216542b8445b811e0ef624682e5807e16d43fd884503ea21c43d286ee8387117c246408f8bd6004c01f87fb1bbe064439d875b091a023c0d0c1a10f4a441416f9402811f) (ReplayFast.packedGroup 6 0x2814588412f804605340978c0717c630545cb8e3b023e2a7a0a6cbf316e62fdc5eb8b8b055e0e3454f412f8046238c460800717022e9c5ce84eb112a172c40d88e080fb01ec6278ec7164a075430e802300fa301c5f18ac917fa2e5c71d8bd316fe047c35f821f112a330477e8a5514a6128406f89e9148624fc23a407d804601f45d08b8b025e001a03ec02311c6001c5c08b9d09d601f2097c31d004613ac4718bf316e62f5c93f8bc7043e22546608a5508e6128c6ce8a7f216e25a203dc4fb13b243443ad807b08c210ec6a7848c80f7199c59286c300f605342938a4b24ea313c0ad85830b4e04bc798414d863a123462785a70b8a0c3c413858280f72c9427d86670bfe01ec2938a4b0662313c0ad85a705920e846f68583292e281a03dcb250bfe172c33386c309f6193c18e9079214e227c4fe89ef13ce313c2d3824100f60c3c0c18837106a037c6f6815f0dc501ee2ff85cb0be2169a011c0231c96008c41187bd21920c641128dd102a9008e03d80230abe0532089cf7f184d01ee011807b06320e7c089814d85ae303a089ce2108763fe43ba407d8da6238c449931f19c206a2022c6c911c635c444984c914a6530c3cd4023822601ec1cf8c4f052e053416b8f7f05a61c2c03e8b250c3a2f2c5ff8bdb174a2ee436983c1171e0bfc18e802300890f0620c8fc285ff2f2c30e870b1efe2e3c18e80451a0e4b5a169c2d7029a313c1cf8113118a0c6403d8b250c3a2ffc5fa8bcb17b64ffc471805512222ee42d787c91ba2042c6218b491c1a4f1c21282d31a62198c50a42d7873e0c643d882d7188620a49f788b8829b204c17f8833029a2aca17fc0a110260a5c18c8877079a36fc62e932d110e1d64815844508360aaa14bc39f081234120a6c113014239e421e4113863209941cf848d0cd633cc2f382870916008421c932908c5030e86885a70df6516a03dc319164e23b403d88230f7a206486480c3044a1c84089814c844b208c2df8567137d044e59388ed00f6030c3de88230c3652dc864831920463f641128749198e0ff488684851661030e3de881910463f64406829680f7313c0618b27181e01ec08982d30782030c17f8023156610f67a08bf487830bfc08987210026193c2d390d105a618a437d8e41144a34247cb8ab285ff030c5938c0f018601ec08983c109f61f3c1db82d306320bfc5e388e30d863d049fb8833084a15ec231875718850f061698ab285ff2fd4178c8e303eb223c0e6c8e31481044e0618b27181e2c9c061807b022607d40a6882b06321f246e88c4305e2073445e414d86321f246e88c43079a4f1c4618e9905fe0532178c11303ea0c643e48dd11886030c1788bcb01863dfc03d83190b8a0e7c589846b1c1a0744212834b11c61b0c6d58d3086972e2c1578d6d16b10bc6061811303ea3dfc03d89d90b4e160c1878b13108d07d618c87c91ba2207a089c0c3164e303c03d85b70186044c0fa85df073e2c4c39184270c6218bc59e86890d261a9496241f5822601ec06182f103ea2f2a178cf7f21a2276431485a7002629f42c1411390262acc06184fb102601ec18c839f0226310c0fa8bc711c61b0c7a093f7106610943ab857a83eb07d45c58821171907d62e28b1080f707d4627807a83eb07a416983b70c8a4a84666943480f701ec0fa8699102d07d603d80c301422f2c18c839f022e123403e870b008a0c6c222834b00320f042da81f505e2114439a434b873e0c6c164843d0696219418e8b8e85931024164434b9efe2ffc2468b8f112a295467d893d14a61714a0e90a708b624545d240458b8a3dfc4f58985139a295450e89ef112a2ae43b8804516b64f7c5c6404584ca2e3c49e8ee3146a0e3c2238b51008a0d2a3b8cae117210a5e18c843d278e432417f85bb18861dc4a1a411783c210e423440c3989e2c843d88319165e045c43784dd1ba252dc6218b31198e21e414b80c29663388c6f98762965f1ec4594c31913fd2c96559882b18a207347174b2186321ec403e89fe96332a6c23349ff873e10ac4ff4b1582e61042589c39f081210bc5258331257208a490d8fdb269e0ab2588cbcb1e2e2d72586c64d0a412c2e1d681e301f20562583c2cb2976080a57ec5df2365246e3a2891a8c931264387871313ae018c32446b79bbe114a340c74b0d02150c35b4af985f631dc9544917922e2bc66ef8aaa922f1d446d094bb122e4d92575c42f24352b861c78b5e95bf2d4c1c78b8495b71af436185df0c5d2b5e0d2870c958f177c213862c9373171464948f78a8a1a4a316c3af0d1a05e400c426784ce1d9a03dc39f095210dc2228b490af601ec44388890c5a4232468cee502011f7e369929725222342294c31d0da633ec6ce899b13d241e4a0f8a35216e26e43a29051088e23dc29487df0aea0f42561cb4d16ce3e6c5c14ac19c760e3c5568b64957f38ec1c7842b16c92ab60f48ec50a8d1856192861509363302551cb850b862e1a550c95914a91d963fd87651dbe230a30ec5c52021043602489ab02720764086861c953f172c8934033882600cc1a84a7586520e646184a418d86171452986b311d50d1641d86f8853f177c14f801f01ee1bd40928d4c805b36640168ee319f61cf4a0e87b513d60c844b985f3068a4fc2237c73d10022902095ccf512ee24fc67d85c30816060c8ca89eb2102)) (q (ReplayFast.packedGroup 6 0x2b0c341804921da128426484cb0212156c01782471445008e73c88d100a220ec3a887af0b7a23cc8278a33218a4b6443c88711bbe135c123825f133e0c0c3fd8cf101ee13140b4804103c214840e783810e361b9422c81a301b2041431580cf03d6008c5e481a916d9008e4c78023175907ae00e8c0516fa06a610f93711129033e00e8b95172e2e14011c8df1fbd004600e802300a6093ca0388d12916237c0084023803a02844688023025a033c5e48b6d179a285c5e887fd0f5904b600e8c1b180e2dfc4268c14819f007405088d1019e304c6008b7906ba0b3446f87ad10fe3132067c01d014213c4067812d156a30145ba8b5b17b2279446f90db01ca170c45a93af22fe29545298fdf07de0fec5d18cfb145624fc6be8313066210bc1f28d672496326c47887e4825b007439e87ad16fa21a446f8893116a29541fd867b1696309c9d7831f064225ca067c01d0b7a1ebc3fd82cd054a531443d8c0516fa006418b8a470dca07841398704804700745ca8b8d1ae62e445cb8b85170e2a8c166802281431ebc18c82590f6e0e7ca5181170f2a4162011c01d172a237c5a68a9911a222549d789e5116a28dc52a8a530576366418983ff025a390200ec01d1c9600748558c4f003a0284011406d879e119a011c06d21a21d6c592864f0026169c4ec802303fa00742e280cf03520e2c2c180370c5240ec0eac33f1db906a632785c5004607f400e80cf05ca04be10f831d214e28744c38ca51e3e18a401b858280db01b459241138e7a225452a8d991b3a5074533907880db0074011806d025e13ac0ea81a916fe2db40f7878d0b8a3a3c08941d580da00742af8c06835301b4011812f09d600740ea81a90d5107562af8bd28353291c097ca01172d047e10f873d1b323674237876b1ee60d4424f83f3125a47f2036c01d0046047c0f4812f16ea2de40808b6716da1cf41d092a1006e2bb48ea889522a60dbc52a8321122a3664036412f803a047c0f48023025e2ad45c68c01179213ac1d085c5254200dc57691d5112a2f6452a852917460cc4164412f803a455400e811f03d2008c0978bcd17222e9c27583a1063a4a8401b8aed17764754250915319820f7a097c01d023e07a4011812f071213ac9ec92a115322e145c080370b8a2bb45c191d509422e1c369815d03523b4481d41a98942171400e80370e7a07a4094831b06460c947d380190b6a1cd42c981a9143a289468489270be60a7487d41a98e7a11bc758876b14ae00bca1a846d257d04be097801c829b0e8401c412f8e7a07a444a8a551b323674097821f148e1dac3b48b9b07420c749508764825f225452a8cfb03d22e141d085c5254200dc6318b82823f007401188d1023e2dd45bc8b6d0e7a171461391551d1d047e01188d1003a455408f8c01179a2e445d38b5f043e0c7444a8c6f1e3d047e01188d1025e00748aa811f171a47cc5e4411f8046234400e870b023e13c444a8a5514a6366467d8d9d08de00a40a68b85170217148938e01064a034a0c1c6d307924c7a0a6c89514aa36642378d9d0e7a087c523876b0ed22e6c3ff831d03e2446c8d3847a823f008c468889514aa296c6cc8cfb1b3a27442378029023e2e145c185c51d6212840249261145a17ca08fc89514aa36642378a5b1ac6367439e821f148e047c3b58baf03e2127c0ea412f96a62d345238b5a823f225452a8d9908de296c6b18d9d0e7a22a4523821f0ed62ebc3b48a2320be127c24b82db060e264c01e8980805b4d64016407d90d2087c99b407b91c61b0c4498a5319ea00ae4bb8cad1a61007600e8329072e01ec015896d195610842b7869080f71064a0b90611605007603e801d00f6123203ec01d10463fc4011807d023e28040aa411f803a07ac00e811f10461b1c03e88231fe22c94011812f087626fc66b8115188615ac19385e918e9047e00e88231fe2008c593811f029a05560aa8b96829b047c00e8b2710463fc4011807b025f303c99f8ba4823f007403ecbf500f7208c363401d804601ec03e8b27029a047c204842f14960cc45759275164a313c7ed8a4911a2144c2338317055a083c1048ce528760074106891510d6348444a8a5317ea303c47189b91795047e03e8b2700f6008c0c18b25029a01f4593807b004613ac0978c07159230545bf8bad023e1cf4523821f17a6175c44a8a5514b636646ce82491ac61da4237863b0c7e1ffc5e08b650f06417c83a8a22825f01ec0118b25029a01f459381a91742001c0978bf3029a2fdc03d802316e60abc5d084eb00fa22542eb873d043e2ac452a8a5b1b3236741248d630ed211bc7b9863b0c7e1ffc1f98bb516b2075627e80491306472a0d4c02309d622a4471933f0d862e8c54e8b69174e4b2c448873d1e9a295452988fd106e20d43e98d9d13d233d43ff8d3113261c3444081b10cf105360ea8c4f00fa2c9c03d8023164a05340c1cb97171605565c088e3000d0536275814d180e2dfc5d6811f17a6171444a8a5519f6367453f912b159e28d489790b712e505363e7814d174204bc003414d91c64cfc0fa8b9a825f13ac4718bf316e62f1c10f889514aa33ec6ce933714fe42dc362935b12e617ba03ec07d025e10242178a4b06622bac16483a114723f6c1c3851308ce081ca46412f964a01f403d8023025e10ec9d98c4f1d3628046a7861d1092) (ReplayFast.packedGroup 6 0x223c52a8d41155e3664a72906906261ed4875832112e61cb47e941ad803a3032089c00f171d02b618c839f022e0a044208255015a21da061c6db0632528c3fd8cf1106621040ed800880230824447400f803a0044089891f13b2169c00785a51d8e02940f585c50026149c37d83f51c4a22ca007c011001e06b4215863c801f044c2d389d921a2004406181d50df60074314883b0f9e17fc2e18461123e199473c81fd043e0a5c06c85f3105e27bc4fa89f90ff62024403893f1366319c4c8812f24ae329494d86d310fe1d04339867106a6220c00742979cf22bb441d85c303d20e840a7810b0bde27bc4fa893f18ce4a5c89d87fb025d075614b80c38226169c2ff85c313b2434400880130eb60abc156862903aa030a156c01d123e0ab429383f5214e366a157c1130eb6169c2ff89d921a20044402830d003a247c2ff85c303fa0a7429382ad806e0e840f9842f12160a9214ed0a7130e2a1a089c78d022509de00e8c3b196e2eaa0fbc005290227aa0f5c8431d8e1ebc32d85bd12ae21e44388f11059e31543974113803a044c5e88bd311be2e140fb8bc90022068c4498a55000a2e6c13b81eb178509de00e8b8517a2237c0fb889314aa00145cd8fcb14a624fc67a8a5b1ac635040948277175e00745e888df170a35045578d9d154a2db479292451e9649e400183131272495c205850284ef007441d8bd111be1ebc2de8ee110e106a646f821f14b229546cc8d411b3a50745579007248a4d6c1898973191d044e00881a9022606b413b863c841f007467d8d99180a083c5df427790761ec4451878b0b35083e00e8fe722b107964498a53127e33d42058336835309dc10781f7022620ec3a88011025239e444a8a5519f600146bf81e5180e2e8c46f862b290a002c0d485e483cb083c13b81f7053a044c44a8a55000a00440f288df17c6225c66041e59cf2225452a8cfb1afe366441d8129001604bc3fd8cf1116a079434d83ef0c862e64965913a853b044c14bc01110761d4482784d701ee1e9a13bc01d041e07dc0898c1b17c2524400e8c05158a1f3c73c8b7d1fce225452a8a531b3233ec6ce893f04d62efc88b8ca52276039c82489dd057e203a135c83b0ea207bc55e904e841f00745ca8b9711be2e3454c8113002204a44478a550016083c120c6df0bbe4a62107caa3003a2e545cb88df153204a4005801d172a237c0f78055170504be31987b909ce03dc776812e83df20ec3a887af209e28cc26b825f01ee04be2f28c5a8227004409781f703de044c215820e8413002c52a4113803a304c215811283e31b7c2ef8630822700746028ac50c8a2df40898a4717561b7c2ef844083df07bc0f88209180d07c60f7812f03e20414112c2cd112a29546cc946d29121a120f8c01103e2083e096820991be15220f7c01d025e00445f08c13187652440f781f7820a13aa0f7c01d180a07bc0f892e9177e07d6550889483e30e9419a41ef803a30145628b7d112a1eb48938a5510020c7c67d89ce825f04bc5cb41ada7761ebc8ad8cc715a904be00e8b9511be223c00e8b9511be06b2008c78d025e160c2d389d9002207bc1c5810503f907be544862913b2434408281fd043e09dc61e888120cd068e00e8bd1059a2f2450b88fd16da45fc7e58b9a82671b7c4ce412f803a0044097813317922f4c5a98bd111be3a4452a8f33000a2f340f58b9a82672a240998e7911a2225452a81eb003a068c5d180051809068e6cc81a3000a4b2c5b48b4f17324cdc13b41eb90761d4473c862b290a52dc0d4c24504be08420d1c01d16c62efc61e8b7c8267007454481a3026630145ad88df059a0e3c072917f1fbe2e8c36f85df06f1068e55f80ce826704cc46f82cd03462d7c3e18b508347237c0d68e90826700745628c1316c64ba41c780e5112a044c52a8bab19f617cc90885c10dbe0de2097c01d00222a24308870b172a2e345cb8b85169a2e0c46f84a1111e295452d8d9919f62744341812f1cf21d4441d8b67158615fc02f84c90aee277c2ad90891dda270c69584d108da048a097c01d171a2e541668d731d0d04362038b18821320ec3a887af0b7a3f248628add062201e413981e725fa1f144a540cf92fa04b2008c01121a227642d3858308c217fc07285c3020a07f4067838b222e1d4441d862911e6413c3d785bd1bbe132426b8a3325b221c412f899f19e201040b481e1039e1af44d1410586320e7c08b848a819f00743ad864f0b4e17fc2e1858301ca434448f866500a207f41c591170c521ebc2de80cf10f221c418b831118aa20c4097856d06be149c99184c9066210bc00c826b0045033e4198cc70872078406786e50e0a3f7413940cf81ca0e2c2e19117043e1b4c90889ef11fe268c514831f06423ae4645402382f21f4472382728023007438580111cf220ec4688023280e522c46f888f14aa296c52e8d411b3a358c6c99427019e04145e48b6d16a63c945d78aaf248a01240994105803a2344a0388df111e29746c9942714a624fc67a8a551b3a33eca72810516ea2d6c5ec8bb701ca359c2e1840b03ee12540864105803a501c46f94e511a2223c52e8d93284e294c49f8cf514b6358c52a8d4119f601f442e8aaf21022cd410f8313081635f493c8502819f00744478a5b13a229546a08cfb1b32501c4688b8d170a2d345c38b8316ce))) (q (q (ReplayFast.packedGroup 6 0xcc7638f810026149c1fa88b314d6012c4c58a8703f900ce4ec803303fa012e1cf80b28067434410f801d0d621184278891f0cce4344332802d00261d6c13e8a6b14ca29bc51089f3131633d4509876d0936128c01983510bda4332019c881007a3a2c9ac894f13c64e9c2bc402d8f8e07bc2ff891104d5009e00e800f004e2f1c5c28bd111ca223c52a800517360ab400e8027170a2f445e4800f178e23940d187cf1d8e2f4c00e8bd111ca2e144478a551a822abc8038aa5185a111c51d8005173629745098a5319ea296c6b18fcb16da3c9493c81c10dad009e00e800f005a009c55a8c05038a2e341c78b5b111e004452a8cbf000a0a1c93a8ba2804f003c0168389004e00cc2758319014e01f40258ec7059a4f945fa83ef1ef1012e00e838f0d62050c44794e514aa296c6cc8cfb000a274455c81f72406012c5cc927516a101f6127807d00a5029e00e802d001e009c019838f09d60e245b18c0d00fb096468e848a806700745008b9515322e0c35884a1111e01544e28a5510fa2e4467d8d41159e332c2fb88b1101206341ff86af1cf22e3a016c01d001e00b460281c517e62e344498f6f14aa2e8c6a0827d116222b43e78ec707de1fec6038a41052d00b60078027014e00cc2d28ec70b8a01f4112802d02071ec442183190ad221e42c688d480fb00745df92e9187607d2019c00f004e029c03e801d001e009c35880a70206224c52a8cfb1b3a350455780331b3200a40ea403390fe00ca081c01d001e009c358889314aa029c107801d06321ec44ff8e79004a524413b40a7803a28045ca8b8b17061ac49108f770942015452a82cd100e240c43e85c90b8e33ec91d85f7031a00bc5c78e7916cd009e00e800f004e029c5e38b8517a223942758fcb22de2e6a053c027001e029c5c684eb071e1f2418c8b5b0e420a2c1438c0718e6040a143c01d17b22fcc4738c04814f007400780270712029c275838f0f920c6405982870b4a3b1c3e6843b0b8a3dfc9f2822907de4ca48d48b6306962d7c47283b2850f007400786b1004e0e2405384eb016606b460780270712003c05384eb01660e3c143872116b90a1e013800f014e13ac1c7838901662fd40fb83190f922d745ed93ff0516170c9018a0f14ee10720fbc33f067a369489840b38f6e1d4c14340a7803a28045ca8b8b0d62223c52a82bb1da9009e00e802717a2003c5e388e517922e1427881a31d8e2f4c00e8bd1170a23944498a551a82401c6168aa5155e111c4bf847b12c6242418980051736294c67a8a5b1ac636747e58b6d1e4a49e48e58307009a09a48f288f5014e00341264027803a003c1648027156a30140e28bf31ede48845d18a5514ba35047a58a13116209f445683ef07f61f3c76387fb0062155c60380b3052d009e00782c9004e01f603e85a51d8e1714016cf7f184e169476387cd005901f600e86b11126295467d8d411b3a06b4557807d19a600cc0eac89314aa50740ea407d9126295443f8881055d009e00782c9004e16947638f810b8a00b403e81f71af101f600e9127182500b600e831d10aa2eac9a282cd068622d2013c01d001e0b24358889314aa33ec6a08d9d005a009c03e8005155e00cc05d82d2806721f43a0803285a700746a086b1243e27ac5eb8be3173a171483d827d0ff606a641d878080fb00b4013800f059213c405d801d17f6306c358889314a624fc67a8a55280252445f0837b120a25dc53f89eb23f6102c23c810f099d009e00e800f0d62224c52a8d9d19a60b24278802700fa1f1c09682cd03520b5a03ec01d0d62224c52a8d41155e367467d941d03aa01f4019c73f210200ca013c01d112629546ce8cd314b6358c67d8b7d1fce5074626834d14863c7c99b935b01ce1cfc84088f5004e0adc209402d801e007435882c905a61f1c01642d79eee2dca016c01d110221fc4498a551b3a33ec6cc8029055e00b460942d3803a1ac44498a5519f635fc440887f14ba284c52982af183650045fd8be127ee04ae8fd812a859300745ca8b8b1eee488415dc01d172a28045cb82cd00de2e1c3e38b8e84ab07a48ea93d90a8e2bb2027c31929460e7c08b828104aa09448a184a9296e4bba007c04f001e123211ac31d04690a2e18c83b705150abe6cc8cfb1a8250744f58aaf200e2982156cfcb09d5013e027800f17950a5e3748dc483b717342e780a780ca0c4c4e0858f094a22ea027c01d001e013c2d28a011d8e17147bf80a7180a0b3414b89b514d622cc1fa81da852f280418e81db83122e8a053c00f009e029c2d28a010b8a3c5c5ae81e903b60e2469684ea83b716947638a01035a171478b8b5d03d2089418c83b71cdd029e027800f140216942e28f171d8e28042d28c0916ba0ab40538a4716ed05361ed8010822705cc67886e8809f003c5ff8113001e013c0d68c0f15722ee446f84a1111e053452a887d0e821cfc6cc8cfb1a8221643418aaf08250536447923b14aa296c10c82211b3233ec4ac89d10096018c4874143835a2f6c6078bb90b86237c02a404f83b6053408981db055a003c14b8c0f157206a432d85bd16ee1f24027814329450ab61c484eb19fe00dc03386da852f00740078c0c83b7044c00781da841319042de8f710e72415c25441db981e06b446f8ab903b607ae1c78b5c83b7223c52a941d03aa21f443f920283ab) (ReplayFast.packedGroup 6 0x463435081e30c8500a600e800f0006032c014812f0d5e09bc5d14287a73a25aa137c01d180a3dd4135c7fb03520b32097c01d16ea30142ec869522da2e8c7ba87fb025e0b32014c029000609ac137889314aa350414388ac851706a4563881519e210c41538b14850f003c2ec87fb059a1d4441d87b910a509be00e86af001e000c2ec80cb16fa3f9c5d5889114aa366413782f7207e21fc61d8493189a06a406c8cf10d421832137c01d112229745098a5b1ac629546ce8d9917562fec56287fb0352304c3ff899304de2efc94d8277803a2b1401e898124ea2d8c024905f0572472a137c7af0a1e3cf2135c01d00521abc00180cb112629546a0826b115a224c52a8d41155e294c67a8a5b1ac636746cc8d8b001e17ac3fd82cd100e20ec3c08ba129e62da466a8fb309fa11ec4b28983137a0032135c01d0052224c529893f19ea29546ce86af0006032c7f38be1280223244bb88cd04d60bdc43e873d081635f43aa426b803a20cc5d58ac50ff61e0460987ff106a264c44084428053003c00185d901961a540d180290dbe18e4317863104d31cbc75d873309c616ec0f384c102c2183a097c781151a4894372862c8053003c34a81a3112229546a08029115a1fec166883b025d00a600e889114aa36646ce802914ba364c5298a5b1ac61a540d18aed16fa3f9c5df929b01c209ac5b1897120be479413483c5207e27ec301849f056e11ea135c69503a909a682f82b9095a011a070c01d0d2a07540708b631d1201246b242458ff60b34658883b248e0bac3cb41f994ba284c5298cf514aa350445687fb083907be49f8cf50b961b4c55b8d7d081625dc3aa41b98f621fec166883b2425000e0258002836707e400c404d94a6172c3698a4511d5000e0658003180e013400e8f751809047e0f485130c8d02e649f8cf50b9607bc0dc928e809b003c00e8c05059a1d443fd883b16ea45b45d187f10a46224452a8d41200e52145468a5d1426294c67a89e90f9e2ad40268bf30d861ab425f8d310cea25dc01881b10b421d52026c01d180a0b343e787fb261e07dc5db80b317b218e435c84a925be0062001c01d0196003c05c8c1b1eea007460d8b7f112229546cc8f67182a1d4441d87fb0fe2148c6a09245155e2b248038447120e13f44c1831314b6358c6ce821f0bd6472c0018bc1009a1f1c0fb91e517c62ff447a80c08007224452a8d991a824914557900709fe252423d89e91b3a45b410f929b009200f40018c4d049606ca05cc11f1eea02e2108d227095102e600e811f01962df47f382f71122246443e887f18761cf43a0873f14aa31344f489fb048a00744488a5319ea29544cd8b7d042202e2122c01d0aa2127c3388bbf0da61f1c5f04211803a224452d8d6316fa003c15883f11d7e09145d582470422089e0bf862a817300740c68ac509fa0c4c4ba89a70b1e100405c925d07a2232c171829480c7018c2ac85530ed648ac43e87410e7e06cc33b89470172180a112c809112229546a09007100e088627e898308f626f44b28a5319ea296c6b18d9d1b32003208fc7fb0196003c2f5889114aa296c5298d991a8236746b18cf50052047c80382cd0ffa2024403800509fa11ec4b28983135e28fc4de800d04422dcc3618d3103823602110c1f70441003610f9279060e09a4126800d00061d0482f84a50ed5088641d875116d22dac198842f00b62a3405987f11b8a398c61b8b6f0a6e1164229411f803a224452a8d991b3a00a45298cf51fce047c3578bfb00571b0c015411f803a2df44488a5b1ac629544f48d9914a61fec08f81f7177e2bb40c5804710020ae4059905f0b55062e00e8a5d1b2629544f48d9d01c20d541a881870316220433989ab0da616aa070c01d01b20384107c7c116c507de3d781a30b7a34d4987411f803a2df43fd87ff0ab2155c2a98c130ed620ec43e82270ce22efc57686d30afe16aa023c01d1b3a36642f5880f09fa11ec39e89830ed6472c249804703ee2efc94d8049007a264c08f898483ef1ebc2de8b0c83eb079c08641ef99ea02cc4788ab68197032c025c04b00f9032e00e8b97172a032c5c581551eea00745ca87fb059a1d4441d805b0e623712065c01d1122296c4e88a53172a032c7ba41d5874207a432893d90f8a055c00c41a38f5e193401b94d300a2331c26d8fc902bf0c4400c40cb803a2d9c5c68b95001e1fec16687fd0ea220ec1138b8315da032c30880b3025d050e0bb81ce81972e0c5c385310c721ae48ea88c706162d3400c84c900922c7ca6240b3927e33d42e5928f156e102c92b82e90ea900ce3ad8235130900b61fd82211c29009e65e8a54801f0074013891f0b4e003c4ec8665005a23142d28ec70f9a1714009864f0eb6149c1fa88b314ca26644d98b270ee6032c137889b0ce616041e5815f05d210b2016c027091a009c2d390d1001e00b437d80b2805b0074019800f0d62009c2308389123e169c33389d921a2012c0fe838b0b0600b47c9827d0a4e29ac6ba89ad152d00ce01385a7001e276486880330c52050c2d28ec70b8a1d6c2468f91020607f20a1c027091a003c01385a700661bec86880b3803a11843338629123e276433289cb0bfe02cc03ec39f00f902ce00e86b108c207f47c98ca30a4e49d42c14033804e169c00780330919029e6818dc48067007448f89d921a2)) (q (ReplayFast.packedGroup 6 0x58e00e8c05038a22b209bc5d90d2a1a22070c5d90226032c3c38014801b1a5431c80e10dbe1ccc3978ebb228a079c2da8de109d24a8c3074003801a000c5ff40cb8206044c8c6841107ce0a8419c80790a8a1a8400a40638d8607e2006c01d0006018c006884b01963032090c1130206398a08fc8071ee9040e34e88150fad03ae35e8692817b044c1f391351536109c023c5430d25003600e804700c61ac40018c0f1a3e003c2f5800300c62e3c0758bf502062ae46a08c2d155e401c23d89bd0626250c2238a3b12fe258427f8005174a27a46ce8d990c22329c52e8d93001a2ddc08f839f085e49d42bd8b5d296a11b408585d5017a1d1c09b83ef03a2427a08fcca714a633d436186ad294a174c4bb88390b02021c0b1400d994e294c67a8a5b1ac60032081c00f0bd6000c0318b8f01d62fd42f585d71572329c52a8a531a82001467a8c2d200e2abc5d28447062611ec51d810316ee047c09089eb0e763dfc47a8113030a1af4349853d1cc506167a6918b106602d42a287f90d260a9c2134121957200f4236839f085e15ea08fccf50d8652940e088ea8207329c52a8d41185a2abc803822081d72ae45fa93ff17b6224c52a8a531b16350467a8fb3185a2abc4bb80c31102224c52a8d9d1b163ecc6a08aaf185a0c4c49c8219069a21f427e8a3f14a633d44bb8a5d142636640ed8f570382168a061c93f19ea102c207406380c6000c5008d79003a303400287cd174902b643b8c370b760a9c8c68dea80c703ac0318319008e000c0078b8f181e237c4498a55000a02b45d285d90d2a283408988410d1a005496e86e10a7a38fa056c0470006303c5c780eb00c6003c0028ba502062d7446f8d41200e2abc6ce8ab90f9e224452980c3177202cc5ed85310c72047c05688ad100e1d8418991e511e902b60028ba51b322ae476680ad08f5047e31c8cf10d56079c20382110e6502b60818d99157202b44f5824b04320922056cab9007a4a6c10980ac805318e41988445005103ae0018047014a03aa081c623109e4632075c0470006302413a889281c318e450540638006011c03180a591be303a031c003181e011c0318003001e2ae42f58b77044a3dd2031c003171d011e00e8c0d000700740018047180a071446f878d180d011e00e8003014a011c76386b0808f029473c80a500063b1c41d8751001e033c02388df172e2dfc5e0893b175a5214987806317c614c435c8639043e237c564889514aa296c6cc8d9d1ac64a6c07087411ad60fbc1fd811f01d62d92070c89514aa36746cc821f0f5a1dac455865680c73b1c41d875111be2eb4a42930f043e2b2444a8a5514b636646ce8d632536018c43f87411ad60d441fd88ab01b203ac81f8b6509265352031c89514aa27a46ce8d9911be2eb410f883b0ea21eb43b58ecd0ff622ac404826b0fe20d341aa85cb0a460c7c1908677030a11c2023c01d014a3b1c0078b951fce00745be8751183620ec0678bbf15da03842eb86b90c72011c5d59485261e0a2c0318f0716c6213c081406394aa296c6cc8d9d13d2358c94d80630ed240fc43f849314220d42031c01d17562b1413b80631325011e00e8639158a225452a8a5b1b3236746b1929b216e011c3a080eb16c607a478c40eb8092479413c91ca81c300745df883b0ea217ac5f0889514aa296c5298d991b3a358c49f929b01c22eaca42930f024221fc6b5835107de036407581a919e205cca3340eb803a063443e92570e822b14369929722f223d449489a101d6100482f8305021d048644a8a53127e296c6b18a551b321eb43b580470ff60ae40d4827109ea4002070c01d177e2f8444a8a53127e296c6b18a551b3a0c7485b835101b2011c43e820f24ae288c82f924b05b6244a023c89514aa36643d6876b0ab2011a052c04b003a000c07080a51f022154500818b11ca2fdc0908b72831700740528a01000603847c08855063a16946098b27003a2a7c3fb4121950e33e47b340e18f1a0292067c64d01c1029600180a511be033c5cb4103a31a047a052c01d1876304c025801d18362e5400186b1001e2df47f380a50f5903863d785bd034607dc98782d5059e21e466381e10241029600e8b7d0ff61ffc40081f7177e2bb444a8047803a2b1452a8a5b14a629746ce8d631b26011c0c580e08007000c763801d014a152460240a5814a000c065ce751d8e09f2052c01d000628040078ec71876032c052801d1122294c137801d1086169485385cb17c22b44081412d9086537a052c01d1d8e30ec2d280a5175604b42e590a719bd04b600e86d117c1032e00e800314022df4065812d04df3e045d5412d87e61f72065cec7031200745628ec7182630ec17b87ff100211ec4de84ff125e13f44c18a011fce2df44488a551b321dac52d8d6314a6169400785eb1756472c18e90a7189a446c9de91fc805312a467e4003803a032c00780030052306c1378bc1111e295452d8d41000a358c8038bad12fa007460d8c07155e2b245bf812d043e491427e8983239604bc7a8426f805213c44be801d005209bc5648c071836000c065800f0bd62dfc469821f112229546cc8d41155e401c922847b137a09ac7e0426f803a00a46038c1b0006032c0078695112229540028f33175a3054825883b0c661ee4546841f12960c52014c04b005104be0d4881519e2) (q (ReplayFast.packedGroup 6 0x2fd2053ccfb1d1a002a034c03300d23f2c05382af112606b40b7c06f17b5029e15780a700d1040e08983d50fe61fc437787b9054e150c20381b2814f224c08181ac807b177ca5a803d014e1c643e5918d0a7e137c2598490820729546a088b107de029e2179275014d036e08986930a8a150c19c847e81832e6c0c5806f173901a65c782af174a45ac0d6403380661232023c8110e96232402388cc806700cc607405994aa350406088ac806706b41578033000e01a406d8bf50006224c5d28a5319ea01643438b8f112629546a0900714ba284c529893f19ea296c6b18ab927fe2ee45ed8c0916ee25dc8788b1d04fe0c4c22380c324ee06d449c897f0e2e187c10a84f72395016640880590bb2038408186810d4201e206dc003055e00cc0038893174a2fd43dd84bb066210bc015886302e608146014069981e0abc019800717ea2e942eb8003085e224c01580690522311a015ca5319ea00aa034d275085e0cc42eb8c4718ea0b143a687cb062a01a47548fe5084d016636188110e9634c44648047a3161094419948500b608f402c8e450672101c1f34033971e06b400187bd055e0e7c8b58033085e0cc406d815b01e205bc25d88511126218c52e82371b262a14a13804717fa30545f1895f02e61d3495c817b05e505ce6e987071a9205cc731416f81e2056c06d842f073e0c643de80530c2e0a24a2c865903fe0e8c0bf82270eee12f425a918d0dee05bc1f442278f7a182c5748d4902c23bec3bf40f1866210bc1cf87bd0c6a186c2fa817f0ef203c477d80d70efe05bc25e86f682b71ef43a5881113aa186c2fa84bd0dee05bc73140db866210bc1cf87bd0bae49d42bd92b9045222fc2fa900b1a92101c84f8fdb07d1011e5298cf5119a25dc6568bf480670abc016c891001b29540028ba48007000c2af802c8007000c230800d008e056c29380330bfe172c369802d13b2003c082842f03fa033c0dc80db10760f4c11340db8c52434410f85ff04de004c327875b1ece458c50e8a27063e24fc480919d01b506e621781e9109e0e846c7415b800600cc2ff85cb000609bc4ec800513fa259c01690d1001e04140fe80cf043e0a74576875b0cd21d0439f80db0ca207a442789ed074203ec0ab93d919e201e42888018806700b4001800f0bae18e435c80330a4e2a6c4638cc700321e64188908904c20c042718ea90546048a019c00f005a1ae431c85d700062764868826f009607f410f8a87131a319c7ab864f0ea2231c6ef830b0032138c759831101ee0e1c12e8122805300a4217803d09be1c62006c02d00062764868826f001e00cc327800d008e012c0fe80cf043e3d9c3148aed144e24044c88ca90a4e1a542ec8a0d085e0cc40ea837f0b0601241368247070e28e41f680151cc60bcc2dd856305f1011e001848c801b003c023800c8067003c01686950bb2000c4ec90d104de00cc1188527000a259c4fe848d021218a40ad804b03fa087c543898d18ce1da481f929b10fa1d0424980db0ca2181206dc6290bfe160c0249257249609b413880db05b6015a0adc10910761d442f090d104de1fec0dc87f30fe207f414691ef150e261c4cc8e7302b61a34372830a84d310bc68942318d2a0382036d30f062e10140364047801e18e434a86df0266282c13481f0806718e42eb86950dbe011c399868d28fe18c2016c00313b200b41188ec7046a1d6c32780130876199c13785a5164e17fc2e5897b136e00cc51789e714ca37b4459815b07de0fd416783e911ae0a3441987e28463000c0168ec70eb63b1c009826f13b2169411a82312199067e41988ca805b000c01685ff0ee60abc230866713b24344137800f091a0914293824b0196193c0cf821984de27642ff824b1159032e3e7907b14ca33d4466918b084a05fc06585cb0431092e868826f0cca1fec00987fd04d61d4441d85cb0fe2148c3388a0713d2279c4d68a7714de25dc4649007030a28ec27c883882431764090403d866252d422292ba805b0abc001848d005a193c00189d921a209bc01e819f94d628847b3804b03f900f600190d11e3a09ba016c003001e434424682af08c2199c4ec826f0f8e0c9c02386c3033e22b476a8a6b14ca29dc0168a210c52123441d87cf04de1994466821910fa1da401e821f030207f467894de843326cc47581b10ce500f65108ecd0ed21d9c23d8219092e092c01e89b4833f09bc41d87c70ea243443fd819f00b61fc40fe8523043e37141f78d5311622204902432780061234293824580960ab20cfc3190f62091200ec01d033d0c6e00e87e6861f00744b8430d803a19b2183c01d0d690c1600e8940838f00740e342ff803a328217bc01d15c508b600e822c8127007404942eb803a1c0a174c01d25d10b9600e949085c7007428a42d7803a30ea0e2c01d03890b5600e947085a700747ae42cf803a2152164c01d10950aee00e87f6857300743f642b7803a5002158c01d126d0abe00e86b0855b007435742a1803a234a14bc01d29ad0a5600e93e0851700743454279803a3e5213bc01d158909d600e8c1284df007448f4249803a2e52112c01d16c5088600e8bd0842300745fd420f803a306a0fcc01d177d07de00e8be083b7007435d41c1803a108a0d4c01d1809068e00e8b7c831700745d540478bae032c0898a9b0de2011a0c2c8090c0d) (ReplayFast.packedGroup 6 0x2bb4123825f03aa444c5a78493160a288c2bf83030426167c8828acb10f21fec0f388330011038600187a50e92348436f801f1bbe06ac0f081251f7a050a02bd3971caa07c2022c7a5077620447eb8516806712346078b8f005a0efc01980070e16000c3ae8103008a2ae40d68c0916ee2f2c46f805717b6170c4f2889314aa296c5298a5d14be33ec6a08a2b1ac633d449f91fb1b26401c58e840b088e0c4c0328337129a250c47889c103b2059c64682e101c22bb45dc91e724f22d7410a81510216255448e858e81c313c40868b5d1ace026e64d84a70e861fa202bc1ad11be2f2c0818c0915721c2c02b809b17722d746538a5514a62974a728d4119ea364c5018b1d01c1054621781e90742063c9ec814f08ca098c0ce8a7a821b3eb40f480370dc21b9413983090031040e3a588110226188454d810307aa21042f28a0d0d2e1a0413940e1a3ce111c4a694e8808b10fc3de8045231a1a6c6a487d481371b7c0f48db90c8a1ccc2dd85b504e6463454d880a805b00b45cb8bad08c224ec107402d891a2e3c0d688df0059015e36f8f7100ae1a6c6a440858bbe1b7c2f08689167a151431b812506d6048a02bc6df1ee21d3c18b8272806712340d68003000e015c01988df00f72e5c49d8bac80af1a54070804500ad00ce00380030066015c0168b8e80af01fc57680570d2a17645068019062207d40ea842f0662352403d85bb097a0be414d860c80f7463403c82991261015e34a85d90b6a1b8497e86891a9214d40934033800e00cc0014045863210fc8c686a31a92079c3e2810c80670c643de843f0d2a01fc1cf802503d2079c0d040258f8a377c234400780f6011400385a70b8a199c23086c304de276401982af00060094114864f0026021483d8f2f1daa4fec18f832114ca20d441b8a770a56015c4d988cd03621f82012c04500660abc01240858b8a1b0c137864f00263cbc50d87db27f5001e022807b000600cc33384610d8609bc1578069000e08a432780131e5e3b5441a8837141e29dc46680850bfe1b2c386408595ae007a03dc04504de199c03d85a708c2276400180330f4a1d241578025000e149c114809b002617fc3b9907b0b863fdc5358a6514de27cc4d68cf514263b6c746840b12ee31843244025804a0c644ec826f00061e94293808504260aca03dc003008a00cc157817b000e08a40da8526808b00cc1578003008a2e2c1088ab117fa01ec0a88007174208a45fb8177178e069c2d88bd703c7029c52a41a791262f1c2e282110f4a29546a088ad0ff6291435e8331003e49d46728125034e1d8a0bbc045000600cc1578bfd00f60544003822917ee2ac41088b8b0f4a1d240518bb5112629545298d41200e06cc05c8bd702ee348457d8cc3096a12020d9cad3115905de2eb874919c62e820a8cab104222e2c0bd8bc7004f171444980271ced01ee02282111716000c01987a50e920abc03d889314aa00145d081510452026c10641518422224c52a8005004a2e8203dc04500660abc001817b000e08a40da8ba0808b00cc157800302ee083c124804502a208849a280e5044a01ec3d98f9282a305dc10780450d86000c01987a50e920abc4498a5b14a6274467a893f119220cc034815103ee3fac86f415181462bb40d181f902621e943a48d210df238b488684c915ee01e4a508e35092643bc112863f03c603ec72a8150808b05dc107800300661e943a482af036608844498a5319ea24fc0228007031608a404d81f7056e0b948fd8db712ee110a022c20f0f4a0c641108749044e01140fb41b382ee00cc157800302f6001c11481b5031505ee034800282ef0abc0bb817b112629541188cfb17a62b241028b9682f7000c01981b3040208a40bb87a50e920abc04d817b000509765e6806f17b905ee4498a551a821e943a48331085e22c41f78dc507ca05e49278cc706fe006471684e102f5083621783310f4a1d2432985e504be24947de83ab074228e43838e62813734840d58a9b0582026c37a820c840305dc15781b3000e000c01987a50e920a844498f7714ba030411887fb142606ac2ef850f003e03dc0928fa70ec505de15781b3000600cc3d287490262224c52a8d41045205dc8c688ad0ff6189c2fa8201220908c652e8a131b26294c67a8d8b0d86165446489770d6612648c3875504fe0d220dac0a30bb206d43138d490d42152a0dac7a50e9206ac19c8e7e82ef000c01981b304520abc003889314ba284c529893f19ea296c6b18a551a82028c3d282a116d2055454e8b99200e2e9c32f8b1d0056111c4bf817729e62e741d5827f27ee25dc1239277036a0ad4804871682ef1e940518aff0e92007c55381ab024a1bd407b8fbd0c62444c0bb860101ad08a61dd8a51212d06ce01982af0366224c52a8d4104522e5c5398025175908a600183190f4a0094114420d9a42177c54d801902f21a4c346820d0ac2076a114c89304522e140378227170d08a652a80050182089e28e89fe8367000c0198069814601f2019c48d181e2fd40d682af006601a45e5889300063ddc1698b8f14aa350445883ef057e01bc67d8d4714ba284c6ce875d200e06cc5ed8c0916ee49d45698b5d01ca09ec745406980d21232102cf31001501a60348c0e83671f3c01885570ab21c3c2f786bd0b82171406d4173844200145cd406980d2))))) (q (q (q (ReplayFast.packedGroup 6 0x5a012c003002e1e943128009000e009401981e10dd600dc01685a70b0609bc4ec8f7b00ae149a016c003000e002400b8025006600dc023802d172d011e0018033004e00943ae8047153209245c18b8511be17144498e770ebe2954529818d19f6350400585ef24b622b447782bf14d226ec3a28030808f000c01986eb03c21e94312804700af2a6c52781251f7a05d2023c00300661e940238d490dd6078421c8125149e3ef40b481ce808f000c01987a5004a008c11085c503160c7401b82251af2039467d8d9d0be602c478f402391be008a01bc7a50c4a377c0554033804a1e94312874900324f4c72782ef1c32141c8894025803e18e42eb87a50e92078437587330c624c3c01281c927b5005e2468017181d00b65e991f316c9005e5c7802d0012001c00b8057035a237c019889314aa01ec0d688df0006224c52a8d41200e29746c98a5319ea06e4a13809b08661bfc0f0874b1022011c036805b1d2500ce0048057035a237c01b803280f72ae45e580a717b500de004801700ae06b40168007000600dc00181b911be224c52a8a5314ba350467a8d93200e509c03d809b97b62ee4604808b817206ca03dc74b10222104023808b290a1fc435e930f0a6e049a01bc43f02b60c648c6807b0d56079c545803680f710fc6a48079046e0a1201bc3190f7a10fc00c80370b6a409497e4057805a00240038057086601ec055809b044a47cc110409b91be026a02dc5bb0282016c73140ab8dd60784322811b1b721ccc0e785bb032a0c1a03dc6eb03c218e4055873324fa424a02bc1ad002e00b4004800711be015c03d809b9126295467d8b5d1e622f2a045c84100322a6c18881f51a9202b203dc1e907d61cc428940578c22001c00185310c7216a402b86ab261e352418b807b1f761c7c3958877032216640e1407b83d217442898467003212a422a40578c2214c431c85a9078639ec784801915360ce42748311028e07d40b0825a802f06b4003800300fe00b400488df002e009c019401791be01fc00b803395722f2c0198bda802f1eec00b80570116014401c807b15764632045c0170c8201fc3dd85bd0a3e355426c830700320c440fa407b9f5a07a428984a880af005c320807f087e0c64a51830703ce46bc0fa402783c216f401340379a921ef437b874b278d00ce0f18892804f1bac3208736804b1aac565402382762a740138b9a80372eb45b28f7b17a5005e32085bd20b61cbc0f384a91a920c443a74009800e000c019802300122764137800300661e940038527063a0fd402b81a5006e18a400b86950d36169c6a4801b0bfe45942e180df01ce09bc29383f5063a199402280130c9e22cc5358a6513e644644da899924b6246a00dc273004a1c9c69a4017800e015c3728033002e038403d803300122764003805701c2000c01b801b0dca1e943a480450116078421c83ab0e66097c889855d096a18044d48aca804b177c46340178012000c003803313b200dc00187490f4a005c012403784de149c1fa831d0266028c2ff85a713ee00da03dc1e10e09015e00180330f4a001c02b807b0d363524865407b8066331c00187a50e92001c96c801900061e943a485b51a421b843ce8a3105ea1e6c12f868f09c205c457b823d1595015e66387a50e924db201bc0370b0500260018033000e008c004401b8f4a006c2f2402380ca015c03d84330662008a03dc7a5198e01ec0f3809a80af015c3d2874903d2043403d80f50d2e1bf413940f582f21b94367868f02820bd203dc7a5198e01ec04dcd4910e221cc2dd930880f71a6c20387c50f5501962ec865280af1e943a486df0bbe34840d5805702f2283432e869b1076204437740578f4a1d2447d82c08013002403d820e801300cc003800901c2092446f8b8100061e943a48045172201945a6889314aa296c5298cfb1a82358c0828b6700ae028c2ec8b830756091c12f8b0526de444c1818213096a36cc56580f511b61e6a02bc93f19ea092446f885f170e2a645c28aa313ca015a032cb870492237c54c800302062e14551889310be279452a8a5319f6350467a893f00af47ec876840b066e1bb441b8c8c8013001c0048032802f177c32280568013002400180e103ee01140c58017044201940fc82e504ea01f40d1889514aa33ec6ce9079216e026a012c1e90f8a0e849ec894b0049026e7798edb093a1bca012c3a103d21f1401287351bbe2aac433888905ea1a22032c7a50e9216f447982ef0032078437287350d3609cc6a48d34806f16f47d680370dca1a6c1398cc71931005e00180a3002e08940328f0700fa068a045c69502621d2437b81e70f8a0c642ec87a503261a34344846702da121c3cf40658006005c11280a303f21a542ec87a50e92296c6b181050756068c123825f14462c148898213060612d456581e701ea05c41ba8024802f1a542ec80a30f4a07a475d80170bb64ad43e286e5220a139c0ff90588013237c68f800911be038400180450e161d7467d8d41145600140b98d7f200e2e9ca158b9d14062c74449806509fe07945298a5d13822544045883719ea364ca748c8d084a0b840828b6902862d3c6b391e70135050e0f483a11ac1002646f8d1f0006237c07080050012224a081c6950bb21e9475d80170dca432a004ca5b1ac6028c5cc86950f4a1d240828b690756) (ReplayFast.packedGroup 6 0x380406e80d280c7000c1a78397022e2b3202dc003059a0e5c02d852d0411016e00183970ff60b342968084809f06b40128003009e0abc4488a55157235046c5805b180e2fcc5d18f77069209f43fd86c300ae210441f819680b7303c02782af1122295455c8a5d1426294c67a8d4100522e945418bf517963ddc8df8499023e3c740e687fb059a1bb40cf805780060e5c15783290f722cec3ac87f10fe6150c1038ddf0f11013e6078bff000600a45d282af1122295455c8a5d1426294c67a8d41065211141cc8a8317ea2f2c7bb811f237e3c743fd82cd05e2126437685df084e232c41987b90af6377c1d7854305724c1a025c5430b3900a601480458006175c31c9379118e01146ef84370dce0f0ca0c844b0d4e08bc6bd404580060d3c1cb85d70c724de439294eb00ee0d5c22582fd095100a60d68029055e224452a85d7005500f601282af180e0bb45f9403380062be41f0402b80060ca41cb803300060ca48a08b01012a4e62014c003055e224452a8d4107320ca401483ef29e20d9c01e82cd0056058a01ec00304560d6a002c2af000a2eb201cc00307320ca404c84450d3a109c003803397fe00ae00182af20663022014c2af1205009619d8002801f10a436c400d8dba438a003c5df09dd00160158ba08007001c0028003020a04040068ee515522762006c003000a001c0828389006607a400793d9019e19444278aed02b2055c07d8cc7003201e42da831722421ce403385d0800f00148cc800d00060014003810113b20e2c2c18389004a1e940148527066207cc9aa8925108a287c3bc4029801a001400389d908c20abc7c94025801a11841578003000a001c08089d90716160c333826f001e4344292821f048a149c93a85ff0496032c3278f5718520862006c0050006001c2758a010006001400384eb17160924080839111a20e2415782ad17022e5c0f9878f26aa211412f87790ea61384716800f171a223c0bf8a550b2a3664097853f04d631e4342400780fa14740254005800e157c002400780060014500800709d61232003c003071210ec763818906324f94234829503320b8c003905d11b1001e18c8b271c4231cc1ee8700800b12345c7800500060e3c2758b5d0632526431181e91bbe0d8c2da87bd001e19448d7873900ce21da002c48d171e000c1c78b5d000a000c2758007004a303c275800d1f962fd40d688e717b50096078800d855e06b4006888e800b000c275838f000e003c00285ad16b9001660782af111e29540d6800517fe0b347bf8346800b1f3c4478a5314aa00145d28bdb177202cc0904007891a2e3c0018389000e008c4688319022e0e3c56082251522237c01287bd087e01140148adf0072014ca2c88570952006403c80110b6a1a6c97e40398b7a190436d8017009e1df40fd40298f7a01fc4958934804b000c0038ac10712008c1c7822511be234400780290049008e01c8254800f123415780030046001c46887bd063200f402d8b970492015c5c5405b8006001c0f5403d807a2e3a022c251251900f60018023000e234401e82af008900f6217803c808b0094001401789aa13646ef8718800f008c00182af0712047493a8007002e2e5c1248b8b02aa1ef418c804500af018c4474017800649d408e8007002e04a401182af071213ac022805704222ac40088bc680af06b4157916f175a011e015888e808b2c8ca5b83190f7a04742138637008a377c2cc84df0b1603dc43a8d4902e20592022c721164652dc08e84270c6e2cf418c87bd0e32437426f86890032377416f81dc805b362c4e34025860a3a12011cb8f001e005c0f58002802f000c1c4811d223e49d41ca8caf0b2e377c85c80f70586001c2138a0500320c3418c82951e05001e1578b49089213ac5c04003800e280476385a50312000c011861d002e09bc33285ff046a004c29385a7000a0fd44fe8a0f13ee22cc2c18a6b14ca388401289f3136a26cc35e86671db619cc8398fff225e11d42798df90e21005e003843b1a9e005a012ce2107420b1a011cb27000d006e26a90148007001c5938003091a001c5938003002f005c0d640038006001c21d88430e921e94446938b014628c4716943d04be06da00bc0070abe001c5008b271d8e06242d2889514aa36740028cd517422e9c5ce80098d7e257a003c009005a00940018007002e00cc01b843903c204143d287490756097c2ae9113220a325c054848315ea222c4308371022d00260018007002e00940168033006e078408280510b7a1efc07b800908721d243839093231a0c5c0b54009800e16f40018017020a00cc02887bf01ee0094016803708720784004804500ae0604011820f00362e5a011c5bd000601443df87a50e92222c2f480d101aa02d488981cf09261af402d8023008e149a02dc61d04ee09240c581f7044209d40d18225052e0c7472489ef130a0fc44d98745089a4142011c02311be2e147a98b8680af000c00380170e9235243a783171655011e4ec85831ef6169a01bc7a50e92331c9b692d91c5a17f400c84e10b2e4dac397873710e2066c6a44033820a07a41d093d90066027421c8119022e11940a98317033a07cc0e040338f4a1d2466380190f3a38b42da825f09c221c43bc8d4901da054a016c02d0006005c3d280a30e922bfc63a888b161e444a016c00300d2)) (q (ReplayFast.packedGroup 6 0x494c0a382af000a039c0049253025e1f3c4488a5514a6362c6a089e9127e04ec11888ad11822b246038bc117c6202483987d900b237b405f88f4828f000c1cb832920c220ec01d834f0e3a53148909399055601e404a853b0fe904ee5eb8bb501662ff2002c003028e20549a48cf102760024929812f0ea20e5c00281e729d63ab421c886b15dd051e0018009028e04ec929883b025e0ca41cb8005069e008c8908877298a05441b29229089e34ba0a8cda1047e1fd419994830031001615788911eea29545298d8b000a33ec6a088b1057e052c2e28243002201a401e414b855e2f4c1188bc6828f20eca6f4143902a33c49a4814181fe3c0209dc0090006175c64e412f912a29546a0812f026f33c43fd85a501be0abc456412f82420022093c0031076025ca6f412180060e5c194810d0c662bc208fc5df193a000a08dc003072e29b477f4119800617941158f36821b000c1cb83290c66377c49087252956114c51c825f0032179402081cb11ed04163788afc81f7000c3a491dc81cf039c004878d01f5040e3d78cc721963f2413c8311062e01e400c856d264504060f086e50e09033e00180cf012e1b6a07dc0e7001202840798a8901ca033c01b80fb11be2b245d68c1516fe459c5b28bd3180e28dc44a9127043a085c52a832519f6034a01bc0030142033c072839715121d2401b87070e2903ee05080cf01e60b3445a83ef00061ebc1948397124a0394063836512424d9415240f780062e9c8198ba281cf00248cc82af0012039c0018329112629546a080ed01ea4d8c05340f5800603cc07280ed0cc61ebc1948397124a0b3445783ef01ea014426d839c81eb227400140f380061ebc1948397124a1d4460e88f30c96135c078c041124103b63d784dd0f8e09f400187490c4a095a073c2af0012000c05187af01ce0fbc9a488b50b721fec166883b10e1039e00180e50f5e0ca41cb892501462274664895d11e608fc165820281cb000c19483b50f4d019e00184bb01fa19548cf860f02fe17ec033832c81ab000c1d691d702fe0ca409e888a813702446e0800f800603f472f93988013003c2af8009001e000c6e08b271c42042c5aa8dc7038d0216001839b0bc50026007855f001e3b1c6048ab90b4a2fd4164889100122f6c593800f801e06b203fc07f0005003e0078c0e80eb0354014c0850159003e04d8ba5001e00a2026c00300ea01cc0f3841703bd003e65388df14a633d40078f75009a2f6a070cd7f1549032e001834f072e2c5c3dd80b500a2032c03a841701e653ac2578ddf09a6146a065c003162e02d402887bb069e352457983730e9e12e4188851b13aa2282061c00306520e5c1a790611a922bcc25e86a70bf6325430685710d82025429987851bbe0d84232846303c2057a014c003194e294c67a809b11be00a4065834f01aa037c6a48af301861a5c36786bd0dc21b944648ddf003220cc18882fd05f20c0206fc003072e01d40f3869b29d61f146ef40c380062c5c05a805101861eec1a78d4915e61d3c1b9869709720c441af85710b22216a06ac003069e0e5c19485d920c21a546a48af3097a32542b888a50c19032e04d8029015a329c5e5816f17e90316001839723ae04f45858d4915e61dfc25988dc814f1eec05a866300a20d0400180b500a21eec1cb934915e603cc3a684af0a422ce4053877e8187000c1cb87bb23ae02e62f29422816b000c1cb87bb065204f433e40ad80060e5c19485d920c2352457984bd0d3a18341f186d480630fdc189803107f223c464640a9800637f4556863c813702a404d80ad194d02c60018b1706520e5c011806b086a52dc12940ad94aa350467d800311be2f2c45883ef00fd02a6054809b005202ae0018b170dbe0e5c120834f086a47240358b3b047609cc97e8af3258a14e434740a9813600a4001801b0bbe0e5c58b80a9104a0084035857c8043000c03a8329027a0bec6eb8af9134a3e9c21385350f0a00843848e430d1d02a600183970bbe35ec119857c8037000c1cb8b170bbe1eec0a591d700a210d459d87cb095e135400d87070efe146c29f9349014f21b4101409b813600a2052c02505d9026e0018b170bae0ca41cb906115e6352425e8c950af90216001807d0bae0ca41cb90611a922bcc34e82dc80ff4954780407d88fa000a037c0030bb21a5409b85450a7a2c249884029835a0294014406d80061934247402997fe000c1cb8029174a2ae46078bdb00da2f2c44989e500de170c52a8a5317ea350467a8d7d150646fc37681e5263e233446582d9106e1af4604834f0a5a1cbc39a86cf25fa0784286801880db01b40018bdb072e0ca44488a5514a640cc0f7406d80060e5c194889114aa36648198c0900f6000c1948397112229548198c0917b6294c67a800d1a822a0c49f8d9920c22ae45fa93ff149a46fc08f8db712ee0c4c77c84250186161449c861f19e207b4085806d070a437404c80c480f7000c2ec86950bc2377c1cb832920c233c403694ea80b3000c194889114aa0e5c8198c1520c236645fe8cf1023e01640369349013235ec03c8f6110063684583406d8006176434e853d1502248c1b4404f884a377c46686bd075d00a60d68bff0052013c5d28c0f11be2f2c4488a551a822a0c001889114aa33ec5298ab9072e008c5ae806900b63dd2034c5c52422) (ReplayFast.packedGroup 6 0x145fa8009005b00b45354009855e09f2002c83f00950006000919900110006001800900be0004002818b041e0abc02980490f4a1d24194834f072e030c492804d1a923d7c73580f1090603347804049800607dc0fc81a9112a294c49f8cf514b6358c52a8cfb06520e5c05b81a315da034c3ef85cb0da6133494b8e01233a042c06e822500920b9c08740dd800600ec0f4822124aa053a069c003016e068c1cb832903f2225452e8d9314aa33ec069803b0d2a089438e80490272298a069c1f704420ba476d40b780060ca43d88259273e0c6456c87a080bf00041578009006e00140298001055e00240c581a9019e0b9411082770142039407981a3044a09d444a912714aa0c941918d9919f611bc06940538002001410788e3055e00240018329072e225452a8a5b1b3233ec4e880530f4a189435b4053951202a4029824f03460114112822103f206a417490ef099202dc908893d01c6017a05bc003024e282c34b82730e524d2418b8eac800300248cc8000801b000c107800d03ee1b4c44c8a5319ea24fc3f788cc801b000c53a820f001a4e446708425119634c441983bd042100360018397065234bc39285dd0216091c1758eb5061d0006002820f001200043d2800d016e000c00280090e923d7c57f817d112a52dc52981f7127e1fbc98f40b78012000400183290f4a046a037c4dd0bbe1bd4261400d80020024001812f0652028c3a48707006e35ec3d480a6800300140d4818b0012000400681f9112a295467d82ff00dd017e17481f9035209dc112805301ba093c0d1805f13be278447a8267088e0af4652406f8442225452a82e900de000c67d8397028614b434b822d0bee4d24676406f844207e444a8a5314b62744174806f011b084467a81a9041e09dc0fb82b71b6e02dc8fd857480df000c1cb81f90bbe0564085811d024a089402985b7049e068c17590ef01b2132440e830b0de218ba006c005000208840d4820f03160024006806f044203cc5448275030607da037c5c503520844361889319c2290452a8d310e7a27a416889ea801b08840d4820f04ee01bc084813304ea0b5c0fb8893243e294c1918cf523f6003430a85751a021622037c221112629545298a5d142633d410881a9041e09dc07982d700de07dc15b812b1b6d01be00187af06520e5c49285e5028202ec0ac93031039000600180050352083c0c5800901ce07e44488a5514a636645158cf5001e23344658d890d7a05842ec815f011a1c2c01d869500de0894029827505ae390441b8493093e125c302860d05ee0364006850113b6093c141800105d502360018025041e06a44488a5319ea362446588cd14b6358c52a8a2b1b32084415b9005023e09d416b8e0b11e220dc3b48493093e125c4ad808d0a0241bc4b289db044a0a0c14782931226088c1268b0482c333d4698928f042201140fb400f800610941948587072e1c94697825f0216003c53180d905d5057e00180e70bb21fec0048397017e01fa0acc449084e054205fc7b1063227fc05f40e7800600240738097072e0394143814b82961c740bf414b80060e5c03f40e78012000c1cb80e5050e142c486871d02fe023a03fc90d011d0186001860d0c121dec25a8ae6800b002400280e70f4a1d2403091990296237c1578bd3112a295467d8d4102be17140ac88b307de01fa0afc7a501f609cc0a141598ff625ba0a5c89114aa350445680030012039c00281590f4a01840be87490ff61dfc249814b02b7117c0f08003072e03c421c846482972244337814a8287049c0a1415980c20024073800502af000c3d2817d0bca3bfa0aac1cb124103c600187a50e921dfc9a48e53096621c442280f1198d05060018397065234845538452818b000c1cb8329025e2bb43d28749018a2bc46908660825f29d40014061800600240308004825b000c030c13126921e9407d814100f100160968061000a039c004878d059a3dd444a88e5038a29545e38bf7176a1cf48c8412d80c20024096812f112a294c49f878d0006169415d81bb152641ca097cb2700c104b6073800900c204bc001809702590546001839706520e0c697863708723aca047cf5f0005018600280e7011e018446f8897281e22520a1c00306520e5c1a786cf0dca1b84547413b912e4102093c0030dbe177c1948397069e1cd40f08cc7024e114ca7585352311049e9c88a08811f000c00280e7001204ec093814311be0abc6038c1516fe00ec5b28f07146e29541098d992082124c047839712ba35ec761871d0d4e29c42fc8358811f000c2eb8b1b0c7218141d486a7011d050e0738127025d04ee001800501ce1764093889514aa29746cc8d930276237c1578bc11906410401d869509262d943068049027303644d5813903a2042c3e289208277039c097c005059a225452a8d99116a0fbc0018f6100b1049e00180090f620c6404b8061055e21ec9e681be817f000c56c869e80c339d4002827c80b3000c194839712ba3c0410980d900b23d5c5db8b75105a2d6a02cc00306522eec5af882d16f101565cc8b9b00c22e8a002c0e70012494c00280550ff6016444a8a5519f635049c188df11590166001814300ab00140049253025e1f3c07380590c3a225452a8a5319f64e0c46f81ef01662ec402a8bd881672ebc5e980b3178501660048127000a))) (q (q (ReplayFast.packedGroup 6 0x5104270853f26fa076c5a0404b80060ca4000838915e20ed421287251a5e097c3bc85e50095014e00580a5178d012e00184e11a8215cc1948001071214fc24890d5098e04842a680f707f222c2018c00306521ec412c939f06320f6456c837726622862007c00306520014000838920c2003c0988af2801f0014013802d055e0004018802b056e039400793f68063009c1c4814b0006009c194838920c22bc47d380fd1ec20f849cc83ef1b42223c12f948314aa0e0c6a08dbd012622ba013c00304b20f649988026805b0abc0028001071200c401e804f108a139477694b7005a083c5648bad16fe010c5e98391023a00440ac402d800a00041c4803d055e012c016802a809f000c19486b6805b001401e800100620abc1c4804b0042013c2db888f002e00b4212939115b64fda016c0030652114c3928d2f005a097c091404f800a0abc47c80ec8097000c19490b91f4e4aa408e842504be4fdca5b86bd26fd00f63d880bb165100c60018389050e175c013807e8057068c1c88224804f000c04b80be800b00140d6401d90823fba00dc02519f627a44f58ef30fc20c9419180e8800b009c00d801d000200f40218005005600c2002c003007a006c00e80010086237c4478a5314aa0ca401380050712030c024903303de2f6a01ec003000a009c00e81290076303c018c8df029a2f2a013c00300360074002800107120d3c06f80390086237c018888f14aa294c6cc8d4119ea00f401980271a922bcc43b869710663f84367402780060d3c22b8063004d00f600083890072030c02480c300f609f2018c00100360e24002803900860074065803d006600c2024cb7507222d6a019c0030072037c1948311062e00cc13980790e0a040422e80190a6a5324347403d80061a542ec864d00da181430484b7288500e6001834f03d24f6401987350d2e09cc9a48317077100ce370894a8063018c01c402791be29545298d4119ea22bc1f78032803b000c00d800500020e241a780450152010c46f803d0162007422b888f00621fec049806310e20c4441f805e803b000c0548051008a190401391b70a32012400e856b26920c1c09f8d0a8093000c3208027236e02a402885191ee20f0c2548ddf210a53ac2558b3a80872dfc1c88b64807b0114055805b0073237c4a2403390f2499c231401b981e006c002403191be30aa00dc00311be2c5c18c80631289005e6c58595014a0e4454a4015814a303a002cc0f000a0abc5fa888f1b162ae40524005981e000c00a8005055e00041c4801b0eba02b44478a551a8200c4010806b018200cc12e865f0056005a019c0b9000500c600182af000a005400d80ad014e223c3308aed0eba04a45858af30a9a2e945fa801794aa33ec0708a5319ea350415791bf200a00c436680168063294c67a808080370054000801b16ba00ae1c88b7680372fd400a82af000a223c52a8a5319ea006c55c8d8b00020e2401c802b0a7a000c40a807706523e9c420875726ae027c018402b805615142a180318006377c5028921210a1de2015c00306523e9c420802b110a074a015c003269200cc540804f0d120db43928b5518ed006e2ec802a802b2fd46078003162e001415780010712006c018888f0072005403b88150a7a000c1948445008620fc9ab4015823200542a285430079010e10d83a7007b000c19484450436229c490403994aa3504166907a802b295467d80e114a633d46c58015006700940ed819501d60d2200ac003009e005451c8d2e8063000c19488b701321a7401886170daa15948d88a808063000c19480990d3a22dc18c84b70c1a00cc1b0828104a200c404a4033800622dc19480990d3a12dc306832f006314e4540401b804a0994000838902520e4c4ca8997111e254c52a8a5314ba350467a8a131572006c0609005237e075c154844715062ffa00dc00300860ca445b8f6107c202641f7822b0d3a22bc36a82cd0962013c3bc8d2e802f22b401888b0800f1a4c34481951c5500160008005000e000c157888f14aa2ae400b812900661774005842517a618645e34017855e223c55c8d8b00422d74052839116fd001e0018005174a0abc0008389000e005c03a806b00362cec2db888f14aa3504016805f06223cd4101402d8bbe1bc47e840178006177c19482af111e29546a0802b002e177c3788009107e150c02b83af0d260654678402196e60e445ac40179242377c4d8805e800f000c2ef8005055e00cc17d92a9023a375c57c89a5020a109c10582070c6e223c59e859914aa35043fc80091af62094010400580062e941578b17000a223c52a8d8b19f6350455c8007007a2fd4052801717823e5c5e9401780060ca404c8077088a017c58b827d009620fc29b9356800f000c1578b1700022e94002888f14aa3504194844500be0c641c485df084e00e400385b70c5e18c426f857b02460df41158280800f000c1948445084e177c02f92a9023a2c8c31b84df0b3203bc06b817111d201dc5968009020e001a002c0030652111402f8b1706320abc3e480170e4200140248b5d005a2f1c5f98ab1111e29545298cfb1a822a0c034402d80a600b413e40538096014a02fc00325762482029c5b3107e21d2025c7fb005a22b2024c0030c7602642dc84b703f500160018017162e0ca422285df084e18dc09280190b66) (ReplayFast.packedGroup 6 0x199c2d282af001203d40728a6b14de160c509800b0bfe1dcc8dd400b8082006c00487af124a17940728007007a013c03793310de2015c9bf4007801204b40058007001201040a580090082017c2eb808e8017009c0044007800200ec3338007005a002400d806300b6009c0298fa700164a1400b8049274a01b41c18461055e17fc264842502164ab2004c001091900160008664800709bc000c0050002062400140059d8e000e0088003000a002402e812f0056000403280a3041e0034020842f051604c40304009835a000e001805d055e030c00840038022002402e800500020efc00180430186008402380288013004402e801500021e9409880fb008a01e2001c0090f7a000c33f8d49006a012a00ac0150bd600460008011000a0324034401580ba2f2c03a80c317ea00144488a5d1b26509c6c5801480f71d44008814480cf0104007405d8002017400882691b42019a02ec001002210bc0a4404980b601f4024842b04be08fa001c05d000501de1da800280e720f4001406d8e4a000a012c025069101ae1a78002807700ec00140699e02000a033c95d0005018e7b0800280c353ac001405f921a000a02dc3e1000501660be800280af031c0014055903a000a029d3990005012e1eb800280934aa40014045881a000a020c397000500fe20b8002806b03fc001402d81fa000a00fc0f90005006e194800280330db400140118806000a005c4150005002611c8002800f0eb40014005800600040418003000e00049938221075a0cac201836701b200144e482af0635001e00183ad00020cac201836701b24c9c094800513920abc4478a551b1633ec00392111549001600180050002100c19580b5075a476c1b3898901de12cc4128e6b000626242f283ad0656100c1b383b123b601dc1b2813501de12cc29c849124ea09a43f584ec800b000c0009327077e020c002820f24ea272417281f7056e0abc15893f714a633d449f8508800b000c0008083264e04a400489c900090026001800101064c9c201812901ca2724157888f14aa362c6a08ab9000e3714089827c800b0abc4478a551b16350467d8009000a383c003c2af0022014c5e940058006000415784030226001461c9183270610942f293f70d7a036a002c0030bbe100c19580bc800300142af8019000a002c00080070712000c0488723003601ac8cc82628037000c048843b065241845798d49026212f408a803e803300142af80010016001c002802b0042239476388f904f9001e001800b000a00640038505000602141948fa71b8238845aa9469035a2b9471640078006002c0028505003202140038091065200041c480b5018a38845aa8c7706ca0fbc1648eee800f000c00c800b000a00041c480fd26ce000c0bf807d00ce03f46e08091027a001c06a8779097a01842b084910f26098c04f84ec8033000c094800b000a169400c8277031606a46e08505002e042c08e8211044218740fb928b0d7e27f467d82ff0bde07e424d80e500363b1c7bf40198006002c0028505000a002c0008ec7012646641648944802f026c001400b800600144bc800500060ca40578fa70c260062003c00306522bcc0398a3c800b000c194800500020e24003834f001e005c00587490f4a03ec01b804d00f2352416f88710d9e21140aa8cc68017000c00b800500020e24003800f00620ca4005820f17c6010c8b38bd301ca2bc4422938313de27d449f8c670276007c12f8eed1eda0e0a00fc003065200041c48af1108a0d3c00f810b0ef23ee427085410d7a167200fc00306522bc442281e9001e00c41a7838302a603e407784e1005a2bd2005c017000a00041c48007001e00c400f871d00a200ac02488df0046223c52a8a5319f635040708035001601541c88a8300d22db201ac04b04f9008e00180f30206027421c892129d6010425584d70069007e0018017000a00041c48007001e00c41a78329025203941da8af103d200e45768845001606a411081f703f21b4c01189fd232a4a5c264810b0f363bb43d180dd02a627d407c80ef18ce007c016ccf10a8244843c840238442039417480010712003c95881f6803f024c16b8e868017237c02a888f14aa294c67d8d4101c246fc0058bc3175e022c0594017800600140008389000e003c0188329019e030c01d9061008600ac46f888f14aa36646a0801719e2051a00bc02b01263f5402c400f80060ca40118045007a013c04e884509ca1b9c00f8eed296e031c0a84007800a0004157802d0062001c107804301ca223c52a8cfb1a82003c0629382801f000c79a8f60800f000c002802d00620abc0008389001e001c3a487a5014e0314010802b02ae18743618eff002e109421c8d31198e29e491e8e2d135a3d645e1401780061e948eb8d2f01a2120c24492f71cd638b40de886108d1001e0078005005a00c41578001000e062c110802b111e0394529808d03f1001e002802d00620abc00080070042223c52a80171a820024025c1370241001e001800f000a00b401882af065200041c4812901ca0ed4578866115da2114585888f14aa362c67d8d4101c2014c02593f727ea001c2f290331dda520c2648e2b01260b52003c0030d7a00c40728aed0cc20ca45788845076a0abc02b9483000e09f202bc00316160ca47d38af1076a4e6400186bd01de)) (q (ReplayFast.packedGroup 4 0x54020801b00121ebc0729199124a0abc01180a100a100560018001001a002c00488ad14d6004431480150111004600089f30022193c510800d21a2001c1e385a6802b000c00080070b4e22b45328cf514d626b4020800900363f7c06c80150bfe00c480087df00aa1324419904e802b0104004803d009e015447940118002001c2d3800b001203cc37d91ac801b00040208009000e169c00585c50ff6004c8cc883b1cf203cc23086fb001a0a2c007806b0bfe21c489086d31db6314c4f784c9127e26cc776855b252e19c408585231aea1e42006c0030002001c004801301e61bec8cc846121a21ff42d3800b001a17fc76d81ef13dd00360008003000a001c004801301e61bec3148e7903fa4664230883b21a2201c40487fd0ff601042d3800b0b8a019c027807b0cce15cc2938f970d8627bc4fa8cfb13e605743ec8cf51366274450781850dda274c4f888cf0ce21c4c4a680870a5e075c23b90ee8017000400380090082002c06f800f00d600e42ff80310e3a00cc0288117003a008c402400b8002000c2d2846121a2001c2d380090cce0abc00586fb001a2714327810d0ff641ec5358a2113e63ff2006c0030002001c00586fb0b4a0abc020801b21a2002403b939f138a193c0908cf1122e007c01f80188017000c00080070b4e) (q (ReplayFast.packedGroup 3 0x1040358059009a35240ad40038002019c00440018012466400080050006001c2d386670012002c3d2874908c20abc00685ff0ee6170c77b8025247a27f450789f312ee102c8ca80710aaa49ec4eb400d8002000c23080070b4e199c004800b00360034007907b14d627cc8d6849300e6531a007c0010012002c3d280fb0ff6004c1dd883b068a01ec596400d80120a7c005c001001202240018001000a001c00685a70016005c314801114d622cc50386fb002a01042e290d100120a2c00785ff00621b4c0fe8c530ce619c48d684cb030e27bc4fa893f18ce274494b88830ede06bc133802f1266153c8888110802f) (ReplayFast.packedGroup 0 0xc000800900161e94003801b006e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457882 : (runProg 6 (evenMask 217) (s2457882,get4 s2457882 0) p2457882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h32 h44 h46 h51 h52 h58 h59 h61 h91 h96 h120 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457882 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2760,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z824 65),Z3722,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1505 u32 32),Z4148,(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2158⟩,⟨⟨(R u7 Z292 7),(R u57 Z2928 57),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z998,Z3895,Z998,Z998⟩,(R u65 Z1673 65),Z2311⟩,⟨⟨Z468,Z3339,Z468,Z468⟩,⟨Z1158,Z3970,Z1158,Z1158⟩,(R (R Z1823 u44 44) u52 52),Z2430⟩,⟨⟨Z633,Z3547,Z633,Z633⟩,⟨(R (R u91 Z1371 91) u123 123),Z4049,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,(R u7 Z1974 7),(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2788,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,Z3778,Z863,Z863⟩,Z1526,Z2200⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1039,Z3915,Z1039,Z1039⟩,Z1707,Z2362⟩,⟨⟨Z513,Z3390,Z513,Z513⟩,⟨(R u57 Z1226 57),Z3992,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1851,Z2466⟩,⟨⟨(R u70 Z679 70),Z3598,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u96 (R u91 Z1407 91) 96),Z4082,(R u96 (R u91 Z1407 91) 96),(R u96 (R u91 Z1407 91) 96)⟩,Z2013,(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2836 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z895,Z3825,Z895,Z895⟩,(R u91 Z1571 91),Z2254⟩,⟨⟨(R u1 Z382 1),(R (R Z3209 u122 122) u125 125),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1079,Z3933,Z1079,Z1079⟩,Z1742,Z2384⟩,⟨⟨Z557,Z3439,Z557,Z557⟩,⟨Z1274,Z4010,Z1274,Z1274⟩,Z1890,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z721 71),Z3641,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1429,Z4112,Z1429,Z1429⟩,Z2064,Z2688⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u120 Z2889 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u91 Z942 91),Z3866,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u96 Z1634 96),Z2270⟩,⟨⟨Z433,Z3267,Z433,Z433⟩,⟨(R u7 Z1124 7),Z3952,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1784,Z2410⟩,⟨⟨Z599,Z3500,Z599,Z599⟩,⟨Z1312,Z4029,Z1312,Z1312⟩,(R u70 Z1940 70),Z2548⟩,⟨⟨(R u96 Z775 96),Z3690,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨Z1468,Z4130,Z1468,Z1468⟩,(R u121 Z2104 121),(R Z2721 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2771,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z832 65),Z3739,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R u96 Z1511 96),(R Z4153 u51 51),(R u96 Z1511 96),(R u96 Z1511 96)⟩,(R Z2166 u122 122)⟩,⟨⟨(R u7 Z296 7),(R u121 Z2944 121),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1002,Z3899,Z1002,Z1002⟩,(R u65 Z1681 65),(R Z2323 u125 125)⟩,⟨⟨Z473,Z3353,Z473,Z473⟩,⟨(R u96 Z1191 96),Z3976,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1828,Z2434⟩,⟨⟨(R u6 Z644 6),Z3564,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1375,Z4054,Z1375,Z1375⟩,(R u71 Z1988 71),Z2621⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z2793 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z872,Z3801,Z872,Z872⟩,Z1550,Z2209⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3158,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1048,Z3919,Z1048,Z1048⟩,Z1717,Z2367⟩,⟨⟨Z527,Z3412,Z527,Z527⟩,⟨(R u121 (R u91 Z1246 91) 121),Z3996,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1866,Z2474⟩,⟨⟨(R u7 Z691 7),Z3606,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u91 Z1411 91),Z4087,(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R Z2035 u56 56),Z2676⟩⟩,⟨⟨⟨Z161,(R u120 Z2840 120),Z161,Z161⟩,⟨Z899,Z3837,Z899,Z899⟩,Z1576,Z2258⟩,⟨⟨(R u65 Z399 65),(R (R Z3232 u59 59) u61 61),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1093 70),Z3937,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1746,Z2388⟩,⟨⟨Z566,Z3446,Z566,Z566⟩,⟨Z1283,Z4014,Z1283,Z1283⟩,(R Z1901 u69 69),(R u121 Z2516 121)⟩,⟨⟨(R u71 Z729 71),Z3651,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1440,Z4116,Z1440,Z1440⟩,(R u57 Z2074 57),(R u120 Z2692 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z2897 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z973 u52 52),Z3875,(R Z973 u52 52),(R Z973 u52 52)⟩,(R (R u96 Z1638 96) u128 128),Z2274⟩,⟨⟨Z442,Z3318,Z442,Z442⟩,⟨(R u7 Z1130 7),Z3958,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1795,Z2414⟩,⟨⟨Z607,Z3510,Z607,Z607⟩,⟨(R Z1319 u122 122),Z4034,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1947 70),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u96 Z784 96),Z3699,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨(R Z1478 u125 125),(R Z4134 u51 51),(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2112,(R Z2726 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2780 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z840,Z3760,Z840,Z840⟩,⟨Z1516,Z4159,Z1516,Z1516⟩,Z2170⟩,⟨⟨(R u71 Z302 71),(R (R (R Z3074 u52 52) u58 58) u59 59),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1019,Z3903,Z1019,Z1019⟩,Z1687,(R Z2327 u125 125)⟩,⟨⟨(R Z495 u27 27),Z3376,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u120 (R u96 Z1198 96) 120),Z3980,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,Z1837,(R (R Z2457 u44 44) u46 46)⟩,⟨⟨(R u70 Z664 70),Z3570,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1395,Z4058,Z1395,Z1395⟩,(R u71 Z1997 71),Z2627⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2804,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z878,Z3811,Z878,Z878⟩,(R u96 Z1562 96),(R Z2219 u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R Z3181 u46 46) u58 58) u61 61),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,Z3923,Z1057,Z1057⟩,Z1724,Z2372⟩,⟨⟨Z533,Z3422,Z533,Z533⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4000,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R Z1878 u5 5),Z2483⟩,⟨⟨(R u7 Z700 7),Z3613,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1415,Z4103,Z1415,Z1415⟩,Z2042,(R u120 Z2680 120)⟩⟩,⟨⟨⟨Z188,Z2845,Z188,Z188⟩,⟨(R u91 Z926 91),Z3854,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u96 Z1616 96),Z2262⟩,⟨⟨(R u65 Z409 65),(R (R Z3237 u59 59) u61 61),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1100 70),Z3942,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1772 u51 51),Z2393⟩,⟨⟨Z575,Z3472,Z575,Z575⟩,⟨(R Z1293 u58 58),Z4020,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1912 6),(R u121 Z2525 121)⟩,⟨⟨Z739,Z3656,Z739,Z739⟩,⟨(R Z1454 u61 61),Z4121,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u57 Z2081 57),Z2701⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R u120 Z2906 120) u128 128),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z977 u52 52),Z3879,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u1 Z1647 1),(R (R Z2297 u46 46) u61 61)⟩,⟨⟨Z451,Z3323,Z451,Z451⟩,⟨(R u71 Z1144 71),Z3962,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1799,Z2419⟩,⟨⟨Z613,Z3519,Z613,Z613⟩,⟨(R u91 Z1350 91),Z4039,(R u91 Z1350 91),(R u91 Z1350 91)⟩,Z1952,Z2570⟩,⟨⟨(R u1 Z798 1),Z3708,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1486,Z4139,Z1486,Z1486⟩,(R (R (R Z2140 u44 44) u46 46) u58 58),(R Z2747 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2784,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z3769,Z854,Z854⟩,⟨(R u96 Z1520 96),Z4166,(R u96 Z1520 96),(R u96 Z1520 96)⟩,(R Z2192 u44 44)⟩,⟨⟨(R u71 Z310 71),(R (R (R Z3078 u44 44) u52 52) u58 58),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,Z3907,Z1032,Z1032⟩,Z1698,Z2358⟩,⟨⟨(R u91 Z506 91),Z3384,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u120 (R u96 Z1207 96) 120),Z3984,(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,Z1847,(R (R Z2461 u44 44) u46 46)⟩,⟨⟨(R u70 Z673 70),Z3589,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u91 Z1403 91),Z4078,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u71 Z2003 71),Z2639⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z2829 u51 51) u56 56),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z886,Z3818,Z886,Z886⟩,(R u96 (R u91 Z1566 91) 96),Z2250⟩,⟨⟨(R u1 Z373 1),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1073 6),(R Z3927 u51 51),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1731,Z2380⟩,⟨⟨(R Z551 u44 44),Z3432,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u121 Z1261 121),(R Z4004 u51 51),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1883,(R Z2487 u128 128)⟩,⟨⟨(R u7 Z706 7),Z3632,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u96 Z1419 96),(R Z4107 u51 51),(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R u120 Z2049 120),(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2850,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u91 Z933 91),Z3861,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u96 Z1624 96),Z2266⟩,⟨⟨Z421,(R (R (R Z3260 u123 123) u125 125) u128 128),Z421,Z421⟩,⟨Z1110,Z3946,Z1110,Z1110⟩,Z1777,Z2398⟩,⟨⟨Z579,Z3483,Z579,Z579⟩,⟨Z1301,Z4024,Z1301,Z1301⟩,(R u6 Z1924 6),(R u121 Z2532 121)⟩,⟨⟨(R Z763 u32 32),Z3666,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1460,Z4125,Z1460,Z1460⟩,(R u121 Z2096 121),Z2707⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R u120 Z2910 120) u128 128),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z986,Z3883,Z986,Z986⟩,(R u1 Z1656 1),(R Z2302 u61 61)⟩,⟨⟨Z459,Z3331,Z459,Z459⟩,⟨(R u71 Z1152 71),Z3966,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1812,Z2424⟩,⟨⟨Z622,Z3534,Z622,Z622⟩,⟨(R u91 Z1360 91),Z4043,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u7 Z1967 7),Z2579⟩,⟨⟨(R u1 Z808 1),Z3715,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1491,Z4144,Z1491,Z1491⟩,Z2147,(R Z2752 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2761,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z826 65),Z3733,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R u96 Z1508 96),Z4150,(R u96 Z1508 96),(R u96 Z1508 96)⟩,Z2161⟩,⟨⟨(R u7 Z293 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z999,Z3896,Z999,Z999⟩,(R u65 Z1675 65),Z2313⟩,⟨⟨Z469,Z3341,Z469,Z469⟩,⟨Z1163,Z3973,Z1163,Z1163⟩,(R (R Z1824 u44 44) u52 52),Z2431⟩,⟨⟨(R u6 Z635 6),Z3550,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R u91 Z1372 91) u123 123),Z4051,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,(R u7 Z1976 7),(R Z2591 u122 122)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2790 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z866,Z3780,Z866,Z866⟩,Z1532,Z2201⟩,⟨⟨Z315,(R (R Z3102 u122 122) u123 123),Z315,Z315⟩,⟨Z1041,Z3916,Z1041,Z1041⟩,Z1710,Z2363⟩,⟨⟨(R u91 Z516 91),Z3401,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u57 Z1234 57),Z3993,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1852,Z2468⟩,⟨⟨Z682,Z3599,Z682,Z682⟩,⟨(R u96 (R u91 Z1408 91) 96),Z4083,(R u96 (R u91 Z1408 91) 96),(R u96 (R u91 Z1408 91) 96)⟩,Z2016,(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2837 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z896,Z3830,Z896,Z896⟩,(R u91 Z1572 91),Z2255⟩,⟨⟨(R u1 Z383 1),(R (R Z3210 u122 122) u128 128),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1086 70),Z3934,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1743,Z2385⟩,⟨⟨Z560,Z3441,Z560,Z560⟩,⟨Z1275,Z4011,Z1275,Z1275⟩,Z1892,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z723 71),Z3642,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1430,Z4113,Z1430,Z1430⟩,(R u57 Z2067 57),Z2689⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z2891 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z947,Z3868,Z947,Z947⟩,(R (R u96 Z1635 96) u128 128),Z2271⟩,⟨⟨Z434,Z3270,Z434,Z434⟩,⟨(R u7 Z1126 7),Z3955,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1786,Z2411⟩,⟨⟨(R Z601 u5 5),Z3501,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1316,Z4030,Z1316,Z1316⟩,(R u70 Z1941 70),Z2551⟩,⟨⟨(R u96 Z777 96),Z3691,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨Z1471,Z4131,Z1471,Z1471⟩,(R u121 Z2106 121),(R Z2722 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2775 u56 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z834 65),Z3756,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1512,(R Z4155 u51 51),Z1512,Z1512⟩,(R Z2167 u122 122)⟩,⟨⟨(R u7 Z297 7),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1003,Z3900,Z1003,Z1003⟩,(R u65 Z1682 65),Z2324⟩,⟨⟨Z474,Z3372,Z474,Z474⟩,⟨(R u120 Z1193 120),Z3977,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1832,Z2435⟩,⟨⟨(R u6 Z647 6),Z3566,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1389,Z4055,Z1389,Z1389⟩,(R u71 Z1991 71),Z2623⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z2794 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z873,Z3803,Z873,Z873⟩,(R (R Z1555 u27 27) u32 32),Z2211⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3173,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),Z3920,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1720,Z2368⟩,⟨⟨Z528,Z3413,Z528,Z528⟩,⟨(R u121 Z1249 121),Z3997,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1869,Z2476⟩,⟨⟨(R u7 Z694 7),Z3609,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u96 Z1412 96),Z4088,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R Z2036 u56 56),Z2677⟩⟩,⟨⟨⟨Z162,(R u120 Z2841 120),Z162,Z162⟩,⟨(R (R Z923 u27 27) u51 51),Z3839,(R (R Z923 u27 27) u51 51),(R (R Z923 u27 27) u51 51)⟩,(R u91 Z1578 91),Z2259⟩,⟨⟨(R u65 Z402 65),(R (R Z3233 u59 59) u61 61),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1095 70),Z3938,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1748,Z2389⟩,⟨⟨Z569,Z3469,Z569,Z569⟩,⟨Z1286,Z4015,Z1286,Z1286⟩,(R Z1902 u69 69),(R u121 Z2519 121)⟩,⟨⟨(R u71 Z730 71),Z3652,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1450 u61 61),(R Z4117 u51 51),(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u57 Z2076 57),Z2693⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u120 Z2898 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z974 u52 52),Z3876,(R Z974 u52 52),(R Z974 u52 52)⟩,(R (R u96 Z1639 96) u128 128),Z2275⟩,⟨⟨Z443,Z3319,Z443,Z443⟩,⟨Z1132,Z3959,Z1132,Z1132⟩,Z1796,Z2415⟩,⟨⟨Z609,Z3512,Z609,Z609⟩,⟨(R Z1320 u122 122),Z4036,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1949 70),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z787,Z3701,Z787,Z787⟩,⟨(R Z1479 u125 125),Z4135,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2117,Z2729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2781 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z845,Z3762,Z845,Z845⟩,⟨Z1517,Z4160,Z1517,Z1517⟩,Z2185⟩,⟨⟨(R u71 Z303 71),(R (R (R Z3075 u44 44) u58 58) u59 59),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1022,Z3904,Z1022,Z1022⟩,Z1693,(R Z2328 u125 125)⟩,⟨⟨(R Z500 u27 27),Z3378,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u96 Z1200 96),Z3981,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1839,(R (R Z2458 u44 44) u46 46)⟩,⟨⟨(R u70 Z667 70),Z3581,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1396 u27 27) u32 32),Z4060,(R (R Z1396 u27 27) u32 32),(R (R Z1396 u27 27) u32 32)⟩,(R u71 Z1999 71),Z2630⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2806,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z880,Z3813,Z880,Z880⟩,(R u96 Z1563 96),(R Z2220 u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R Z3183 u46 46) u58 58) u61 61),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1067 6),Z3924,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1725,Z2374⟩,⟨⟨Z538,Z3424,Z538,Z538⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4001,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,Z1879,(R Z2484 u128 128)⟩,⟨⟨(R u7 Z701 7),Z3620,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1416,Z4104,Z1416,Z1416⟩,(R u120 Z2043 120),Z2681⟩⟩,⟨⟨⟨Z189,Z2846,Z189,Z189⟩,⟨Z928,Z3858,Z928,Z928⟩,(R u96 Z1618 96),Z2263⟩,⟨⟨(R u65 Z411 65),Z3257,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1102 70),Z3943,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1773,Z2394⟩,⟨⟨Z576,Z3473,Z576,Z576⟩,⟨(R Z1294 u58 58),Z4021,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1915 6),(R u121 Z2528 121)⟩,⟨⟨Z746,Z3661,Z746,Z746⟩,⟨Z1455,Z4122,Z1455,Z1455⟩,(R u57 Z2083 57),Z2703⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R u120 Z2907 120) u128 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z978,Z3880,Z978,Z978⟩,(R u1 Z1649 1),(R (R Z2299 u46 46) u61 61)⟩,⟨⟨Z453,Z3325,Z453,Z453⟩,⟨(R u71 Z1146 71),Z3963,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1800,Z2420⟩,⟨⟨Z616,Z3522,Z616,Z616⟩,⟨(R u91 Z1353 91),Z4040,(R u91 Z1353 91),(R u91 Z1353 91)⟩,Z1958,Z2571⟩,⟨⟨(R u1 Z800 1),Z3710,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1487,Z4140,Z1487,Z1487⟩,(R (R Z2141 u44 44) u58 58),(R Z2748 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2785,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,Z3773,Z856,Z856⟩,⟨(R u96 Z1522 96),Z4167,(R u96 Z1522 96),(R u96 Z1522 96)⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u71 Z311 71),Z3098,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1034,Z3908,Z1034,Z1034⟩,Z1701,Z2359⟩,⟨⟨Z507,Z3385,Z507,Z507⟩,⟨Z1216,Z3987,Z1216,Z1216⟩,Z1848,Z2462⟩,⟨⟨(R u70 Z674 70),Z3591,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u91 Z1404 91),Z4079,(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u71 Z2004 71),(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z2833 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z889,Z3820,Z889,Z889⟩,(R u96 (R u91 Z1567 91) 96),Z2251⟩,⟨⟨(R u1 Z376 1),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1074 6),(R Z3928 u51 51),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1733,Z2381⟩,⟨⟨(R Z552 u44 44),Z3433,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1269,Z4005,Z1269,Z1269⟩,Z1884,Z2488⟩,⟨⟨(R u71 Z714 71),Z3633,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u96 Z1420 96),Z4108,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R u120 Z2051 120),(R u120 Z2685 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2858,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u91 Z935 91),Z3862,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u96 Z1625 96),Z2267⟩,⟨⟨Z424,(R (R Z3261 u125 125) u128 128),Z424,Z424⟩,⟨(R u7 Z1116 7),Z3947,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1778,Z2399⟩,⟨⟨Z580,Z3488,Z580,Z580⟩,⟨Z1303,Z4025,Z1303,Z1303⟩,(R Z1926 u46 46),Z2537⟩,⟨⟨(R u96 Z768 96),Z3670,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨Z1462,(R Z4126 u51 51),Z1462,Z1462⟩,(R u121 Z2098 121),Z2712⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R u120 Z2911 120) u128 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z990,Z3884,Z990,Z990⟩,(R u1 Z1659 1),Z2303⟩,⟨⟨Z460,Z3333,Z460,Z460⟩,⟨(R u71 Z1153 71),(R Z3967 u51 51),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1820 u44 44) u52 52),Z2425⟩,⟨⟨Z625,Z3540,Z625,Z625⟩,⟨(R u91 Z1362 91),Z4045,(R u91 Z1362 91),(R u91 Z1362 91)⟩,(R u7 Z1968 7),Z2583⟩,⟨⟨(R u1 Z811 1),Z3716,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1499,Z4145,Z1499,Z1499⟩,Z2150,Z2753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2762,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z828 65),Z3735,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R u96 Z1509 96),Z4151,(R u96 Z1509 96),(R u96 Z1509 96)⟩,(R Z2164 u122 122)⟩,⟨⟨(R u7 Z294 7),(R u121 Z2942 121),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1000,Z3897,Z1000,Z1000⟩,(R u65 Z1676 65),Z2315⟩,⟨⟨Z471,Z3351,Z471,Z471⟩,⟨Z1164,Z3974,Z1164,Z1164⟩,(R (R Z1825 u44 44) u52 52),Z2432⟩,⟨⟨(R u6 Z638 6),Z3559,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R u91 Z1373 91) u123 123),Z4052,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u7 Z1977 7),(R Z2592 u122 122)⟩⟩,⟨⟨⟨Z35,(R u120 Z2791 120),Z35,Z35⟩,⟨Z868,Z3782,Z868,Z868⟩,Z1534,Z2203⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3103 u123 123) u128 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,Z3917,Z1043,Z1043⟩,Z1715,Z2365⟩,⟨⟨(R u91 Z519 91),Z3403,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u57 Z1235 57),Z3994,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1858,Z2470⟩,⟨⟨Z686,Z3602,Z686,Z686⟩,⟨(R u91 Z1409 91),(R Z4084 u51 51),(R u91 Z1409 91),(R u91 Z1409 91)⟩,Z2022,(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z2838 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z897,Z3833,Z897,Z897⟩,(R u91 Z1573 91),Z2256⟩,⟨⟨Z391,Z3211,Z391,Z391⟩,⟨(R u70 Z1089 70),Z3935,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1744,Z2386⟩,⟨⟨Z562,Z3443,Z562,Z562⟩,⟨Z1277,Z4012,Z1277,Z1277⟩,Z1895,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z726 71),Z3644,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1431,Z4114,Z1431,Z1431⟩,(R u57 Z2070 57),(R u120 Z2690 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z2892 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z951,Z3873,Z951,Z951⟩,(R (R u96 Z1636 96) u128 128),Z2272⟩,⟨⟨Z437,Z3276,Z437,Z437⟩,⟨(R u7 Z1127 7),Z3956,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1789,Z2412⟩,⟨⟨(R Z602 u5 5),Z3505,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1317 u122 122),Z4031,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1944 70),Z2560⟩,⟨⟨Z778,Z3696,Z778,Z778⟩,⟨(R Z1476 u125 125),Z4132,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u121 Z2107 121),(R Z2724 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2776 u56 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z835 65),Z3758,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1513,(R Z4156 u51 51),Z1513,Z1513⟩,(R Z2168 u122 122)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3052,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z3901,Z1004,Z1004⟩,(R u65 Z1684 65),(R Z2325 u125 125)⟩,⟨⟨Z478,Z3373,Z478,Z478⟩,⟨(R u96 Z1194 96),Z3978,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1833,Z2444⟩,⟨⟨(R u6 Z650 6),Z3568,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1390,Z4056,Z1390,Z1390⟩,(R u71 Z1993 71),Z2624⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2796,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z875,Z3805,Z875,Z875⟩,(R (R Z1559 u27 27) u32 32),Z2214⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z3179 u46 46) u58 58) u61 61),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1053 u69 69),Z3921,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1721,Z2369⟩,⟨⟨Z529,Z3415,Z529,Z529⟩,⟨(R u121 Z1251 121),Z3998,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1874 u5 5),Z2479⟩,⟨⟨(R u7 Z695 7),Z3610,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u96 Z1413 96),Z4089,(R u96 Z1413 96),(R u96 Z1413 96)⟩,Z2038,(R u120 Z2678 120)⟩⟩,⟨⟨⟨Z163,Z2843,Z163,Z163⟩,⟨(R (R Z924 u27 27) u51 51),Z3840,(R (R Z924 u27 27) u51 51),(R (R Z924 u27 27) u51 51)⟩,(R u91 Z1579 91),Z2260⟩,⟨⟨(R u65 Z403 65),(R (R Z3234 u59 59) u61 61),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1097 70),Z3939,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1751,Z2390⟩,⟨⟨Z572,Z3470,Z572,Z572⟩,⟨(R Z1291 u58 58),Z4016,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1905,(R u121 Z2522 121)⟩,⟨⟨(R u71 Z732 71),Z3653,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1451 u61 61),Z4118,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u57 Z2078 57),Z2697⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u120 Z2901 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z975 u52 52),Z3877,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1640,Z2276⟩,⟨⟨Z448,Z3320,Z448,Z448⟩,⟨(R u71 Z1139 71),Z3960,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1797,Z2416⟩,⟨⟨Z610,Z3515,Z610,Z610⟩,⟨(R Z1321 u122 122),Z4037,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1950 70),(R Z2566 u58 58)⟩,⟨⟨Z792,Z3703,Z792,Z792⟩,⟨(R Z1480 u125 125),Z4137,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2126,Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2782 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z847,Z3763,Z847,Z847⟩,⟨(R u96 Z1518 96),Z4161,(R u96 Z1518 96),(R u96 Z1518 96)⟩,Z2188⟩,⟨⟨(R u71 Z308 71),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1027 u5 5),Z3905,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1695,Z2356⟩,⟨⟨(R u91 Z503 91),Z3380,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u120 Z1202 120),Z3982,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1842,(R Z2459 u46 46)⟩,⟨⟨(R u70 Z668 70),Z3582,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1400 u27 27) u32 32),Z4061,(R (R Z1400 u27 27) u32 32),(R (R Z1400 u27 27) u32 32)⟩,(R u71 Z2000 71),Z2632⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2820,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z882,Z3816,Z882,Z882⟩,(R u96 Z1564 96),(R Z2221 u123 123)⟩,⟨⟨Z368,(R (R Z3184 u46 46) u58 58),Z368,Z368⟩,⟨(R u6 Z1069 6),Z3925,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1727,Z2377⟩,⟨⟨(R Z549 u44 44),Z3425,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4002,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z1880,(R Z2485 u128 128)⟩,⟨⟨(R u7 Z703 7),Z3625,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1417,Z4105,Z1417,Z1417⟩,(R u120 Z2045 120),Z2682⟩⟩,⟨⟨⟨Z190,Z2847,Z190,Z190⟩,⟨(R u91 Z929 91),Z3859,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u96 Z1619 96),Z2264⟩,⟨⟨(R u65 Z412 65),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1103 70),Z3944,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1774,Z2395⟩,⟨⟨Z577,Z3477,Z577,Z577⟩,⟨(R Z1295 u58 58),Z4022,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1918 6),(R u121 Z2529 121)⟩,⟨⟨Z752,Z3663,Z752,Z752⟩,⟨Z1456,Z4123,Z1456,Z1456⟩,Z2086,Z2704⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 Z2908 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z981,Z3881,Z981,Z981⟩,(R u1 Z1650 1),(R (R Z2300 u46 46) u61 61)⟩,⟨⟨Z454,Z3327,Z454,Z454⟩,⟨(R u71 Z1148 71),Z3964,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1803,Z2421⟩,⟨⟨Z618,Z3524,Z618,Z618⟩,⟨(R u91 Z1356 91),Z4041,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u7 Z1962 7),Z2573⟩,⟨⟨(R u1 Z802 1),Z3712,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1488,(R Z4141 u51 51),Z1488,Z1488⟩,(R (R Z2142 u46 46) u58 58),(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2786,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z858,Z3775,Z858,Z858⟩,(R u96 Z1523 96),(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u71 Z312 71),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,Z3911,Z1035,Z1035⟩,Z1704,Z2360⟩,⟨⟨(R u91 Z510 91),Z3386,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u57 Z1223 57),Z3988,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1849,Z2463⟩,⟨⟨(R u70 Z676 70),Z3593,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u91 Z1405 91),Z4080,(R u91 Z1405 91),(R u91 Z1405 91)⟩,Z2005,(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2834 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z892,Z3823,Z892,Z892⟩,(R u96 Z1569 96),Z2252⟩,⟨⟨(R u1 Z377 1),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1076 6),Z3929,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1736,Z2382⟩,⟨⟨(R Z553 u44 44),Z3434,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1270,Z4006,Z1270,Z1270⟩,Z1886,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z717 71),Z3635,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1421,Z4110,Z1421,Z1421⟩,(R u120 Z2054 120),(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u120 Z2886 120),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z937,Z3863,Z937,Z937⟩,(R u96 Z1627 96),Z2268⟩,⟨⟨Z425,(R (R Z3263 u123 123) u125 125),Z425,Z425⟩,⟨(R u7 Z1118 7),Z3948,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1780,Z2401⟩,⟨⟨Z590,Z3491,Z590,Z590⟩,⟨Z1306,(R Z4026 u51 51),Z1306,Z1306⟩,(R u70 Z1935 70),Z2541⟩,⟨⟨(R u96 Z771 96),Z3675,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨Z1465,Z4127,Z1465,Z1465⟩,(R u121 Z2100 121),Z2713⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u57 Z2926 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z992,Z3885,Z992,Z992⟩,Z1661,Z2304⟩,⟨⟨Z463,Z3335,Z463,Z463⟩,⟨(R u71 Z1155 71),(R Z3968 u51 51),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1821 u44 44),Z2427⟩,⟨⟨(R Z627 u69 69),Z3545,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u91 Z1365 91),Z4046,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u7 Z1971 7),Z2586⟩,⟨⟨Z814,Z3718,Z814,Z814⟩,⟨Z1500,Z4146,Z1500,Z1500⟩,Z2154,Z2758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2770,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z830 65),Z3737,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u96 Z1510 96),Z4152,(R u96 Z1510 96),(R u96 Z1510 96)⟩,Z2165⟩,⟨⟨(R u7 Z295 7),(R u121 Z2943 121),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,Z3898,Z1001,Z1001⟩,(R u65 Z1679 65),Z2317⟩,⟨⟨Z472,Z3352,Z472,Z472⟩,⟨(R (R Z1187 u32 32) u56 56),Z3975,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1826,Z2433⟩,⟨⟨(R u6 Z641 6),Z3563,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R u91 Z1374 91) u123 123),Z4053,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R u7 Z1978 7),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z2792 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z870,Z3783,Z870,Z870⟩,Z1549,Z2205⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3104 u122 122) u128 128),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1045,Z3918,Z1045,Z1045⟩,Z1716,Z2366⟩,⟨⟨Z522,Z3410,Z522,Z522⟩,⟨(R Z1237 u27 27),Z3995,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1860,Z2472⟩,⟨⟨(R u7 Z688 7),Z3603,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u91 Z1410 91),Z4085,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R Z2034 u56 56),Z2675⟩⟩,⟨⟨⟨Z141,(R u120 Z2839 120),Z141,Z141⟩,⟨Z898,Z3835,Z898,Z898⟩,Z1575,Z2257⟩,⟨⟨(R u65 Z396 65),Z3231,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1091 70),Z3936,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1745,Z2387⟩,⟨⟨Z565,Z3445,Z565,Z565⟩,⟨Z1280,Z4013,Z1280,Z1280⟩,(R Z1900 u69 69),(R Z2511 u51 51)⟩,⟨⟨(R u71 Z727 71),Z3645,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1434,Z4115,Z1434,Z1434⟩,(R u57 Z2072 57),(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z2895 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z972,Z3874,Z972,Z972⟩,(R (R u96 Z1637 96) u128 128),Z2273⟩,⟨⟨Z440,Z3317,Z440,Z440⟩,⟨(R u7 Z1129 7),Z3957,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1794,Z2413⟩,⟨⟨(R Z604 u5 5),Z3509,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1318 u122 122),Z4032,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1946 70),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u96 Z781 96),Z3697,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨(R Z1477 u125 125),Z4133,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u121 Z2109 121),(R Z2725 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2777 u56 56),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z837 65),Z3759,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1514,(R Z4157 u51 51),Z1514,Z1514⟩,(R Z2169 u122 122)⟩,⟨⟨(R u71 Z301 71),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1013,Z3902,Z1013,Z1013⟩,(R u65 Z1685 65),(R Z2326 u125 125)⟩,⟨⟨Z481,Z3375,Z481,Z481⟩,⟨(R u120 Z1196 120),Z3979,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1836,(R (R Z2456 u44 44) u46 46)⟩,⟨⟨(R u70 Z661 70),Z3569,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1391,(R Z4057 u51 51),Z1391,Z1391⟩,(R u71 Z1994 71),Z2626⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2797,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z876,Z3806,Z876,Z876⟩,(R u96 (R u91 Z1561 91) 96),(R Z2217 u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3180 u58 58) u61 61),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1056 u69 69),Z3922,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1722,Z2371⟩,⟨⟨Z532,Z3417,Z532,Z532⟩,⟨(R u121 Z1252 121),Z3999,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1875 u5 5),(R Z2482 u128 128)⟩,⟨⟨(R u7 Z697 7),Z3611,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u96 Z1414 96),Z4102,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R u120 Z2040 120),(R u120 Z2679 120)⟩⟩,⟨⟨⟨Z187,Z2844,Z187,Z187⟩,⟨Z925,Z3841,Z925,Z925⟩,(R u96 Z1615 96),Z2261⟩,⟨⟨(R u65 Z405 65),(R Z3236 u59 59),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1099 70),Z3940,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1769 u51 51),Z2392⟩,⟨⟨Z574,Z3471,Z574,Z574⟩,⟨(R Z1292 u58 58),Z4018,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1909 6),(R u121 Z2523 121)⟩,⟨⟨Z735,Z3654,Z735,Z735⟩,⟨(R Z1453 u61 61),Z4120,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u57 Z2080 57),Z2700⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u120 Z2904 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z976 u52 52),Z3878,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u1 Z1644 1),Z2289⟩,⟨⟨Z450,Z3321,Z450,Z450⟩,⟨(R u71 Z1142 71),Z3961,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1798,Z2418⟩,⟨⟨Z612,Z3517,Z612,Z612⟩,⟨(R u91 Z1349 91),Z4038,(R u91 Z1349 91),(R u91 Z1349 91)⟩,(R u70 Z1951 70),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u1 Z795 1),Z3707,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1481,Z4138,Z1481,Z1481⟩,(R (R (R Z2138 u44 44) u46 46) u58 58),Z2745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2783 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z849,Z3767,Z849,Z849⟩,⟨(R u96 Z1519 96),Z4165,(R u96 Z1519 96),(R u96 Z1519 96)⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u71 Z309 71),(R (R (R Z3077 u44 44) u52 52) u59 59),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1031,Z3906,Z1031,Z1031⟩,Z1696,Z2357⟩,⟨⟨Z504,Z3382,Z504,Z504⟩,⟨(R u120 (R u96 Z1204 96) 120),Z3983,(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,Z1846,(R Z2460 u44 44)⟩,⟨⟨(R u70 Z670 70),Z3586,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u96 (R u91 Z1402 91) 96),Z4062,(R u96 (R u91 Z1402 91) 96),(R u96 (R u91 Z1402 91) 96)⟩,(R u71 Z2002 71),Z2636⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2821,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z884,Z3817,Z884,Z884⟩,(R u96 (R u91 Z1565 91) 96),(R Z2222 u123 123)⟩,⟨⟨(R u1 Z370 1),Z3204,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1071 6),Z3926,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1730,Z2379⟩,⟨⟨(R Z550 u44 44),Z3427,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u121 Z1260 121),(R Z4003 u51 51),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1881,(R Z2486 u128 128)⟩,⟨⟨(R u7 Z704 7),Z3629,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u96 Z1418 96),Z4106,(R u96 Z1418 96),(R u96 Z1418 96)⟩,Z2048,Z2683⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2849,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z931,Z3860,Z931,Z931⟩,(R u96 Z1621 96),Z2265⟩,⟨⟨Z417,(R (R (R Z3259 u123 123) u125 125) u128 128),Z417,Z417⟩,⟨Z1105,Z3945,Z1105,Z1105⟩,Z1775,Z2396⟩,⟨⟨Z578,Z3479,Z578,Z578⟩,⟨Z1296,Z4023,Z1296,Z1296⟩,(R u6 Z1921 6),(R u121 Z2531 121)⟩,⟨⟨(R Z760 u32 32),Z3665,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1457,Z4124,Z1457,Z1457⟩,(R u121 Z2093 121),Z2706⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R u120 Z2909 120) u128 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z984,Z3882,Z984,Z984⟩,(R u1 Z1653 1),(R (R Z2301 u46 46) u61 61)⟩,⟨⟨Z457,Z3328,Z457,Z457⟩,⟨(R u71 Z1150 71),Z3965,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1806,Z2422⟩,⟨⟨Z619,Z3531,Z619,Z619⟩,⟨(R u91 Z1359 91),(R Z4042 u51 51),(R u91 Z1359 91),(R u91 Z1359 91)⟩,(R u7 Z1965 7),Z2577⟩,⟨⟨(R u1 Z804 1),Z3713,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1490,Z4142,Z1490,Z1490⟩,(R (R (R Z2143 u44 44) u46 46) u58 58),(R Z2751 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2787,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z860,Z3776,Z860,Z860⟩,Z1525,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u71 Z313 71),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1037,Z3912,Z1037,Z1037⟩,Z1705,Z2361⟩,⟨⟨(R u91 Z512 91),Z3388,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u57 Z1225 57),Z3991,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1850,Z2465⟩,⟨⟨(R u70 Z677 70),Z3596,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u96 (R u91 Z1406 91) 96),Z4081,(R u96 (R u91 Z1406 91) 96),(R u96 (R u91 Z1406 91) 96)⟩,Z2011,(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2835 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z894,Z3824,Z894,Z894⟩,(R u96 Z1570 96),Z2253⟩,⟨⟨(R u1 Z379 1),(R (R Z3208 u125 125) u128 128),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),Z3930,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1741,Z2383⟩,⟨⟨Z554,Z3437,Z554,Z554⟩,⟨Z1272,Z4009,Z1272,Z1272⟩,Z1889,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z720 71),Z3639,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1428,Z4111,Z1428,Z1428⟩,Z2059,Z2687⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u120 Z2888 120),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u91 Z939 91),Z3864,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u96 Z1630 96),Z2269⟩,⟨⟨Z431,Z3265,Z431,Z431⟩,⟨(R u7 Z1120 7),Z3951,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1783,Z2409⟩,⟨⟨Z596,Z3495,Z596,Z596⟩,⟨Z1307,Z4027,Z1307,Z1307⟩,(R u70 Z1938 70),Z2547⟩,⟨⟨Z772,Z3689,Z772,Z772⟩,⟨Z1466,Z4129,Z1466,Z1466⟩,(R u121 Z2102 121),Z2719⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u57 Z2927 57),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z995,Z3886,Z995,Z995⟩,(R u65 Z1670 65),Z2306⟩,⟨⟨Z466,Z3337,Z466,Z466⟩,⟨(R u71 Z1156 71),Z3969,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1822 u52 52),Z2429⟩,⟨⟨(R Z628 u69 69),Z3546,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R u91 Z1370 91) u123 123),Z4047,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,(R u7 Z1973 7),(R Z2588 u122 122)⟩,⟨⟨(R u65 Z821 65),Z3719,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1502 u32 32),(R Z4147 u51 51),(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2156,Z2759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457882 ok2457882)
