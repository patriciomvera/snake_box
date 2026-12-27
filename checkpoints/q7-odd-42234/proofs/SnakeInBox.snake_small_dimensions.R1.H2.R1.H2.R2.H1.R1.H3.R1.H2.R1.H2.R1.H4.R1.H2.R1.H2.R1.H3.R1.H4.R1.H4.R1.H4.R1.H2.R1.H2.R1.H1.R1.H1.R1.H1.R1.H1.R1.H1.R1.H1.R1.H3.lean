import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2437587 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 8892402629997261095088) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 1884262) (lf 1384489) (lf 1384489)) (lf 105015911309471) (lf 53332690034767)) (node (node (lf 99516339658901) (lf 3260685) (lf 99516339658901) (lf 99516339658901)) (lf 3288719399) (lf 125908377215173) (lf 130307766132901)) (node (node (lf 981886983952621714) (lf 3342667) (lf 981886983952621714) (lf 981886983952621714)) (lf 252230719546621972) (lf 6241755211) (lf 61030211084363)) (node (node (lf 1335331) (lf 123157382692916) (lf 1335331) (lf 1335331)) (lf 33539064487963) (lf 1745043) (lf 62129856929871))) (node (node (node (lf 13423149193) (lf 17181941996) (lf 13423149193) (lf 13423149193)) (node (lf 128104447402121) (lf 138553498501216) (lf 128104447402121) (lf 128104447402121)) (lf 292768064666533920) (lf 1144037465621479630)) (node (node (lf 100615985488019) (lf 3162395) (lf 100615985488019) (lf 100615985488019)) (lf 12819226791) (lf 127007486189767) (lf 495453140528185382)) (node (node (lf 1302559) (lf 3195245) (lf 1302559) (lf 1302559)) (lf 105015777091751) (lf 5436465227) (lf 130857723322538)) (node (node (lf 55528894275619) (lf 128655075131446) (lf 55528894275619) (lf 55528894275619)) (lf 35738222026805) (lf 1777753) (lf 110621361574202983892762670))) (node (node (node (lf 13825851550) (lf 140203706269886) (lf 13825851550) (lf 13825851550)) (node (lf 10994736874783114616866) (lf 139654889193596) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 4765294659) (lf 123710025179297)) (node (node (lf 101715631349911) (lf 3195179) (lf 101715631349911) (lf 101715631349911)) (lf 132503030849709) (lf 128106595147973) (lf 62129454243913)) (node (node (lf 12819095707) (lf 116558433779736) (lf 12819095707) (lf 12819095707)) (lf 3825655849) (lf 16040714443) (lf 62129722662957)) (node (node (lf 125906229502117) (lf 109964048269376) (lf 125906229502117) (lf 125906229502117)) (lf 95507501207548606221221916) (lf 123159866671256) (lf 140203773452463))) (node (node (node (lf 29138736029715) (lf 3162371) (lf 29138736029715) (lf 29138736029715)) (lf 3288703013) (lf 55531042021443) (lf 6913024035)) (node (node (lf 50031738724379) (lf 3211583) (lf 50031738724379) (lf 50031738724379)) (lf 3959873587) (lf 58829979607107) (lf 132506789404901)) (node (node (lf 10625756950164884652056) (lf 1376296) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 106115288719529) (lf 114912858317001) (lf 139104396091621)) (node (node (lf 10847144912193109418018) (lf 128656283091016) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 69823216705567) (lf 53332555816989) (lf 141303419363565)))) (node (node (node (node (lf 1335443) (lf 811059) (lf 1335443) (lf 1335443)) (node (lf 2066251531580122365960) (lf 2080894) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 140200551833775) (lf 69825498701855)) (node (node (lf 954848893111279762) (lf 3211535) (lf 954848893111279762) (lf 954848893111279762)) (lf 4228243499) (lf 1026937276964839618) (lf 129757943210148)) (node (node (lf 4093878299) (lf 3342673) (lf 4093878299) (lf 4093878299)) (lf 12349513892) (lf 7315529805) (lf 61030076801067)) (node (node (lf 6644080675) (lf 131953475846196) (lf 6644080675) (lf 6644080675)) (lf 2287666513556575436826) (lf 1744981) (lf 62129856897071))) (node (node (node (lf 147339658756124) (lf 8523726942) (lf 147339658756124) (lf 147339658756124)) (node (lf 128105521225897) (lf 131956697071716) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744825) (lf 1144036915530023070)) (node (node (lf 1253401) (lf 3178785) (lf 1253401) (lf 1253401)) (lf 1450033) (lf 126457663250626) (lf 131407143297191)) (node (node (lf 6375612447) (lf 3285391) (lf 6375612447) (lf 6375612447)) (lf 104465954168998) (lf 5302214727) (lf 1941613)) (node (node (lf 55528894341157) (lf 105565599039546) (lf 55528894341157) (lf 55528894341157)) (lf 33539064504365) (lf 5973385289) (lf 132507192090799))) (node (node (node (lf 3422724115) (lf 141304358904033) (lf 3422724115) (lf 3422724115)) (lf 102816082649251) (lf 6644359235) (lf 1153045214564909264)) (node (node (lf 101715631349909) (lf 3178801) (lf 101715631349909) (lf 101715631349909)) (lf 106114751766697) (lf 128107668906181) (lf 57731273269289)) (node (node (lf 14966841503) (lf 125354526933016) (lf 14966841503) (lf 14966841503)) (lf 4362543157) (lf 8781650092566125297862) (lf 68726792429613)) (node (node (lf 1026919682631073957) (lf 123158187999296) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 35738356244527) (lf 52233044189211) (lf 9372026984762365821102))) (node (node (node (lf 29139004497941) (lf 3227907) (lf 29139004497941) (lf 29139004497941)) (lf 7315234853) (lf 55531042086981) (lf 1876069)) (node (node (lf 10404368998033204142098) (lf 3178821) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3959840787) (lf 129206509478091) (lf 132506789404841)) (node (node (lf 106113677910169) (lf 126455112319016) (lf 106113677910169) (lf 106113677910169)) (lf 106115288703129) (lf 132505178595529) (lf 139104396091565)) (node (node (lf 100617059377319) (lf 1736788) (lf 100617059377319) (lf 100617059377319)) (lf 96114251527134608856825886) (lf 68725718605901) (lf 132507192074417)))) (node (node (node (node (lf 1122313) (lf 8389492828) (lf 1122313) (lf 1122313)) (node (lf 3837174995301750308872) (lf 128657491050586) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 9371810785588483047582) (lf 12913288357382577569822)) (node (node (lf 30238247673875) (lf 3326223) (lf 30238247673875) (lf 30238247673875)) (lf 7449600047) (lf 56630151028807) (lf 1892455)) (node (node (lf 6241394717) (lf 3162463) (lf 6241394717) (lf 6241394717)) (lf 101167217803412) (lf 14027432139) (lf 495455339819909162)) (node (node (lf 6644129827) (lf 105565330604086) (lf 6644129827) (lf 6644129827)) (lf 270248416591036442) (lf 50583441154068) (lf 61030076833871))) (node (node (node (lf 13691617436) (lf 69826371108926) (lf 13691617436) (lf 13691617436)) (node (lf 8560118005452542083208) (lf 131956831289446) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115288670369) (lf 53332690018385)) (node (node (lf 2066179465188917542920) (lf 3195173) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 35737416605737) (lf 44535120453641) (lf 127558852591782)) (node (node (lf 4228112407) (lf 3187075) (lf 4228112407) (lf 4228112407)) (lf 1515577) (lf 7449731143) (lf 62129722712109)) (node (node (lf 99517145063587) (lf 119859250413626) (lf 99517145063587) (lf 99517145063587)) (lf 68723570860061) (lf 53332287234073) (lf 140203907735759))) (node (node (node (lf 225194276496244755) (lf 141304224686273) (lf 225194276496244755) (lf 225194276496244755)) (lf 837765199746654370) (lf 1614019) (lf 9445746397715736690848)) (node (node (lf 119309428072601) (lf 3195187) (lf 119309428072601) (lf 119309428072601)) (lf 864788446912544936) (lf 7969930299079227113608) (lf 7047258185)) (node (node (lf 35736342749209) (lf 138548666662936) (lf 35736342749209) (lf 35736342749209)) (lf 35737953443865) (lf 62128917192783) (lf 139104396091627)) (node (node (lf 30239724216359) (lf 131954281152576) (lf 30239724216359) (lf 30239724216359)) (lf 35738356211743) (lf 50583642390554) (lf 62129856946257))) (node (node (node (lf 10182836931263069331474) (lf 3350935) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 11611234469) (lf 112713432342723) (lf 59930430971973)) (node (node (lf 102814874558611) (lf 3342661) (lf 102814874558611) (lf 102814874558611)) (lf 33538661834789) (lf 129206509461699) (lf 128108474212521)) (node (node (lf 123705863938201) (lf 139649252048936) (lf 123705863938201) (lf 123705863938201)) (lf 833265998702641304) (lf 132506252353741) (lf 9298240007368016167084)) (node (node (lf 127005338427555) (lf 126458065109076) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405471) (lf 53332555767837) (lf 132507057856689)))) (node (node (node (node (lf 145140367032329) (lf 68726725247036) (lf 145140367032329) (lf 145140367032329)) (node (lf 128104447402149) (lf 125359358771296) (lf 128104447402149) (lf 128104447402149)) (lf 35738356260897) (lf 140202833862863)) (node (node (lf 1252030385236402194) (lf 3162391) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 16040468655) (lf 1468229558850879559) (lf 61029808136231)) (node (node (lf 10805813403) (lf 3342687) (lf 10805813403) (lf 10805813403)) (lf 279253966913945638) (lf 15906513101) (lf 131407546245291)) (node (node (lf 93469629776035) (lf 119858981978166) (lf 93469629776035) (lf 93469629776035)) (lf 12752216218) (lf 14564368581) (lf 69826438291535))) (node (node (node (lf 148439304618014) (lf 140754603065566) (lf 148439304618014) (lf 148439304618014)) (node (lf 58827831877675) (lf 138554169589866) (lf 58827831877675) (lf 58827831877675)) (lf 1153027620231053472) (lf 436900847076114464)) (node (node (lf 3246879176145877762056) (lf 3211559) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 11215908654132681343016) (lf 3837319128084159971336) (lf 7047274597)) (node (node (lf 10805829783) (lf 100065759117336) (lf 10805829783) (lf 10805829783)) (lf 35737953558569) (lf 14966989007) (lf 68726792478797)) (node (node (lf 125906229436579) (lf 128655343566906) (lf 125906229436579) (lf 125906229436579)) (lf 68723839311917) (lf 123709622493337) (lf 131407411994799))) (node (node (node (lf 10403111059) (lf 1157564759124345024) (lf 10403111059) (lf 10403111059)) (lf 3288703019) (lf 1613893) (lf 6778806339)) (node (node (lf 7969822186296669536392) (lf 3178813) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3691421747) (lf 8560262142083443753096) (lf 7584161833)) (node (node (lf 53328528777241) (lf 102265856147496) (lf 53328528777241) (lf 53328528777241)) (lf 94298575369917379513745432) (lf 62128917192777) (lf 130307900350669)) (node (node (lf 56628540137507) (lf 1638472) (lf 56628540137507) (lf 56628540137507)) (lf 34638576148527) (lf 122060489179290) (lf 508967238280806448))) (node (node (node (lf 99516071190675) (lf 3293449) (lf 99516071190675) (lf 99516071190675)) (lf 15906218149) (lf 125907840311491) (lf 468429893160960036)) (node (node (lf 120409073901723) (lf 3342663) (lf 120409073901723) (lf 120409073901723)) (lf 33538930286613) (lf 1053955576194228418) (lf 1049465172316979368)) (node (node (lf 1008894837821505688) (lf 109963242962996) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 34638710399027) (lf 1080987069898670284) (lf 9298240007367613317292)) (node (node (lf 1035923583082487970) (lf 139652204838996) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 140200686117047) (lf 68725718556701) (lf 141303419314385))))) (node (node (node (node (node (lf 548883) (lf 9445818464107209818288) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 1917034) (lf 26940786663461) (lf 26940786663461)) (lf 140200551866551) (lf 69825498701915)) (node (node (lf 117108525703317) (lf 3293453) (lf 117108525703317) (lf 117108525703317)) (lf 4228259887) (lf 125908377247941) (lf 128108474179749)) (node (node (lf 1286173) (lf 3178833) (lf 1286173) (lf 1286173)) (lf 270245118056103956) (lf 7315497035) (lf 61030211084331)) (node (node (lf 2617548835) (lf 125356405981236) (lf 2617548835) (lf 2617548835)) (lf 33539064422427) (lf 1794243) (lf 62129856929839))) (node (node (node (lf 368669) (lf 2072812) (lf 368669) (lf 368669)) (node (lf 128104984289445) (lf 139653010145376) (lf 128104984289445) (lf 128104984289445)) (lf 292768064398032928) (lf 1008928926708908190)) (node (node (lf 86871620378770) (lf 3195163) (lf 86871620378770) (lf 86871620378770)) (lf 16040452263) (lf 127007486173379) (lf 495452590436827174)) (node (node (lf 2214846491) (lf 3309933) (lf 2214846491) (lf 2214846491)) (lf 101717107859607) (lf 5436465223) (lf 1071986469458493610)) (node (node (lf 29140078370853) (lf 131953610063926) (lf 29140078370853) (lf 29140078370853)) (lf 35738222026797) (lf 53332287332425) (lf 132507192090855))) (node (node (node (lf 1204243) (lf 141304359002353) (lf 1204243) (lf 1204243)) (lf 102815948431523) (lf 5033730115) (lf 123710025113761)) (node (node (lf 119307817394327) (lf 3244331) (lf 119307817394327) (lf 119307817394327)) (lf 106114751783081) (lf 128107668906183) (lf 62129454243881)) (node (node (lf 14966579355) (lf 1245208) (lf 14966579355) (lf 14966579355)) (lf 3825655833) (lf 14966972615) (lf 68727060930637)) (node (node (lf 810742502202319010) (lf 116561118134336) (lf 810742502202319010) (lf 810742502202319010)) (lf 95509714830349899919622172) (lf 119311240331416) (lf 9372026984762366017742))) (node (node (node (lf 46730922074131) (lf 3187075) (lf 46730922074131) (lf 46730922074131)) (lf 4094042157) (lf 46734412161093) (lf 7181459523)) (node (node (lf 50031738740763) (lf 3277119) (lf 50031738740763) (lf 50031738740763)) (lf 3691405347) (lf 12175256455500821782594) (lf 128108608659657)) (node (node (lf 10625756967207516225564) (lf 119858042454056) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 106115288719513) (lf 123709085573325) (lf 132507057823949)) (node (node (lf 96218610196643) (lf 131954818023496) (lf 96218610196643) (lf 96218610196643)) (lf 69823216672815) (lf 51133398294605) (lf 132507192107185)))) (node (node (node (node (lf 1597587) (lf 802866) (lf 1597587) (lf 1597587)) (node (lf 3837174995301750325284) (lf 123159932829786) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 140200551833759) (lf 69825364451407)) (node (node (lf 954862087250813074) (lf 3244303) (lf 954862087250813074) (lf 954862087250813074)) (lf 7449468971) (lf 1026937276964864197) (lf 127558718357668)) (node (node (lf 6241361947) (lf 3195229) (lf 6241361947) (lf 6241361947)) (lf 12349513876) (lf 6241755205) (lf 58830516477995)) (node (node (lf 2886000675) (lf 138550545711156) (lf 2886000675) (lf 2886000675)) (lf 279256166205636650) (lf 51133264076869) (lf 69826572574799))) (node (node (node (lf 1417373) (lf 8523726910) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 138553766936676) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691323553) (lf 1843297)) (node (node (lf 18143619768329) (lf 3211553) (lf 18143619768329) (lf 18143619768329)) (lf 35737416622121) (lf 1646665) (lf 130857454854342)) (node (node (lf 2080595991) (lf 3309935) (lf 2080595991) (lf 2080595991)) (lf 104465954168982) (lf 6375989323) (lf 62129722712165)) (node (node (lf 10773132750418941878306) (lf 109963645616186) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 33539064504349) (lf 48933972287513) (lf 140203907735783))) (node (node (node (lf 1812127763) (lf 141304358904001) (lf 1812127763) (lf 1812127763)) (lf 129204361715875) (lf 441393450110713923) (lf 1013431976446263456)) (node (node (lf 119307817394325) (lf 3211569) (lf 119307817394325) (lf 119307817394325)) (lf 132503030833321) (lf 128106595131529) (lf 7584161893)) (node (node (lf 8191210140627843104918) (lf 126454038577176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 31339638497305) (lf 1712209) (lf 110016382146554406048989228)) (node (node (lf 1368103) (lf 125357211287616) (lf 1368103) (lf 1368103)) (lf 35738356244511) (lf 51683221266506) (lf 9372026984762097385646))) (node (node (node (lf 46731190542357) (lf 3260675) (lf 46731190542357) (lf 46731190542357)) (lf 7315365933) (lf 11953868503918762827842) (lf 59930162520133)) (node (node (lf 87421711769747) (lf 3195205) (lf 87421711769747) (lf 87421711769747)) (lf 92484965266054652776169490) (lf 129206375243971) (lf 128108608430249)) (node (node (lf 123705863954585) (lf 128654135607336) (lf 123705863954585) (lf 123705863954585)) (lf 101716973658265) (lf 132506252353743) (lf 139104127590605)) (node (node (lf 127005338443943) (lf 119860995244116) (lf 127005338443943) (lf 127005338443943)) (lf 96114251522628260181950494) (lf 68725718605853) (lf 132507191877809)))) (node (node (node (node (lf 40134926082057) (lf 8389492796) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824421) (lf 131956025983066) (lf 97318121824421) (lf 97318121824421)) (lf 9371806279240076607646) (lf 123710025195727)) (node (node (lf 30238650343447) (lf 3178773) (lf 30238650343447) (lf 30238650343447)) (lf 11879702699) (lf 56630151012419) (lf 61029942616103)) (node (node (lf 4093878293) (lf 3211615) (lf 4093878293) (lf 4093878293)) (lf 1499191) (lf 13758980293) (lf 486447590205374506)) (node (node (lf 11208532131) (lf 109963377180726) (lf 11208532131) (lf 11208532131)) (lf 279255615845777434) (lf 48384216432660) (lf 61030076833839))) (node (node (node (lf 385055) (lf 141304358887647) (lf 385055) (lf 385055)) (node (lf 8560118009301034123400) (lf 138553901154406) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 869299194036617376) (lf 53332689952801)) (node (node (lf 3246879176145877778452) (lf 3227941) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 62125695672361) (lf 44535120437257) (lf 130857387475110)) (node (node (lf 6375596055) (lf 3219847) (lf 6375596055) (lf 6375596055)) (lf 35737953558581) (lf 7449862223) (lf 68726792478821)) (node (node (lf 125905424130211) (lf 123157785346106) (lf 125905424130211) (lf 125905424130211)) (lf 35738221977645) (lf 6510288921) (lf 140203907735727))) (node (node (node (lf 10134659219) (lf 141304224555201) (lf 10134659219) (lf 10134659219)) (lf 1053937981860438178) (lf 13624729795) (lf 1153045214162190496)) (node (node (lf 6789122479188201341064) (lf 3227955) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1080961229026328744) (lf 8560226109437932765320) (lf 7047258153)) (node (node (lf 53328528793625) (lf 139648178307096) (lf 53328528793625) (lf 53328528793625)) (lf 4362543145) (lf 53331750395977) (lf 132507057873101)) (node (node (lf 56628003282983) (lf 138551351017536) (lf 56628003282983) (lf 56628003282983)) (lf 69823350956087) (lf 51683154018330) (lf 62129856946225))) (node (node (node (lf 10182981046451145187346) (lf 3178761) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 15906218155) (lf 117111478853827) (lf 59930162274341)) (node (node (lf 120409073885339) (lf 3162439) (lf 120409073885339) (lf 120409073885339)) (lf 33538661834773) (lf 129207314800843) (lf 132506789159081)) (node (node (lf 123708011454621) (lf 100067638165556) (lf 123708011454621) (lf 123708011454621)) (lf 864792845495894168) (lf 132506252353737) (lf 8855504637150434525356)) (node (node (lf 127005875298467) (lf 128657088397396) (lf 127005875298467) (lf 127005875298467)) (lf 140200686117051) (lf 68725987057741) (lf 141303419347153)))) (node (node (node (node (lf 110512261243017) (lf 17181941996) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222823) (lf 126458870415456) (lf 101716705222823) (lf 101716705222823)) (lf 35738356162593) (lf 140202833862815)) (node (node (lf 87421443301523) (lf 3211543) (lf 87421443301523) (lf 87421443301523)) (lf 11745452199) (lf 1468229558850871362) (lf 495453140528414790)) (node (node (lf 10537361557) (lf 3309923) (lf 10537361557) (lf 10537361557)) (lf 279253966913945622) (lf 15906480325) (lf 130307900137643)) (node (node (lf 1351717) (lf 123157516910646) (lf 1351717) (lf 1351717)) (lf 104466155389082) (lf 14564368533) (lf 69826438291503))) (node (node (node (lf 1433759) (lf 140754603065534) (lf 1433759) (lf 1433759)) (node (lf 58827831894059) (lf 139653681234026) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933327044768) (lf 436900846807679008)) (node (node (lf 88520954929301) (lf 3227943) (lf 88520954929301) (lf 88520954929301)) (lf 11216124826914795126824) (lf 3837319128084159954952) (lf 57731273498697)) (node (node (lf 12819112095) (lf 102264782405656) (lf 12819112095) (lf 12819112095)) (lf 35737953558553) (lf 16040730831) (lf 68726792478765)) (node (node (lf 99517413531813) (lf 131953878499386) (lf 99517413531813) (lf 99517413531813)) (lf 68723839311901) (lf 119311307448473) (lf 140203773485263))) (node (node (node (lf 1237139) (lf 1157564759124213952) (lf 1237139) (lf 1237139)) (lf 3020251173) (lf 46734143692867) (lf 6778806307)) (node (node (lf 7969822190145161576584) (lf 3195197) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3959857203) (lf 1663051) (lf 62129453998121)) (node (node (lf 53330676293661) (lf 105564391079976) (lf 53330676293661) (lf 53330676293661)) (lf 106115288719541) (lf 12396644407632502292552) (lf 130307900350637)) (node (node (lf 56628540203047) (lf 123158724870216) (lf 56628540203047) (lf 56628540203047)) (lf 34638576148511) (lf 53332555817045) (lf 508967238012370992))) (node (node (node (lf 117108257235091) (lf 3178765) (lf 117108257235091) (lf 117108257235091)) (lf 1062946280693907620) (lf 125908377182403) (lf 486444291670442020)) (node (node (lf 120409073868947) (lf 3162443) (lf 120409073868947) (lf 120409073868947)) (lf 33538661720085) (lf 1053962173398212802) (lf 1080992019110232232)) (node (node (lf 1008911880453079196) (lf 116560312827956) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 34638710399019) (lf 1080987069898653896) (lf 1957999)) (node (node (lf 1035927981128999074) (lf 1785946) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 140200686117039) (lf 105180088500219139439820828) (lf 132506789224625))))) (node (node (node (node (node (lf 548899) (lf 9445818464106941382832) (lf 548899) (lf 548899)) (node (lf 26940786663433) (lf 1966192) (lf 26940786663433) (lf 26940786663433)) (lf 140200551866543) (lf 53332690034719)) (node (node (lf 117110136316053) (lf 3326221) (lf 117110136316053) (lf 117110136316053)) (lf 7449485359) (lf 954875284611965122) (lf 130307497435301)) (node (node (lf 2214830107) (lf 3211601) (lf 2214830107) (lf 2214830107)) (lf 270246767524872212) (lf 5436448837) (lf 59930565173323)) (node (node (lf 2885984291) (lf 126455917625396) (lf 2885984291) (lf 2885984291)) (lf 34638576115755) (lf 1794195) (lf 69826572574823))) (node (node (node (lf 630813) (lf 2089087) (lf 630813) (lf 630813)) (node (lf 128105521160357) (lf 126459138850916) (lf 128105521160357) (lf 128105521160357)) (lf 292766964886405152) (lf 1144037465621479582)) (node (node (lf 100065759912082) (lf 3244315) (lf 100065759912082) (lf 100065759912082)) (lf 16040583343) (lf 113263121064130) (lf 131407277777063)) (node (node (lf 2214846487) (lf 3342701) (lf 2214846487) (lf 2214846487)) (lf 105015642742935) (lf 6376005711) (lf 129758144315562)) (node (node (lf 55528357437477) (lf 138550679928886) (lf 55528357437477) (lf 55528357437477)) (lf 35738222026781) (lf 6510288981) (lf 140203907735787))) (node (node (node (lf 1543675923) (lf 141304359002337) (lf 1543675923) (lf 1543675923)) (lf 129204227498147) (lf 6644342851) (lf 141302345441441)) (node (node (lf 101715094462601) (lf 3260715) (lf 101715094462601) (lf 101715094462601)) (lf 132503030849705) (lf 119311039013061) (lf 7047274569)) (node (node (lf 12819095703) (lf 119856968712216) (lf 12819095703) (lf 12819095703)) (lf 35737953542185) (lf 16040714439) (lf 68727060930605)) (node (node (lf 1026915284316102818) (lf 1572928) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1564735) (lf 1794139) (lf 9372026984762366017710))) (node (node (node (lf 46731190509587) (lf 3195139) (lf 46731190509587) (lf 46731190509587)) (lf 7315267629) (lf 55530505183301) (lf 7181459491)) (node (node (lf 50031738707987) (lf 3309887) (lf 50031738707987) (lf 50031738707987)) (lf 3691405331) (lf 12175328513094859710530) (lf 128108608659625)) (node (node (lf 106113677910173) (lf 123156577386536) (lf 106113677910173) (lf 106113677910173)) (lf 101717107875993) (lf 132505178595533) (lf 132507057823917)) (node (node (lf 100616656707747) (lf 138551887888456) (lf 100616656707747) (lf 100616656707747)) (lf 69823216672799) (lf 68725718605909) (lf 141303419363561)))) (node (node (node (node (lf 1597603) (lf 2072701) (lf 1597603) (lf 1597603)) (node (lf 3837174991453258285064) (lf 125358956118106) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 7084410014100092207262) (lf 69825364451359)) (node (node (lf 954862087519248530) (lf 3260687) (lf 954862087519248530) (lf 954862087519248530)) (lf 4228243495) (lf 1630279) (lf 129757741613220)) (node (node (lf 2214830101) (lf 3277149) (lf 2214830101) (lf 2214830101)) (lf 101167217803412) (lf 7315497029) (lf 495455339820105802)) (node (node (lf 3422871587) (lf 139650057355316) (lf 3422871587) (lf 3422871587)) (lf 279256166205636634) (lf 51132995510293) (lf 69826572574767))) (node (node (node (lf 1679517) (lf 8523595838) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 139653278580836) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744817) (lf 53332690051153)) (node (node (lf 18143619751945) (lf 3277089) (lf 18143619751945) (lf 18143619751945)) (lf 62125695688745) (lf 44535120453701) (lf 130857454854310)) (node (node (lf 4228112411) (lf 3342703) (lf 4228112411) (lf 4228112411)) (lf 101167352037526) (lf 7449731147) (lf 68727060930667)) (node (node (lf 10773348923201055662114) (lf 116560715481146) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 68723570860085) (lf 5973385241) (lf 132507192058063))) (node (node (node (lf 3422740499) (lf 141304358772929) (lf 3422740499) (lf 3422740499)) (lf 129205167055019) (lf 13356277955) (lf 1153045214564909216)) (node (node (lf 101715094446217) (lf 3309873) (lf 101715094446217) (lf 101715094446217)) (lf 132504104607917) (lf 128107668971721) (lf 62129454227529)) (node (node (lf 1318945) (lf 128653061865496) (lf 1318945) (lf 1318945)) (lf 3825639465) (lf 53331750412361) (lf 110016824881924623630434348)) (node (node (lf 30239321546787) (lf 126456722931776) (lf 30239321546787) (lf 30239321546787)) (lf 69823350956091) (lf 51683221266458) (lf 9372022478413690945710))) (node (node (node (lf 46732801155093) (lf 3293443) (lf 46732801155093) (lf 46732801155093)) (lf 3984766962290204688420) (lf 11953940561512800755778) (lf 59930162520101)) (node (node (lf 102815008792731) (lf 3227973) (lf 102815008792731) (lf 102815008792731)) (lf 1482805) (lf 129207314784459) (lf 132506789388489)) (node (node (lf 123708011454623) (lf 131952670539816) (lf 123708011454623) (lf 123708011454623)) (lf 106115288604825) (lf 123709085556937) (lf 139104127590573)) (node (node (lf 127005875314855) (lf 123159530176596) (lf 127005875314855) (lf 127005875314855)) (lf 106115691405495) (lf 53332555767885) (lf 141303419347177)))) (node (node (node (node (lf 145138219417609) (lf 8389361724) (lf 145138219417609) (lf 145138219417609)) (node (lf 101716168335525) (lf 138553095848026) (lf 101716168335525) (lf 101716168335525)) (lf 1581121) (lf 140202833862875)) (node (node (lf 30238650327059) (lf 3227925) (lf 30238650327059) (lf 30238650327059)) (lf 11879702695) (lf 1468216364308684866) (lf 61029808365607)) (node (node (lf 6241361941) (lf 3277151) (lf 6241361941) (lf 6241361941)) (lf 34638307680295) (lf 15906480331) (lf 495454789460115498)) (node (node (lf 11476967587) (lf 116560447045686) (lf 11476967587) (lf 11476967587)) (lf 105015911211163) (lf 50583239688212) (lf 69826438324303))) (node (node (node (lf 647199) (lf 141304358887615) (lf 647199) (lf 647199)) (node (lf 8560118009301034107016) (lf 139653412798566) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1153027620231119024) (lf 436900847076180048)) (node (node (lf 3246879172297385738248) (lf 3309861) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 62126769446957) (lf 3837319128084159971396) (lf 1908841)) (node (node (lf 6375858207) (lf 92369177608216) (lf 6375858207) (lf 6375858207)) (lf 31339772813337) (lf 14027448523) (lf 59930565189709)) (node (node (lf 99517413499043) (lf 125356808634426) (lf 99517413499043) (lf 99517413499043)) (lf 35738221977629) (lf 5973286937) (lf 140203773485287))) (node (node (node (lf 10403094675) (lf 141303419248833) (lf 10403094675) (lf 10403094675)) (lf 1053944579064430763) (lf 1630403) (lf 6913040483)) (node (node (lf 7969714099905612644488) (lf 3178809) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1080969475564880044) (lf 8560262138234951729288) (lf 57731139051561)) (node (node (lf 53330676293663) (lf 98967321215016) (lf 53330676293663) (lf 53330676293663)) (lf 4362543129) (lf 62127843418185) (lf 132507057873069)) (node (node (lf 56628540153895) (lf 139650862661696) (lf 56628540153895) (lf 56628540153895)) (lf 69823350956079) (lf 14967070875) (lf 508967238281003088))) (node (node (node (lf 10182981059645553156114) (lf 3211529) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 11879686309) (lf 125907571876035) (lf 486445941139456068)) (node (node (lf 102815008776339) (lf 3211591) (lf 102815008776339) (lf 102815008776339)) (lf 29140480991253) (lf 129207314768067) (lf 1080992019110461640)) (node (node (lf 123708011454617) (lf 102266661453876) (lf 123708011454617) (lf 123708011454617)) (lf 864792845361676440) (lf 1008921229322191048) (lf 9298240007368015970476)) (node (node (lf 127005875364007) (lf 131955623329876) (lf 127005875364007) (lf 127005875364007)) (lf 106115691372719) (lf 68725987057693) (lf 141303419347121)))) (node (node (node (node (lf 11275534473) (lf 17181941996) (lf 11275534473) (lf 11275534473)) (node (lf 128104984289447) (lf 128657893703776) (lf 128104984289447) (lf 128104984289447)) (lf 35738221944865) (lf 140202699612367)) (node (node (lf 100615582834835) (lf 3227927) (lf 100615582834835) (lf 100615582834835)) (lf 12819226795) (lf 113812943986883) (lf 495453140528414758)) (node (node (lf 10805813397) (lf 3342697) (lf 10805813397) (lf 10805813397)) (lf 252231819058266134) (lf 1062963875027697860) (lf 131407411765419)) (node (node (lf 29139809902627) (lf 125356540198966) (lf 29139809902627) (lf 29139809902627)) (lf 12550750362) (lf 14295802005) (lf 110620845065368920025317422))) (node (node (node (lf 1695903) (lf 140754602934462) (lf 1695903) (lf 1695903)) (node (lf 58827831861283) (lf 138554572243056) (lf 58827831861283) (lf 58827831861283)) (lf 1153027619828400288) (lf 436899747296051232)) (node (node (lf 101715094462613) (lf 3309863) (lf 101715094462613) (lf 101715094462613)) (lf 11216124835161333678124) (lf 114912455614661) (lf 57731273498665)) (node (node (lf 14966595743) (lf 105563317338136) (lf 14966595743) (lf 14966595743)) (lf 4362543159) (lf 13893198023) (lf 68727060930661)) (node (node (lf 125905692598437) (lf 138550948364346) (lf 125905692598437) (lf 125905692598437)) (lf 68723570810925) (lf 123709622395033) (lf 140203773485231))) (node (node (node (lf 1269907) (lf 1157564758318907584) (lf 1269907) (lf 1269907)) (lf 4094009387) (lf 55530236715075) (lf 7181492323)) (node (node (lf 7969822190145161560200) (lf 3277117) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3557187619) (lf 58829979623499) (lf 7047028777)) (node (node (lf 53330676293657) (lf 109962437656616) (lf 53330676293657) (lf 53330676293657)) (lf 101717107974313) (lf 12396716465226540220488) (lf 139104127639757)) (node (node (lf 10846928735012546469922) (lf 125357748158536) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 69823216705591) (lf 53332555817037) (lf 508966138500743216))) (node (node (node (lf 99516339626131) (lf 3195149) (lf 99516339626131) (lf 99516339626131)) (lf 1433647) (lf 117111747322053) (lf 486445941139210276)) (node (node (lf 837756402579759250) (lf 3195211) (lf 837756402579759250) (lf 837756402579759250)) (lf 270246767524986916) (lf 1679437) (lf 1080992018976014504)) (node (node (lf 1008911880453079192) (lf 1474612) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 34638710399003) (lf 1794261) (lf 62129856929895)) (node (node (lf 1035927981531660455) (lf 1835104) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 140200686117023) (lf 105181121531399715324264476) (lf 9445818464107210014928))))) (node (node (node (node (node (lf 141841429446674) (lf 9445818463007429755056) (lf 141841429446674) (lf 141841429446674)) (node (lf 57727649128487) (lf 2064508) (lf 57727649128487) (lf 57727649128487)) (lf 140200551866527) (lf 69825498701903)) (node (node (lf 117110136348821) (lf 3162383) (lf 117110136348821) (lf 117110136348821)) (lf 3154468903) (lf 1026937276696404162) (lf 129757943210180)) (node (node (lf 1946378261) (lf 3244369) (lf 1946378261) (lf 1946378261)) (lf 101716973625493) (lf 6241787981) (lf 59930565173291)) (node (node (lf 3422855203) (lf 128654940913716) (lf 3422855203) (lf 3422855203)) (lf 32439015923739) (lf 119860996096146) (lf 62129856897103))) (node (node (node (lf 630829) (lf 69826438225983) (lf 630829) (lf 630829)) (node (lf 128104447385737) (lf 128658162139236) (lf 128104447385737) (lf 128104447385737)) (lf 106115691389105) (lf 1144037465621381278)) (node (node (lf 100066162565266) (lf 3277083) (lf 100066162565266) (lf 100066162565266)) (lf 8781505959783715651750) (lf 126457260597442) (lf 128108608413863)) (node (node (lf 4228128799) (lf 3162479) (lf 4228128799) (lf 4228128799)) (lf 855785096552431766) (lf 7449747535) (lf 130857655943338)) (node (node (lf 55528894308389) (lf 139650191573046) (lf 55528894308389) (lf 55528894308389)) (lf 68723839311931) (lf 53332287332377) (lf 132507192090831))) (node (node (node (lf 1812111379) (lf 141304359002305) (lf 1812111379) (lf 1812111379)) (lf 129205167038635) (lf 5033746499) (lf 141302345375905)) (node (node (lf 119309428007063) (lf 3309867) (lf 119309428007063) (lf 119309428007063)) (lf 132504104607919) (lf 128107132035269) (lf 7047274537)) (node (node (lf 14966579351) (lf 123155503644696) (lf 14966579351) (lf 14966579351)) (lf 35737953542169) (lf 16040845519) (lf 68726792429645)) (node (node (lf 1026919682631049378) (lf 119859653066816) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 35738356244535) (lf 52233044189259) (lf 8855513644349823500462))) (node (node (node (lf 46732801122323) (lf 3219847) (lf 46732801122323) (lf 46732801122323)) (lf 4094009381) (lf 55531042054213) (lf 106993846205060452603936802)) (node (node (lf 10404224882845128286226) (lf 3350935) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3959840803) (lf 120410416455883) (lf 132506789404873)) (node (node (lf 123705863954589) (lf 125355600674856) (lf 123705863954589) (lf 123705863954589)) (lf 106115288703145) (lf 123709085573321) (lf 139104396091597)) (node (node (lf 127004935774371) (lf 139651399532616) (lf 127004935774371) (lf 127004935774371)) (lf 96111964126363120197550110) (lf 51133398294557) (lf 132507192074449)))) (node (node (node (node (lf 13020446866) (lf 68726792364093) (lf 13020446866) (lf 13020446866)) (node (lf 3837174995301750325256) (lf 126458467762266) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 9371810785588751483038) (lf 12913153249393756454942)) (node (node (lf 1237015) (lf 3293455) (lf 1237015) (lf 1237015)) (lf 7449468967) (lf 56629748359235) (lf 1062977070777794724)) (node (node (lf 4093911069) (lf 3342685) (lf 4093911069) (lf 4093911069)) (lf 12148048020) (lf 7315628109) (lf 495455339820105770)) (node (node (lf 6644097059) (lf 102266795671606) (lf 6644097059) (lf 6644097059)) (lf 279256166205571098) (lf 50583441154116) (lf 69826438324327))) (node (node (node (lf 1679533) (lf 69826371108926) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 128658296356966) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744801) (lf 53332690051105)) (node (node (lf 48930482233365) (lf 3178789) (lf 48930482233365) (lf 48930482233365)) (lf 62126769446959) (lf 48933703852103) (lf 1071984270166769830)) (node (node (lf 6375596059) (lf 3252619) (lf 6375596059) (lf 6375596059)) (lf 104465886920854) (lf 6375989319) (lf 62129722712141)) (node (node (lf 95119098552483) (lf 1523770) (lf 95119098552483) (lf 95119098552483)) (lf 68723570860077) (lf 6510288969) (lf 132507192058031))) (node (node (node (lf 3422773267) (lf 141304224686305) (lf 3422773267) (lf 3422773267)) (lf 129205167022243) (lf 13624713411) (lf 1153045214564843680)) (node (node (lf 119309428007061) (lf 3162419) (lf 119309428007061) (lf 119309428007061)) (lf 132504104607913) (lf 8560262142083443769540) (lf 62129454227497)) (node (node (lf 35736342749213) (lf 131951596797976) (lf 35736342749213) (lf 35736342749213)) (lf 3825639449) (lf 62127843434569) (lf 132507057873125)) (node (node (lf 56627600613411) (lf 128655746220096) (lf 56627600613411) (lf 56627600613411)) (lf 35738356211759) (lf 423388948615217178) (lf 1974385))) (node (node (node (lf 46732801187861) (lf 3326211) (lf 46732801187861) (lf 46732801187861)) (lf 11879686315) (lf 11953940565911115702338) (lf 55531981545509)) (node (node (lf 120407194837147) (lf 3293509) (lf 120407194837147) (lf 120407194837147)) (lf 31339638579221) (lf 120410416439491) (lf 132506789388457)) (node (node (lf 106113677893785) (lf 138549740404776) (lf 106113677893785) (lf 106113677893785)) (lf 864792845495992488) (lf 132505178579145) (lf 9298240007368016167116)) (node (node (lf 100617059360931) (lf 125358553464916) (lf 100617059360931) (lf 100617059360931)) (lf 106115691405487) (lf 68725987057749) (lf 132507057856721)))) (node (node (node (node (lf 145140366901257) (lf 68726725247036) (lf 145140366901257) (lf 145140366901257)) (node (lf 92919941079177) (lf 139652607492186) (lf 92919941079177) (lf 92919941079177)) (lf 35738356260913) (lf 123710025195679)) (node (node (lf 1252017190694215698) (lf 3277077) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 12819243183) (lf 12027736546106405347394) (lf 56631493189671)) (node (node (lf 6241624093) (lf 3318163) (lf 6241624093) (lf 6241624093)) (lf 34638307581975) (lf 14027432133) (lf 131407546245323)) (node (node (lf 11476983971) (lf 1490998) (lf 11476983971) (lf 11476983971)) (lf 12752216234) (lf 414379549934518292) (lf 69826438324271))) (node (node (node (lf 647215) (lf 141304358756543) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 131957099724906) (lf 1400875) (lf 1400875)) (lf 1153027620231119008) (lf 436900847076180000)) (node (node (lf 3246879176145877778440) (lf 3162407) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 62126769446953) (lf 3837319124235667931144) (lf 62129454243941)) (node (node (lf 10805829787) (lf 98966247473176) (lf 10805829787) (lf 10805829787)) (lf 3825655861) (lf 14027448519) (lf 59930565189677)) (node (node (lf 125905692565667) (lf 126456320278586) (lf 125905692565667) (lf 125905692565667)) (lf 68723839311925) (lf 123709622493385) (lf 131407411994831))) (node (node (node (lf 1220755) (lf 1157564759124345056) (lf 1220755) (lf 1220755)) (lf 1417261) (lf 1663171) (lf 7181475939)) (node (node (lf 7969822190145161576596) (lf 3309881) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1080969475564880040) (lf 8560262142083443769480) (lf 7584161865)) (node (node (lf 35736342732825) (lf 100066832859176) (lf 35736342732825) (lf 35736342732825)) (lf 3825541145) (lf 62128917192781) (lf 139104127639781)) (node (node (lf 56628003266595) (lf 116561655005256) (lf 56628003266595) (lf 56628003266595)) (lf 69823350956063) (lf 14698504347) (lf 508967238281003056))) (node (node (node (lf 86321931657363) (lf 3227913) (lf 86321931657363) (lf 86321931657363)) (lf 15906250925) (lf 117111747289283) (lf 486445941139456036)) (node (node (lf 120407194820755) (lf 3227975) (lf 120407194820755) (lf 120407194820755)) (lf 33538930286629) (lf 981897982156300482) (lf 1080992019110461608)) (node (node (lf 864779649745649816) (lf 105565196386356) (lf 864779649745649816) (lf 864779649745649816)) (lf 1531963) (lf 1080978823360118984) (lf 9298226494919463764140)) (node (node (lf 819750800968704162) (lf 138552693194836) (lf 819750800968704162) (lf 819750800968704162)) (lf 106115691372703) (lf 68725718556749) (lf 132507057660081)))) (node (node (node (node (lf 13423018121) (lf 2097405) (lf 13423018121) (lf 13423018121)) (node (lf 128105521160359) (lf 131956428636256) (lf 128105521160359) (lf 128105521160359)) (lf 292768064666533936) (lf 140202699612319)) (node (node (lf 100615985504407) (lf 3277079) (lf 100615985504407) (lf 100615985504407)) (lf 16040452267) (lf 127007083520195) (lf 468430992672604198)) (node (node (lf 87971467575444) (lf 3178861) (lf 87971467575444) (lf 87971467575444)) (lf 279253966913847318) (lf 1695823) (lf 130857723322570)) (node (node (lf 55528088969251) (lf 126456051843126) (lf 55528088969251) (lf 55528088969251)) (lf 104466155389082) (lf 118761551593620) (lf 110621361578709332567638062))) (node (node (node (lf 1695919) (lf 1153061708313116862) (lf 1695919) (lf 1695919)) (node (lf 10994520702001000833058) (lf 139654083887216) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1597507) (lf 141302345490649)) (node (node (lf 119307280507029) (lf 3162411) (lf 119307280507029) (lf 119307280507029)) (lf 11216124835161333661736) (lf 119310502125765) (lf 7584161895)) (node (node (lf 10671579287) (lf 109961363914776) (lf 10671579287) (lf 10671579287)) (lf 31339772715033) (lf 14966972619) (lf 62129722662989)) (node (node (lf 125906229469349) (lf 139650460008506) (lf 125906229469349) (lf 125906229469349)) (lf 68723570810909) (lf 123159866671304) (lf 140203773452495))) (node (node (node (lf 1220629) (lf 1157563658807279808) (lf 1220629) (lf 1220629)) (lf 7315234859) (lf 46734412128323) (lf 6913024067)) (node (node (lf 1269787) (lf 3309885) (lf 1269787) (lf 1269787)) (lf 3557187603) (lf 58829979639883) (lf 108807456308923179341512744)) (node (node (lf 10625612834976808796184) (lf 116559507521576) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 101717107974297) (lf 12396716473473078771788) (lf 139104127639725)) (node (node (lf 10847144907794660253730) (lf 126457259802696) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 69823216705583) (lf 68725987057755) (lf 132507192107241))) (node (node (node (lf 117110136283283) (lf 3244301) (lf 117110136283283) (lf 117110136283283)) (lf 3288719403) (lf 125907840344261) (lf 130307766132933)) (node (node (lf 981871590655615122) (lf 3244363) (lf 981871590655615122) (lf 981871590655615122)) (lf 270246767524986900) (lf 5167996997) (lf 1925227)) (node (node (lf 1008911880453062808) (lf 119858847760436) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 33539064487979) (lf 1745091) (lf 69826572574827)) (node (node (lf 1035927981531652258) (lf 1867876) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 105015911309487) (lf 1826911) (lf 9445818464107210014896))))))
set_option maxRecDepth 524288 in
private def p2437587 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19f432c846a98af19543c2869c98ab07b41944c538d9e2ed2628c2e107ba0e32627ca6b105631361e68990989707cc1974773805a00ac3b94c498bea20540878636988f10045544c45853e094a621c60317a531060a4840e987f15643be86c10e5a1f5261ec6b90d3d30ee1fb809f065530e64dc83a7139d30de28c857496ab19545aa4c3585c230ce1e38318986306cc3444c2f8f66101441d4c2d858a1ecc4024c2b881620f2614c2db05b2263a613c5d908ae13e2612c6550cae28ba443c931110d308e22784f89843210441c83f310bd249e4988926983f0b6c17e4c1d856e1f7260dc6b70ce930663da8838982f0adc2114bcd8caa1af45e64c158cba1e3c5e24c1385b20cdc18d4c1188ce12d2607c77b0e4130361b6843298170f144154c09878a108a603c1a70601301642187ab1071300e0f386ac841b004c1064c018b6a2ffe00984b697fb0f141944bfb8ab212d25fcc5a90b1d2fde301882897eb06fc372868a97e70f344154587801200342c34bf18dda201a5f7c6570ced2fb637286869117222c01c4beb8dc21a1a5f4c66510152f9e3b08ba097cb1e3c4144be387ba20b25f0c15d0c792f7e4238b3e97bb0c2c18781bf06e52f6e39e881097b31df432e869a97af15642d7863497ab0b6417e4bd38b662eea5e8c36f010a0dca5e7c1a715792f360d3867896672ccc4014bcb8e5219d2563c495158e00e25e4c78510512f1e0368300978b075434e4bc3834e0bf25e0c5ad16bd2efe1d0838c977b0b644054bbb82ba18da5dcc1a706092ede0ea82b7041d2dc632b8b70976b0adc3eb4bb388ce163a5d8c77b10012ebe3bf8828975b195c395867697571b4455f4ba988b2164a43dc02909c623ec43d4ba783e61aca5d2c1f30d612e8e2ed85909743210c40d4b9f8f1e1a6a58cc46716312e762ac87d4973715643ee4b998f1e1a725cbc35b08792e56232867497270ba44054b918e52208a5c7c73310252e360ea869e97170f1c18d4b898cae1cd42348674970f195c39586cb0ce92e1600388b910cb24cc4324b8382b62a0654080389703099c130842496ff0b6418d4b7d8e2a1c3c28184e296f71ccc5334b798f1e2cba5bbc15507a2108a5bac06905fd2dce1a482db07420bf25b8c72b16cd2dbe43d802896db17fc3274b6b875a20525b4c5ef10212d9e3688b5496cb0a2c11f4a7b878a0e5a431c86314f52d8e1e2843896c31ccc4084b5f80da16425aec3f908752d6e1db881496b301b417f4b578e5a20425aac4670ce92d4e01c879d111e245c49548fb926223ea5a8c44f0a261222191c19306460c325a7c851103d2bde2b88af6969b0d845a5c1ed04652d2628c85170d0d2d1e3d781f10d592d161b08328953b2a7427b4b438f5e20125a0c01301712cfe1fc883c967b0db40ba80da967716f43284b3989421aaa557c7af155d2cde37386ac966b1dec4154b338ef620a2598c4810b3d2cbe1e9882a965b072c1964b2b87a620b2594c2b704212c9e01c83e711c7223449488e2964b06fc377868891b724cc46d4b23879a20b2590c1bf0dde1d3c3444af98a4a2be2569c36715a524464988910963f0b0c219489186ce0b3c2194871807221c44484b1d875a0e3258dc5590c752c662ac84ba962f1d8c0184b158f3220a2589c72910252c46240868695ef1d8c40347678ece2bda587c3f915a92c363c286550d352c2e32a869e96130fb41954b0783da1ab2582c40307312c0e3df883896031e6c4154aff8542010257ec48d0d352bee303863b15f3149c4144af78ed200c257ac4810d151a8e3c786a295e70b8418c48a192622282578c82d0a6620aa577c03901d22224451c93311452bb63c5882895d70b3c21d4ae98f6215ac4014ae78cba1a72572c48300612b8e1d3881495c31db40184adf8bfe20a256ec7ab10752b6e16c830095b30fcc1cc4ad78c0620b256ac35b06552b4e167843c95a30d741964acf86ce06fc1164acd8f0a20aa565c5df10292b26248869a917724bc45d4ac7911623de49788f6958b19744054ac38f1e20aa462c8a712522312560c2db075a0bf255fc4670cf12af632a8676957723ec49888e895731a2c344851b0eca00c255bc68b0d12146c2424aa98a8a2aa255ac7c10a8a0102559c24f0e4d2ac632b872b0e1d2abe3d68040955b1e8c3934aab8cae1ccc3864aa9854a0102553c24f001d2a9632b87149547145413980309543072c0cc4a9f84920e7a54ec51510352a6e3d8884310712a663958674952f251c0368980952b017c2c84a9381da0e62548c19b0d192a3e1f88398951b12342a44a8b83aa0c62544c61f0c3a0102543c0670b2129ce00381a914e52a162c28a838b06003a540c88914ff00a4433c86710f929f63be869c94f721840034a7989ea1c9253bc06f14eb001c539c02910c224c443d4a718d9619da537c8871262240a536c75f0eba00c2535c3dd105529a639e8a67876e204a532c46713b5298e0ec81db14c3001c01c88651266222252fc88900712976227871e94b70d9406d4a5983da1ac252bc1bf0d1529464c286bf131129365258a4d14a206fc52ac99106a6255a529c9f10d7e27d2528ca4d06820cf40df895a949f27f42d789d8949b0cc41848a4b949626441a4897294970cdc19e89769493292451286bf1451292635c86cb1461291e4f48a458b4a27f2521c11b0061) (q (ReplayFast.packedGroup 6 0xa2c5774dc19646270a6dfc797105536f63d186aa9b771dfc5354db994361e1450f4db78be217b453f4db5869a361e16d8d869b67177453f4db18f0a29aa6d7c5db16bd36b62f68d909b5715642d8863496bf169c5af4da980da24d26d3ca5f0a1a29fa6d2c74d005224926d1c441093536862ac877f0fa9367e36e89dc9b3b198c4054d9b82be18f26ccc1d3039e29826cbc15b0c6d36565f28a1a9b2717746c8c5530c69363e0a684389b1b1a2c34382790385362e5a485749b130adc20f4d878752068c17e4d858422083c0c181e09b0728dc2ac89e09b0327cc5d789f49a8b2f046a24d7f83ee00340c98ab69afb0f745454d7b856e0d1420f4d7987ba0c6a6bbc545094935d636c8d73856e2e6a6b8c2ad150135be3988b6e9adb0ab43ed4d6b903e281a6b4c3e107be2a026b3c657101509b60d283a3056208e41364d6581ca29d26b1c89510fd358602585d29abf11b400388f0892f112429185910b1e019c2568505092d357632a865713e21ed44f94d5b9a7620b45044d5985b6202a6abc869114909b639b826c892f11b447488f310c6198424b4d55913a222a6a9c15f10de22b26a8c5ed1a9f11a42c74d4d8caa202a6a5c80b0caa28026a4ca030f6a28026a3c8a902bd35162ed86350c6e2be444088ad02be04142e64d4392c20d344be4afb8c6e2bec2f68a809a8335041a9834912a935064ad834d12ed34fe1e689c49a7b34f41a0834d12e534f64aa833712ad24be1d0892e9a7728244fe860313f534e629c854309ad34de1e38d35874e107a699c5570aa22a02698ca03140a28043be870e9a5f021c1854d2d9a5a255c1ab89389a5b0d0c1a089349a57050c07f4d2986ae004c1084d279446177c50b4d25945a1b4c4b84d238eca00c4690c4830d19347e14f82a3033134760f886b29a37093c65d87209a3332ec38f4d17807e14fc393892904a1345637386aa9a27253c4a58c3f127d34462a184a8973319745cc4d01989a3402687c3cd07ba2642626c82d17c63132682cd051a1b28ec3998a2c9a172f8c4d18baf1341342651d8a3f146a341e3be870c9a0b28ec67f8a2c9a07309439986749a0326a4595898e99ff195c33a4cf199e228dc3998a2899fb156400984b8971b28b44b88a35134e19545c646258a8e1f2c01d86268c43189401e862099f71f943f6871e99f3051c0514cf799ee16bc2da894699ef276c2d9893e99eb11f42684cf388e61342678c72d0e7a289a080c083023e16040804cef853601025e1c5df13f925fe5e189fc922f245c4088813075a26042ef897e99db0b4c13b8ce784de1c825e1c5b312852c365b588110e7a260a4d8c6ad0d66130c37e49338e3e24a43bc4921832a2482498c1a71581245e48b8810925f0b6c1a28bc286730f1c19c841e92531c7c1398726924309c40e1491b85c20f1c19c8a8a922f26cc2ef89b09217069455e48fd85b2339a473c6b71619234e1f683988053239c014400791ce001a01cc917007121b648b886c90f3245c43c488192522202437c92910dd21ae494886a910b24bc4424869925e21a2459c92f11652276497889c912b24bc44a4877925e21da175c93305d523464998920919f24cc48548c1926623f245fc933118122c649988b0911b24c444648b7926222fa44cc931116d223e49888988ccf246c33342eb91a20baa446c8cf05d5221646982ea8073223c01c4881911a00e2014c885005121fe43f802890df2204014400790de001a436c86d000d21ae435800690d321a400348e38f0a238a5aac6bb16a930f632a8c3c8d4719743514c578d6e315a675c36318752f3e35e8bce99d30d9c6334c238a26308a430c6550cbe198400381ad10c224c44574ce790120b8c0d5867699cb05741a3842099c7006c06d4ce18efe20aa66fc4f30e4933762b084d099b7193c32481750b853366279871e99af151c29c880499ab1ffc29d880699a713cc3db871e99a3006c26b4ccf89e6152264acc9513e933361f1882a9997006c06e4cc7837a00c2078c0f1001d32ae11b870e9113046421b487d995e1e5401c8889126621f46638caa999314d42888574998f1cec39c8028998b1d6438f85130d0d330e0a1839899831ea465fc7a7008132f6123803099771d4c3aa803099731ca43eb4cb7848e0e5a443c887007132d6274871e996709cc1294cb18c3220fa237c4b9097611042374caf8bea32b61df88149957204c40883bf077a17cc0144ca985220a3c18c4ca787ca3296304882c994701a41df82fe99430b6419b8c9f877e205464ec11505fd326e0208c9981ea0e62441c029122e220a07ac0f5001d325e394868c992b27cc649c72d102532462ef89ea991f180c5d74c8d82e610e2645c65513dd2196432800691df245c4774c898bbe2d5a643c2b910cf00a443388ca91db24bc4764c8585060a0418c4c83849a0e5a475c93311d5320600d80d298ff149c3ee4c7d832e0e5a63dc253072d31e6138839698ef1ed44204c7583b2198434e4c738ada192a471c7870f1200e447183e898e3180c5f24c6f8aba29be537803898db093c1cb4c6b88ea1a1a634c72d13e5319e0df830898cb177c5ed4c63826e04640bc4c61846e2ac262fc7d703360aa41154c5d8bbe204258bc8550ae620123b8c47f0d0d1d963b28b168edf1dbc017877098b700e444388c891e724c44794c598cee) (ReplayFast.packedGroup 6 0x34cc2ee863488bf117c70142fb905a0f344148aef13ee27ac4e1834d10a227d43c58e531b6a0bec2f08db285f7291c41683df07c220a43c58881115a0f3416d8dc31a8e0eac17f42098c0618243038963142a27ac2d282fb1b6a366c10483df079a394c44089c71b6e22b4428815f142634cc31e41059a4e04145228961105a0f341ef83e11052154c1a5845f13ee270c6da885113ea360436c878b16ea297c53f850f0a16381c6e389ee9c0f1d5c411445f8be217b403685a7069620b41ef83e110520b6c6da8301034e067422f8883162a1e547034553905a0f341ef83e110520b6c2a989f713860d3442889f50f1622044568a471b6a370c64ec3ab1939370e0af8d330c75154e2f8882d079a0f7c1f08db50aa529164b08a451b8538362878a7e9b8727a430385c51b6a36dc7298209869a3834104410585b6349c0828dc3105a0f841ef83cd1c4a25bc4af895b069e1694036885112da379417f8635075234ca712c82d079a0f7c1f0834b1c0627dc4e185b31b6a21444fa8b751c49380e41683df07c2380a72cc19d0601380e2d38df708bd370e2e282db0c12181c522896f12be0d3c2d2806d0b2e379417f830107420ea44ad885112da380c6e1882a9caf1d5c3464e038c0e18241ef88271ca6221c6998a7f1192143415c87d8948b29144f44b7585b60eac5ba4a458b8a0bee522806d06960b6c17d8300948b0f7c303860908bf01b41a582db1b6a0c040ce845e820b25846938a45105a20a41f083df079a1dec57789f7138621444fa8d810f16221c4548a4705b618dc0af8103075604145368391046e1c82577c82d079a0f7c1f08db51b36154a522c9e91a4e16945228d9b0c0e182416d8e0307420d1420f838d055617145438aee9c071714104c34d1c060822522ca451b370d346f24a459b6a0f341ef86070c12281c52289c510a2221c5028d331152366a72ac3af1026097c1c54d6d8f1a35b2729c3e107be297a728caf90a6212e2720c749121535e61708d789a4f349c4be4e39905a0f7c1f08815102218d46fb83af0a122a02716c38b071e0ba40744d279ad638b471c8d2716d538e67168d6b1c720d347204c918bde3242720ce2d1ad6390471cc9651c72258a720ce2d1ad6390448bc917141639261d682db16d62bb61c685c91059245e1d68c1f033a0b6c17f8d871b92282c1ef83e106ee245c5b5850f0bd629fc4418a5f118e248c3058e491c6a3674576874a9c9f17945b54e419ad638de71b8e391c81351e6fb8637110e04346a34e379c7238da726c9f10f0a27d271cc5df16d538b67168e390afa27e2095c12b009603a2725c6550d7a19e2718c12d1c613926023839110160a2471d4e399c5a17146b58e3912ca0d347214e478bf63916437890c9c870eb416d8b6b10263274487c50f0bf6243c6c380289c7335ac71c8e4312c1358e6b180729c8717141a68e4185b60eb45b58caf071a20b42f986091c6138e671c89609b2317cc6c84e3f94fe38fc52f4e399ad60d3471c4e3f8c0e37dc57c85f31c7b354c31d4e3b8e0e090271cc5c51c6f2dac2f98caf07be0f8416d83ad183e361c718819d14fe220c1c88a5f118e181c120887d105138d660f8d871c67067453a4e3185b6361c17f886f008e229c0744e2d9ad638b47138a229c5b35ac7168e271c5f0b6c1d68813071620ac3948703046e1dec3908a1c8e131c241204e2d9ad638b471389649c5b0f7c1f085c51c570d3416d83ad16d6204c6da8c1f1bca0bfc287819d00ce2dbc43f88691016228445b866301d238a612083909c4f17bc5b54df78c0e37da712cd330c69388e4c48785130938864c3877f1311387e2d2888714be36dc2c8858f08d211845b7806510c9387623384b688bf16944438a5f1b6e1644035806316de117c4324e1b9182297a70cc65b0cb2219270bc78f1439385650f877f1439384e6db8b5e9c23221c52f888b10d22dbc6db845e9c1f065c1284e0d85f62dca701cd871bca067417d8e0307c20f7c413855299cb0e846724df993aa0f1c4d34afb88ce164a2a9c5a51bf2057c57d420985b61694180806d00ce361c6f2882b105a18243038e0d1c02221c52f8873115223245b788a31b6e057c074863d0726154c2ab818b002e0af41044e0d850a0a2c14782090726082c07486dd114a21dc00b4e0b850a0a3c1054e079016164c22286669c03169470042fb8b4a20b43038609105637940ce82db1c0e068c0ce81a705b617b46db888314be202c3cb879b0516199c222838b05f6164a703ca871c0e163c704c4451015381e4358869114e222c074828b0725370e6f282db150e164417d8dc29c0b221c52f8b6f1b6e11a42cb4e038b4a3794414882b0c12181c1ef8e01910e222c52f8b6f1b6e117c543886888bf117c2c74dff81be0e326aac31b1952355404b4dc3871a370c1c54dfd8b1e37ee22c868c9bf322a445588871b6e37de57c86349beb119c33e4df38efe280a6f8c7851399231607488c5048137be514877f144d37b64e7877f13a137ae32b8a029bd309143904de7874205542104de585b60eac6f1c06f05fd378609e84389bbf004c1074ddd8e1e140c38a4ddb917e297a6ecc74f1ba5375e3ad868c9bab004c25d4dd38dc21a226e8c73f1b9f155c3ea4dcd8cae1cd43874dcb83e201026e4c1a7183d371e0d3867c9b8b28f43c28a329b87))) (q (ReplayFast.packedGroup 6 0x204278cc80b1e2f19bc2c94f158b1a0c02789c80b0cd6163a788c3010ce6165a607cc0f10553c3e36981a70ced3c362ff8be29e17196432d88629e1307541054f078f0a1f5a19cc2b7067105ee06e80d9027205ea782c46908c229d20bfc17f02ee190409d883c9e071d241dc881897df06a45f74f018eb61d640184eff805a00ac3bb4efd889a12a277dc287031608fa77cc399073a0a746594ef7837e1a2277ac2b70db21f6a73ac55b1cea2412779c3bb02ae1092778c31b1d1a0f444434eef902620441dd83b90a0e3a72776c80905f93bae09e81769dd3100c1cb4ee789fe11aa539c1a114e53b961de8ee38e92204a76ec65b05ba202a76cc6550d6e1e1434d8785105214bc76e882b1db204d435b86550e7a21c447c86750a5e3b8622084949dbf29fc7614edd8f0a1adc32a873d0faa12b433a4ed9851a315a766c3ad05fd3b2e1b483089d8f1efc4204ec38a5e3ade09a8a5e9d1b0c6c146831c9c9f018416f82fe9c571bc400d84d494fb197453e4dc98d021a0c28e4d878bfe19223fdc60b162917262da89d8833b067476383df07c2393c715419d9d8e0eb475e8e3b033a17247618d870b720d343fd4d879db625222e4c5a1079a18ac6c389c30b7216dc2e4893c9b0f0f741e288551b0e3a342dc89429b0f27a42d0862b0b6e1722487c7a30d5917261a583ad07be0f846da8b6b10262dd456087290a1e066c6e985c900261b7448788291d2a0eb45b588130a1e36d46b4490f8b9e2a022e4c9df1ad2172458a419d9d8e0eb41e68ebd1c7618ac0ce834d1b92272c5b588131582361c22f890f1d661ca40cd8eb7162a3b2a0cecebd1c76215476383ad079a0f741e2819d1db23b3476dc34d1b913b667638ec3869624c44ff47fb9b9227ba0cecebd1c763b1c0ce834d078a3b0c42a8ac103361a244a1817508721fec3294ed7858e01020cece3b1d7a0d2c76383ad078a0b6c3158ac11b0e0bfc0cd819d00c23b0c6e982db1016280432f8eb710ca2c547294ed589062faa769c60b10513b460d386d317dd3b3e2b886529d9b272c4ce8d3f12913b2e6e989cc9d8721543b281731d8536066c08d689d9316d46ea4ec79d7a3afc71d4ec5859a200a761c4390fee194a760c175086d3afe503884f909e207a75ec28b12c13aee0c2825b04813ad636589669cbf01b40594e31831206b22e4ce470c1635a2145c28b1c763ad42e48eba9c531cf43ea45c9875a0b6c1a68b6b10263a1417e8ea108be1d0c396819d0b920e2c72f882a8b93117c16d83ad16de38c445b85c91c513aee1d682db0c560d346e48db516d6204c22f850f1106248c3a58eb71d730e2c381882a9d6f2dac1d688130a1e0d3422f83e107be35a43058e2b121d3ad61458a05105a0d34414878b1b0e0eb45b5881308be1d0c6b44eb38bd217ac6b44eb1855e107a757c1750c993ab61a38b589d57114c754c53d09493a9e0d38bac9d4b20a45d78785145d36ce6d9872085170a2c4b04ea39206156a750c3df1d3f1e344154ae18ed62b826b5c12502c52e7e32e8b9e85170a2c6b54e9d8ab63a5e01489089d1b25044ca8d3f82ea0d8c21b428b9c763a341a68e971a7e0a2a74dc4631d33178c2c7428b869a0b6c4e883cd0742361c5b982ff071a0e2c578882b033a04bc023828b0072297c43288c71b3a090274bc34d1a7e2c8c4e84e9595f214bc25c4d3f9a7e2714749c3a11b113a462db8b309d1f01b42c94e8d90a6281a745c49f001d3a267428e3716de3a1e2f98743102138de2fa8dab876220522d8c5590b6236ac6c8863b0bea38da742c3af1d071d144094e81850a0a3c1074e7f84d2204a73ec3af102539ee39d88129cf30d440ae84229cef19840e7869c9c4b1d5c3718e250e4139d64758a7f034a316271dce3b12f939ce3718b109ce321dc43f4e6f87920f2c5304e6d8c6a04a431e4e6b8aae14343ea4dfb833637ea734c80b1ccf198c4344e6582b6045431b4e63808a025a72dc283041d38ee0828a089a4f349c0b04191832238ea718c883118e0eb416d8ac11c62396a730c2b30e8a1f5a72fc78d0482397644188c69cb70e440ce82409c87036406d811d02f535ee1d08d7a9c6f054c5404e2f89b21a1c26a85190a6e15e248bc74f0d0d04160828e3712ca0d3448b85c51c8627b471783e107be38aa721c589069a17147214e379c6e39461a689609c6f258471b81049c4b24843444e03916e09026d1c5e11b45041608289fc9b87155439787d49b6708dc1c54da381c217326c0c5cd0a02174a082ca07020a25826a2c15f1a4f220445649158c76141c31b45cf8dba004c728455383ea1aca082c915105a0414693857d1a8a154c6da88290f162ebc3bd882d079a0f7c1f08e53110222b450189fb1b02040c2f080e114da173c26d871e9b0334cc53f815f0bba18e26a2cd271b0235126cdc1ef065136061a685b316ea36d4414882d0db22ebc3c583df07c234cc729863514fe1774285850f1422371c7038a0c9a8f1aac5124d458aa620b264ec4b91b4612ea577c1d515e5154e1e68552948b29b4411491585f604122a9ca0510a2271222fc2db19390bee2be8d3a820b04144fe42099102245430741059a4e0414104882d07c20f7c1e682fb12c6257c2ed85a51a890bee41683cd07be0f8441482fb0696117c4fb89eb138616cc4288db513ea1e2c5ba8e5314fe) (q (ReplayFast.packedGroup 6 0x443e0cd84590d1d44361ad83f90651442e1708ac4a2130f74579510783720c22882c3b717ab0ccc5ea510380be165a880c1d520212e0e0aa8b82a1ff180c2ef8634a1fb0bf418282df00e501860308300a13f3a7c84f50fb80260d4410850f992420e5a87bc4030651368636d8da0a1eb0b6c56250f38c0e2c52878c36b061943be1b38308a1db0f4c80850eb84ce098c10550e9832a071257ecafd09a1124e249869aa1cf017c18850e5849e1c82871c085061d43860f28328a1bf0dac2dd808519950aee210842505060aea86ec7a51096436e1f9883aa1b31ae455e50d783260c2286ac2d90639434e04980b6a1a3114c25250a18cb64282867d0310f41433639587d4a197211c40f50c987f22d125d6c6cb17592cde3d58b36a18f221c862c79b10560a3485850c38aa21e2c3ea4ee3875e3b8a860c26504d6109285fc50f0a1218f285ec263057542ee30490b987ae20b285bc875002d42d60f686fca167071418450b18caa1a7272fc15d06aa397a857c7330cae42b633b90ab83360c22854c74116dd429e32a86bd178942963bf8c52a147216c40150a1830619da84fc78d0fb542760888420a137171c38650998bd6425e2f48a7ea12b002407e5093877642462fc8814a11f0ee44098265084942362fb84630b1d40161579004a1171d1415a87d6a1131a1c34682250df5421e2e5881109b61ca438f50859e3611b259ac3c51669420e3c68ccc9d070ee474150818e8a204c13187d6a0ff0d8462a507d83720c3a83dc3d516012ca60098351165141e639e9052a0ef06344055075874e204a839c3b9083d149629285330fa941c63bf8bf294b31b9452c506f856e1092836c77f165d41ae36c8bb4a0d3054c31b506784ca107a832c845103d418e197821f0655418607d839ca0bf017c7c5505d8e8e204282dc5e91021416639986768e03172c3808828a0af3a5c2ae50558bca2d5a829c5e5102141462f78b56a09f0b64562504d8bca2f0272cc2dd1cb1412e06e80db00a6029a05ac357002602d2603c34d180d412633c880906013bf626b8efd09b1411e229871ea08b00e445e81dca0870fb4820811b073141061ad830aa07f0e9c4c7503d859e1ffa81dc72b0e1940e62d48bb2a06f263c4df8c15137140d60058088a067093c392503190e224b274fc2831d3d40be40888150e860ec45b7502d823203fa815c2e7101540a62b985b70c9136460f586ac972b1d1c5ca454d9b2218d431b854d021e2a02813c3fd107940964238dc38f820fec41d4d718faa39843eb8dc30a9e35c2811c62f084140864158af11f5e0a1452f501f8b522bea80ec0850615406e2b988550ca5406601489250e95405e3368eeca02b01fc04380fea027016c67c501185b20ccc18c500f82b640362f88636a0170ca419681450145022e02b808aa01328144d78d7b1389401e5008aef135d401615a8a809c2701b40ae8fd90172384c43a8018a007144c27b50018e7a2af27ffc27104a13ff62d285909ff70cdc5ea4eb78a4a3ada7fcc18b03bd3fd6422881a94e711a42308a729fdf19547f88fef1fe63fd27fbc5730dce134a7f7cabd12163fba7facd9914be082c1328a7e9fe7074c705869c9fe306947f7c19f14e93fb61b083ed18a93fae0d082dd06013fa61b083269fcf01b436a4fe58f723c727f1c7b510753f86421883a9fbf004c6ea8f97096d3f763a48fdb8772204a7e4c6e9160d1b5636a8fc89fb30ecc0d483049faf0ac40d2820a9fab0eec7e9c5eb10293f46306882c80d30efc03483049ee33dc40fc4fcf82da10ea7b8c2a31ee13f362f2858e9f970fdc0514fc9834e301c4048abe9f8f152c15488009f8b117432c8678965b023c5964fc38ad61ff27e0c5ef16bd3efe201883a9f7b0f5c5404fbb908620f27dcc7a70e3d3ede32f8fb58cc221a27d9c5470e3d3ec63dd861d10813ebe093812910590b5614b82d49f5b21043f2883c9f57100c4204fa986c605d42194fa7827e028a7d2c1cb065d3e8e16f880a9f3f212c7cf4fa182da192a7cfc3f910753e6e1468f9a9f3b06340c182fc9f370a0420f4f9985ca202a7cbc5230abd3e5631e85250ab93e4e22d8a749f23186441c4f8f88c2163a7c6c5e510293e2e2f285909f1315643ed4f87880a0e5a5c2cb8503bd3e161d982fd1f07098420f4f6f9ede222a7c0c15b08413dfe3018b2a9efb1ba43564f7b85b20ccc5c54f799ce200527bbc8b303593dd6297869a9ee717bc5ad4f7185361c827b7c8bb03bd3db615284109ed70934202839e9ed317945ad4f67876e107a719c1a31c65378e1da8de29ecb20b457882089ec721947614f6187a62b327afc77f15613d763ca88869eb72be42ad4f598a7a1aca7abc8290a5a174a7aac3e5063604cc4164f538e8e371c7a8c50b10213d3e02380e69e9b0ef47414f4b87ca3d26049831a9e8f180c41685cd078a037c1cc48dd878621bc46e4f458bee20427a1c52d1e83110c2714f3f8bde2f6a79ec86f11ba0f0279dc01901693ce630d883c9d4f1b3c7534ecd80da3b3279bc3f3072d3cd614c82d29bcf0f2c6f34ca587c232925acc34f16b13cce64287da9e63108c087841e9e5f211441c4f2d80de1642795c78b0c0e20a2794c2af19521f5a793c853103d3c961d688129e4707a41fa83269e4306a41d982fc9e3f0f8c654882a9e3b09343904f1b9e26) (ReplayFast.packedGroup 6 0x18b43028c1d11321f72486c0950b0215fc007857d13f6243450286cb0e7a31744fe839d072e3ba40a080ff02360fcc4e28a6912fa0c3c185819b03620dcc33e85b908b2167a486c90d0f621ecc0208407072d24364fd890d14061c843a98ab30e5213dc29f8c5d107221244fe490d8e6631741ce839713fa050420288491f22010204ad1bf0b0215fc007857d13f608dc124824f1406195c4868a091702281c5c7873316c2317438787130bd617a44fe877b09be138404a8849107620e42038d318c32010204aca030e66195c0c08a051a621b2c3c1867704ce2dbc443886302420104763840307e6265c4e282e5012a3bc25c0c90d141216042bf800f049e280c11b8ebf140a2e045584ebf9086207a5c0c5810afe003c1278a030cae15f44fd880b121a28240cb823703021dec75f896122de265c16c82e512fa208c5c0881f0e5214cc42188450e2628144fe84e10f061814530516f880643dc420832f06ca33e25c0c9610b0215fc0078243121a28241278a030cae15f44fd8195046e46fc184830f1046432c40f835d06d6017c0438729138a210c4228997128625fc0188713140a27f40ae8bd3175a13f426f86cb170202cc2f0809322dd3afe2c0857f001e093c5018197032a09241008ebf08060fcc4cb82d912fa2f461848bd1061d3afe3bd88411076210c502877d140247841cc8143008124362c0857f001e093c50181971d7e1dec3c7877f14022814356890d140e405640f87ed104524363bd85810afe003c0cb824f14061e3c50086b30efe281435686e7094a00f44ec86e912c21ad43ca857d032a162482c890d034e20b44be83c5073240541874ebf904a16042bf800f049e280c32b823715621c3c4148a050e663afc17d51e3a3c6280435a85810afe003c0c981e712c21b4c36e89ff23cf2bd44ec51e592c21b4c4ff51e38d6a16042bf800f0d8a1b1c35c89d912c227fc0d98af4a3c31efc42085430d653b1e30c8ec6a37f46fc4cb91d9866e47644be51bf866216042bf800f237e25f41a6834912c227140f291df87da0ca28dfc3310b0215fc00791df0652402c1f68085138a46fc1a98960a3bf0cc486b51dd92c2476e1a989c4a3b30cc41a1901d12853e9e2c0857f001e093c2be89fb0b3647645fb8fa70b7227f27d3c655101642c441581cb062a0f144cb839f1f4e0cba8ecc6550ef61e143908a050e521d4450386770336202c40982f123af0c3c4be51d590562bc45a9506784d6419a7c1c2671f05474e1218396997f1c7c392829f197d47468e889670d8e28928e8c6b90da625a28e7ca2b0da625ba8e6c26b1e79472e1cb8399048e03cc01851c9998601028e3c6b903522af413582fca38b1b9c3d691c389421aba8e0c6550d7219d28dfc57f0b020c348dec1b1001d46ee1af901ca0b3195c82c51b9868e393a8dbc279061d46d651f83d313a146ce4cd81d51435380e19e8e029edf29ac3c28ea117c614cc1ee82e115e63d547b751b181020da418551af8bde2d828d6c3c71c0546ae5368720a2570cb4358912b0d5946a62028397053e2102661c1491985469e392871f053e09428d2c29d04a1468e13c8030a34314f422984f6a33f00342788252a33b06cc68f519b8016028a8ccc7c11081450609f9140a32f19343f9864aa32b04740bb51938e5a261a8c8c6e10d5930462d486d11821243632b8b8f0e662d843cb8677172a045c133886f14fe243452f86090c1a17ea8c7c6e30d594636079839ca3172b344c451898f1e261a893c6f3224d461e1a18972a30b215481e5183874e3e3244cc2b522dd08e632a86b90efa1cac5d6870f047608e411e8c53216206ac0ee8899115d4606457917f91e612528bec7bf008145ee2059179881201028bbc1d503b206aa8bac3b922e70ad420f51718776427440c516f96de21fc44388b311fa3ca28b6ceef183945ae0ba86509cbb397477d4e03874e0b8457190751d0a2bcc1c6838b0a1e042c3968b6f1f36062c7015169803617028b3c5ef15c53d3e2e885cb025e3d3a8b2c61922c71ec441c51618de6201a8afc3fd2259457632b8b66a2b733fc4c351598136003a8abc16d0081455613782d0a2a7190c0b98cbb1005013e02780e6a2a30554699514f83ce08c28a6c1f50d59452e2a18afea2931e3c8535147905a20a42e582910a5a2d4a8a2c9b5034e25628a1c9bb0e7a26d28a0c05901f944fe4c18b5b13952fee36684670b462fea7e0cfc113e1306e32a8c1a9f83261450d8fc11295324664889ed0bca282a89ec5350a2215e289dc1e9065144e611b8726a26f102489951358f7620e2899c7bd107544c615287c6a25f12a426a84d70a2e1222896c3fb008144ae0a28aa8a253006c11a5127803608ca892c2a30081448e399873d14061e945025001992220420cec2ed03390a2e100828a9d7b209475e410585da0412681c6ff1a052fbe35b90008f8b1cdc5f747c38f8600fc3e2419d84020672890c6cd1739447e2d68e8e85172094145511d8d8e2f1275ec2ed1d79041641281049d9b0b6c766503b8cae40ea76ac7631da936b62d18dac92171af44854d178a8e345a694c6dd1a51390635e8e40a2371ed43594f2386c23c8a773c4431dcd064612f81909c1f0a6c7074fff832a3ffa88cc4d50a6e136259ccb390081445e3da8720a22b01647d35113802e0842888c5f10b21)))) (q (q (ReplayFast.packedGroup 6 0xf1440f885323ad23be0cd857d11de2714865881f1412214c4118d3b0e5246844ff91e9140a02544d78a710cae280c5f18a6d132e0d6c69748ef8b0215fc00781b112c2066c8d089ff23d228143658095135e15f44fd858906a647ac50482b70336208c40f8729108a19dc62987dd0cfa2af44fe86590cae382c29385590a0a1e8423588ef125547ae1a982b70d960f34591860d0c163a8420f8f31110e2e441d18b6f0fba141433e51e98afa02544d78b4f138a207c42788431a762c8c50451e783e628026a5c2db1db625840f38d4aa3c70f3456b51d795ae27f28e4c33106aa0c340428942a34302544d785810afe003c8d08823037225f40d9819b0ec23af45048b73219627128d0c095135e22644be82db10461d5c50191a1237f2b1450051a190461d843b6889912fa02544d785810afe003c40f90c70332072c0f381f312c234f44cb828b1412211c579916f878e2712863c19704aa00fc68f90118d661ab437184a49f4f1f0441d4f91879a0e2a79bc1f303ca1bea6b9c1cb079a3af40f29011132d226654e859b95c2208a2ccc61b0081025604a89ff0b3622642cc4d2b8ff219322ccca090b0215fc007857d0b3234ac1cb81950486348a695c3c510561dec695890d873a050407f4599941216042bf800f121a0f14415882d0ef617fc17d884f140e34ac1ce8141023216640cd8193036606e44be8d7300820ffc1f78997220a27126b9c581007e15ac325864f0b7221540518375065a10422ccc199054216640204d2b849e065c5018ac31a5524362be89fb0b0215fc0078397073231f4124824f032a03b408c8a0300823bc4503890d13fa16642a38d729de31d8441145998ad616626b9c5ff0a8620a43598d718f1e28022ccc64b0c9e166434687ed0d1524362ef8f469133166c04a89ff0b0215fc007857d13f622647c88031121a0e5c1cc824901be03b475f8041140e1ec442085ff0c322f0c2e6490d812a27fc2cd88990afa16042bf800f1f2200c41e28403080e0fcc2028997008227143d8890d033606e44be8ebf17aa0edc503490d8b0215fc007890d049e065c5018a9d12fa0b64405865d1a5746445004a9d810e0c3a486c39d0332046c0e58fa6913316042bf800f0afa00b40178d23032a3cda2cdc09513fe46fc2c0857f001e15f44fd8a05113224345038a9d170235cc3948c5d102620444fe81171de21a2c7c890c7005a1d6428c8a031e6e09242cd839901fe34ac01e812110821f1c3bd86e50dc625846b889d88b3716042bf800f0afa3cdc124840707e601044e2861914ce25f418780850b3605dc32550c780621dd41278199072e0e7477481cb078a0fcc08d8997138a3e9e187901112f93e4601582431e6f0e5c1ce840701fd3bc63948a070b0215fc00784830b3a0c3c4be8a67138a0fcc1cb824f04861dd26b9c57d0b0215fc00791bf012a27fc5028899121a281c54e89fb0d1a1a2424084830b3a35cc4e28ef114061cb453391d69de3093c39090330f7613da6b9ca0507e635cc50086fb19d225f41cb8c7d049e2d14501904f132d35ce1f986911ae62d5c2ef89fd072e21347638249239220f26b9ca031a92439254ec9fb033606540d981b912c225f436c8a9d1e6e271254ecf4d14ce0adc1db8b5b0e86084420f8425060a177c2f5886f024e02b453dc8ad02c1243644c8a05012a27fc2c0857f001e29ec79b89c5121a064c0d989610db20adc41187290eae1a043eb8a030ef61df43568a00921b41944fe8a7b1e6e27142c0857f001e06645c088230e521d5c54e890d140615643bd877d073a0e5c4ec8a0102821014690c6e316712a762c0857f001e1ca43ab8c1d121a280c4b0877d03ce280253dc5810afe003c1278195032e280c411881f0e52211442389fd138a2e04486877b0efa280435686e50dc625846b989d8921b1f543eb8559056e27644b086f115e92266502809513fe16042bf800f0afa27ec504889914062ebc3bf82fb105629ec11b819504862a74503890d17031ad436b91e6953b2d5c39685c70e2124362be89fb175e182c306877f121a040c411881f0e52214c3eb8711138a3a7c15a84dd150124360188ae11a412266504857d13f6281404a89ff237e16042bf800f049e17741e2882b15e220b43bd87850f1a183455987211402221c3948f010eae1d640818a072342204c40886b30bd2072c0f391e316de43ac4b045dd98da003a04ac669012a177444c8a050afa28242c0857f001e0e741cb8141078a03fc415882d005a00ac3bd877f0f0a0bec5018a0115661c848d087790d66347479381f3082122662ee8a090afa27ec04a85811132281c486839d072e05041e280ff205a20ac578882d005a040c3bd85ff05f6183454e8a030cae1ccc5b087970bd2171c443871304ba2dba54ec5810afe003c2be8ab30e42468427b91970ad616dc32789d90fda1b443558fa7140124365c78813102a280c39487490e8e17ac3908b6f0ef61e8c4158829140204d430586b9218d2266504857d13f6213c4fe8a7b15ad17764868a071d7e243450380950b0215fc007857d140a1774394872b14061c8481987bb153a20d41cb45dd812a0e5c04a890d140e10142c0857f001e101c020851f0806265c50286cb1e6e271433491bf0afa27ec1ce8823103e037c07f8773108a20d40818ab313fa136c2e885d30bba) (q (ReplayFast.packedGroup 6 0x481613a82d2a40714dc252520183720c328ffc1f508120ca28fec85f107147ee0e08308974716945d151f98042036406986450b7d47de16288009ebb1e5c7ae51f586c62c228f9c3fd107547c6040830aa3df07b41964f678bca1742706c3b71ece10845338b5b04ca40840888e0ca3db1c9c8f5c9291c1d47a62c2800ea3cf0d7418451d9a3b224f419e8938a3b30d541a18990a2d725341aa89ce9dd7194c7758648a193402c0f2800e9f2307b48644f398db21f52759c393071e0b9c17483b1075e29d273cc1b30d1539265028d778f0a280254ec2b71cf11a560d8830886471ab46bb86b0820306e434640958afa27ec04a89af0202281c54e8a090d2a3e448ec8323138a265c1e2916b1c923ce44be4695953a28240808a07012a26bc2c0857f001e15f44fd8eb3138a1a540c991e707ba265c0f28961033a47244be51e78b0215fc007857d13f602544d78101140e2a745048eb3138a1a540c981cb1c922bcc4be899723930d6c1844eb3874e0f3457190750842107c2f485eb20ce29fc81046959d66281454e8a09012a26bc8df877b22d6265c17083dd1eaa0c64654880b0d2a28048ea86ad0cae1b844ff516b9d66281454e8a090202281c2be89fb012a26bc2c091c9078a0fd41fb8ad7105a01044fe85ff0ad62154724897d06b6402c2dc916aa39328241948b4506b625844be83ad05b62dac0ce8aeca37f28244158a6b078a265c1948b4506b62584891c19d12f942661bf870e9e7347644cb83310b0215fc007819303ca0c344b0808506ae250a191d1d9132e0cc42c0857f0646003a759ca9d141204045038095135e15f4739c9fb16273a845898e731d531e2c7694e7387c23a147598887205d2c4e7508e85105a2bc4306888714be4264817432386520cac0f28961069a0d5c4be8943010a0c8a54eca9d0202281c2be89fb012a26bc2c0857f001e2c4c502884b170227f42ef8c5d16d61ca44be8e7307f60fe41fe899700820b843d88839101617fc29f85cb0e3e1c145014e738e52212c41e883b0a8e1ecc891804113fe04f40dc84390fd21a225c0c84b04721ecc3d8804107fa3ce2589ca9d012a26bc58983fb07f20ff44cb804105c22e044fe884d04721efc3dd8a01158a280a5c0c101140e15f44fd8095135e16042bf8e73001d2c4e54e8101140e15f44fd8095135e16042bf800f1626265c170880b170227f4739c5df18ba2dac5ed872912fa27fc6a4c1b90d1a16762ce830e9703213411c883d0a8e186c02087bd1f4e280c32e8a0096272a740808a070afa27ec04a89af0b0215fc0078b1318ba3c944fe897d109a2c3c1ad883d203a33e2589c9af0e7a1cb44ff8a03162627f42ef8b6b12fa0d6c8834b13909a08e441e91370a8e166254ec101140e15f44fd8095135e16042bf800f030227141d38f91153a2c4c3158849140a2e0470189971a921a4440988151d0a324c39e87430bd627fc43f888310de2dbc45988bb118e22b473983c507920f2c443851f0f0e12a47548201056e3bd4212854b0a9e05844ec80a90b6e1204861c01d09a13aa60c08961035a0794560832906ba25f2739c41f055e0adc3e981dd04821a74404838a9a9302544d78101140e271454e8b13109228147018d49132d380e1e38e02970316042bf800f0d961b644ff896103662e026a4c5810afe003c50081f3153a2c4c4248a050202281c4e28095135e0e9c4098c930e521cf45018d4913fe1c7c3598e731d512c4e4e28101140e02544d783a70afa2c4c4fd4a9d938a04045038095135e0e9c2be89fb153a2c4e56589fc953b27140808a07012a26bc1d38b1315393e462c0857f001e0d241a9897d12c206c48e44a9d8202281c04a89af0b0215fc00789c5153a280c7c88a05218620f441c82a50f561ec40208a01081646868858996a187186430d80410f6620ec14b84091006265c2b982e1094a34748df4f91938a3dbe1d38c92953b2a743de87a50f760104502861b107a0f142058e03132d2a7641c87210c32186c477c24b008108e641c883b0292186489641018afa27ec8f48a0511de08e44e28101153a207c41190cb10a629b45048f5f93fa36066478a02820308e44e288ef23d228148d089ff0afa02542c0857f001e25f46c0834f069a0cdc4a18961132e33ac0f28b4503320fe411b8a091ebe280c40f842f104604045364d81812a26bc11c89c523d246844ff857d13f616042bf800f1b02432c5044da39d4e25826c0c97d05b628140c0828b1d7a202c32a8f6f1402265c0f38f27168a27f46b9c3c515ad08e647791e9012a26bc2c0857f001e08e45048d8112fa0b6c1d08d731f2208dc0cc4d81812a26bc11c8a0911de47a45028bf30efe280c1878d4b810e291211cc09523d22814477857f0b0226bc8d089ff1a9625f46c0800f153a208c5368a030cae202c17089970472479a6c0c5810afe003c2be8199153a208c40f827314da211412a803f0076347c14e86231081352e00782db0742352c0cc82371db625841c5880b078a195432b8a01140635248f0911b0d5a1bac25248ef812a26bc0cd88ef12fa36045b989c49b0323bc4be819b234227fc8f48a050d9615f44fd8095135e47ac411881f0e52214c42389fd1a7628248618c1f1b462b5c1d4837d1b0147ae477897d0b0215fc00781930afa27ec1a6833712c2265c5a283f91412) (ReplayFast.packedGroup 6 0x487e4f989f513e2257c4fb89c30efa487a96bc96d13a20d4c21052d590464a64969d287259d4b464f9865d13e14b3e51e8a3912de269451992cb8efa4a8632e911ca36746cc4b2529987f247f27e0c221258a00f401f8fc108260f1494c92a125954b3671d89aea59300342428f3725914b2e965803d001a002422c85d901fa00b408c84850992131c3258823148e4abe9388a01255e2b3451e52af948e2b3495752cb8d0600fc0068cd30dc607cc24292c9833200bc12a5299807a088401f8fc1081e4b140068009078a11643768b4f090a00b407e85d90bfe184c52392989f834b143418221007e00f40068009078a1ad430e92c701be03f4016802b023604644118485061e132426584c1098e1b8c37886ed0c9615243bd87bb04aa06640e581fd064a0c841fc80db1f8228f4510896f13a62a744a84fc19f821a74404865d18720e344dc5297a52e27ba962c221007a2d44004800d091200b407e92c50bb24a8630985470e3e4a82963c61d0bb14b165a8803f007a0f1422c92b7081e17642ff8613148e2d3c94c52c38bfe20b495a42218afa0882960d2a9257f19e46818987034e25aa95ec36920394aee3998f0ea5732b0c50052b59a0a2902959cbcd10553436954882b0cf22f36513878f14491a9e42486488443088422c8bcd1a1a1a9c2ff86131046291c1e29299905a49c652089f92532288a353c221179a343400686ed090a144c8198517005a1b843778683007e00241e284590d6a208c2ec86a7072a1dec3f28199256a07f41f692710c9e05344158a4113aa26346a09230a4e3072c9389289a5662802938ca4124e227e2686c6ed0c3a1ec43534bcd8442003422c848916a2121c01690330dce1bcc95b8d0d0baa2f340ca839c979b17fc00483c510464ad45e64d0d801a08845a892b70d6a116424386e720664aa41e285d925120e543bd92b9033620ac68652b9a55206640e5869d14014ade30e87b12511343633c8a2c979b4aa45e6882d1a19428e16890a29a1b25c45168d0d1e1e263295ac03f007a0c2418780891d960d7c2084bcd945628cc4b78bcd13154ace5cc8a029a27344c4a652ab83fa0662954cc25144e197451242218afa088429f861320664a8641192b084434a8411088232556132426084c70dc64ab427992a925634a1c50352af93ea4a6450f52ada0661f0c2a452ab8d06088400684850d4e144c81985d90f860e543528198a5531924325842f25014a9e22c9290a54b28f451c8a2b13163a9c4b752a18afa4a82951c1e503314a8622c8b5120664a4294ad29525094a5e2f78a18a52b4a5494b529f86120c3c1b58088a53b19dc4ff529b8cae19e294bc9ef13e62e1c4fa529599e2291c94a9297253317bc2c7529794322e1c50e529596d2287a948c9ff140a2e1c501422190460882945c9fd13d2169c4a1528793fa27a4880ca0520a2280a110c57d250e1a0c30e8403007e00f48808b0304421bc40fe8199072a17642a0883884431a0c1f98403001a00241e284850df600b42898517206617641ca80a70332072c10f822106120234945864f029a25f45038a4d25214a2e2df80d92516281c8ec8c3f25270b6418c4c3f9326268c4d0899f187e266a945c981131626244c3905112f54406341861d07e6100c01f83c5106a217c35384c9098e1b8c378847f0c9607f40a68199048600c408e830f25164a4c4e989a5146644044b752939a824a4691889c4a51725cc4bb898912aa0d0460b46a78d06003424285130a2e17642a48395094e1a9c0cc52878c3a0fcc9438b030dee1bd4263857d09921924945845916a240cc941d283250a33c4947ca671022270c946c5ef13914a2e0d88b510bb20e54184821f03314a1e30e800d106a4a1c944c57d0912121c28b84c10a914a1e2be8b50a50b28f451c8b8714554a0e4c48987170e260a940c82310b149fe30b813b0c951316262927d8a2e121293dc5071c8d49e6018927789da346293ac13f00b2029a939c6b9216149c651185ef0b4a163a588c6ed16210f661ec83db14bd49be0df926d86ce0c42935c1d324d31e4c34e4ecf90aa3b3a933c3f50875499616786e904651da63b4881ca4c7200c3fe829304de1bbc16851f1a3e200c2930c1b1229d2cee2b98b3aa4bf1aac35986e503ed4976372925b83662ada92cc1bb06213de60ad815d1ef10fae47283eaa2a3454421152578e7a41d292ac6e50d5935960708d649b130d4c6c45253854207da928cb5109a5493e135854ca49b02741ba524b8816186c420524993fa27642ac8ef499fb25bc4a88a3d19fa2882923c9650db2287a922c0f900813f863d98fe0a487102c020523986ca48e2920c6eb23853cbe30c8f2ea47f0b0c115523d8e5a299a72fc5ad1cbd48ee20580a1065d470e3df91c2a473102c91bc09f064d3df63d58f7ca46b1cb479252338b5a16a449f5231876e10828f7c36123dd48be895907ea45b0fdc1fa8040a4571ee43db8040a45320143fe827705a1489e459887ea44b1eac425883ea44713d48d34cab99560e5a910c35d18a9487e3968bb4a43b0d748f74cb183ea01043df8cb0a4373dbc50252198e5a1f5a90bc3a71389485621f84e4a4271b644b44f97896e3e5c25d521186ba44ea907c02d023a15dc325520d99222052905c309011200ac0e2420d86ae0832904c6ad03ea2ce2903cae3135d))) (q (q (ReplayFast.packedGroup 6 0x17bc50d4e978ef612ac2be86b50f6a1bac9e48e97273e4ea42ec4e97948e49c441493d9105628149c8873d17b61f5433e88130c5a3d6c08b82671d2d4f7e07e88ef0a8e17629eec71f053e1c929edc337069e24e29ecc9b514d626729ebd3d50f0a268c5f189baa7ab26dc5f1899ea7a71ef402053d1961a4a5c33a9143101e0e429e7c36706154f369c88acca79700ec3e54b0da7962c345ed89b4a79726ec5b5898899df31dc6698fe30c3e20cc88d8cef0e414f2698f8e3b228626d48a2867ca78f1764325813701f94f1602093c383d20ca4197836525f94f060dd8308a77f2164327813702ed4ef676c89d0a7774cf440953b99e4a26029dbc30b044a0c3a9dad37b10514ece2a08c22a5eb342c97a53a7a14e4a9a9c9c3d30841429e41190a6a71f26a48dfc3d3131d429e9c984590afa1614244848716a200bc37386f30e3e1c9467d91a71c1e1e943d3819511de429c30b938ea14f1dec52393a724e24ecc184877b06b646fc4da8959136e429c4c751bf8ef646fa9d9c02d061e4d1402f8c4f0b2626b29d8c16d20354ebe1d68390a75b23bc39053ab848a1c929d4c13f01ee0cbc0cb800ea49b0cbc194924d001d4e9e71d89b512b2451472589b6a74b33c418753a380fe003a9d0d31b135e0e441c9933d13a60f1c4d2539388b21ad42be84870dce208c9c9539f865e0ca41af9012a73b4a24504539b8652003c0f78040a7330f744ca53978a620f62599ced716654bde97b8828a72b1ebc16392dca72727fc5038d0314054e464de83dd13494e3e26484c70c914e364da83cd13954e2e4de83cd13a54e264dc83cd139d4e1e0d3898aa70b0b1c40153838c3e0102353c6150d4d4ce64de896f134a274c1a083c726714e063d98040a6ff0f1c4e5537da66e20545b08c38a6f74dec3c2877f145d4dee518878f146d4de63098548a6ef20d42a45375a57228229b9c9cf26e31cb44e8536f933a0cdc4c14df3940a37cc4154deb9bd627fa96fc9a7131a0b6496f52b9a572280a667c61d0f76333a9b6c7a50e414dae4be8b5b140d4da6819800ea6cf268439689a2a6cb090c00753638efa2ed29b0cae313854d7e1fe8040a6bb0d04545535b935e281c9accae313894d5e4d689f91d7a25ea9aac98916ae261a9a9d31524694d461878ecb01114d169a2830ea66700f4999534f86ba0c329a6c97d140a2dac5ab89b8a697066400753498b5a250a9a3c54900814bbe4af92ef13294d16044934386be0c229a0c29d052e09ea99fc35f0619337e1228cdf00814cf61d683a712ed4cee3dd8040a67326f44d28a3315de25ba99bc9b515c6272a99ace3b137226d44de914520b14cce01f8412a66306ec13d532f90362042995d32126561212996c99d06862522995c02f234d3ae656189b705b60eb475c8f24a65328e44d28a33182a25ba993c8150bde325291ac9bf246a2902992ca41147627e451f9051144540de4db903712b13886710898ca6474c5450453218a26113c242531f937a29044b7828b13154c7641589bf246b28ec51f923513194c6e614897ca00f265c8038960a633287c50d8a1d13364bbc4b2531784f600c298ac9af1d7a25f2989c72d1405459e4fc89bf13aa459c5114cfd99fa2792988c9b90e5a26ea987ca3b0e5a28fa986ca0910564c248c48bbf1c1a26f25dfc2db177d4c2e16d83a116b14c264e78ac313994c1e01f840ca60b113c0075145a28a25d28c4d18913094c0e4d3833713194c0626092ff889a129297ec05901454bee3998ed0a5f328e497bc78f14654bd64dc89b5170e26ea979c36b06154bc607d800e8b47168c4fe52ef83aa29f2110c221150948c60cd822a99e301549184a99a5522a64678867513de4bb65b48a18953328ac51c8a9914794bae6788812a5d327842d489f2a5cf24bc4b752e3898e145c24552c3898211342434d0d856e272a40dccf1258628aa110c57d0442003440d8d0d0d064b54971804101f205242ec8c2309da093c24287210dc61bb43e552e385424b661248198a5ab101493fc4070081343640d8221001a11645a88487098249fc68652c394721cac51e527f82920104202882324fd4abe5168a3b170e28fa93fc6b5078a40cc9614d0da0660f142ec80f9072a010457f82a5080a066468e819b1a19206e11092d9098e132422c881b0d061b8c37886ed25aa308c970804124fe05241e28a4725c6208c95752e59c9220aa971d2e1008245ec1fe81fd03321c7441c882310bd4b86152829d0e414b7e4b8898d069a25c451a8a8b134d206e11092d9098e1304006845909122d4496b802d25aa0104152871f103634740cd83c51a1b1ad49548d0ca5bb21544015283a0ea2752686c6791a1a28b240dc00901fa17640208297054a0fec41b86151006347440d928303621bda96cc00d090e1214341851325ab4b5496bc1490282176296ac04115fe0a740cc52c5a392021c0da8030a463046c07e4fc19c7626f2110c57d04412c7616d8b1c8443088401f803d001a4b143418fc109ce13cc2a085350a7e121426486e30de21bb4918840f10464ac4324842f0c9548c61e292d50c92192c7fa884d029a103496c92d725ba350496f89a9246225d296fd2df139e48d44bb52df874e108296ec9bd1472262c87a8a32a5b725a44db89cd1af6261296bc9bb147a27441d392d6a5b30c24187835f2329) (ReplayFast.packedGroup 6 0x504640a881118721cb4a06c9bb15c62742a05c585268903de41180f6981f08dc6075409964637c441453f79d7a2fcc4bb53f587ba265a9f8c9b912d64f566be89a081ef15f407b4d71940635c467d4de18f1e2e7c5cc8829051a14bc6f05353865202f419745c98b92250a6f0c1350411337e4d583cd1381132e146820885af044421240f785ae132c6f086e10dda03dc66f9321090a00b450493250bfe03f62ec858501f94c964148d711405378607b8cdf05ae132c6f0857d264a4f54990868314124d4c99585ff274a1762995cd0b265626e2992c6e526494fb639693df9352299c4ba53d58dc61bc4965937b0d6a40dc9e4ca6b132d4b2e51f8a3b146a25c496589a69bc30b5c07b8cdf09960884a098de10dca15f49e4528983964a229e4d321090a145c0168a0926f6129c3e188290bfe17642a49141271316149f6530d93763af44c4523593723af44c34de189961a0c16b8cdf1bc1016602c800ea327204c8c989889bc348d48e4935281ef337c16b84cb0d06088435a8de10dda1b84377857d01ed37e66fc89be81ef00f4611803b090a00bc28b8255261a07f40cc800f01ee17642ff8a09206e2f8c41493d50f1e2682986cfa1261a4e2456a92cca75726f44d985ef13594e2642a8ceca61b00ec0178255005a00f43e68fa12146185c67685d901be03dc09b800f268a192c0cc808d1412170c0e591f906624c349c48b99275326dc1e689cc9bc3337c16b84cb044215f46f0532594124c7e9bd9271932e29ac4d74fa1828e3e8291aca0524e241464df8a4113aa4c3c83a4de1807a308c01d86831bc21bc4242802f0a2e095498f92b10c2e05b42ec80f7001e066410f821c9f4304fc2ec4de1807a308c341845920a2121428b931f1f42215c01d802f05a648d46f085d8a46b215c01d802f05a604dc21c4fa18c2e3e8467685d9027e16842e192351d964c5291ac9f9246a164c1b4805f23f14c7e42c8ced264a4b26502927194061dfc67d5051a0a2132426386e328123e84969505180761a0c82886f12591414601d868324e24144964d2c923d1414634184c9098e3e848e49357263e38ec4dc89b320a226ea938c03d184600ec34192712592003c07b85d90bfe185c99289c514062c8c995cbaf137549c6371940899bf15f466f51bf8c8610e267dc9c517e626ba66fc4cb19be1bb422c9321090a4cac38f872519f6145c3d388ef19da291c79ad3f1140d337e16b84cb04424ea466f86e30dca334c2be84592642121499593c90e3e4eac28b877b1e6a46fc9388857087204f409b85d8a4e33e840b685c308660da499151bf90b233b452392711f6727145f991bf105533b630b85d9026e193a66fc2d728220884265868305ae1bc4a0593f510ae11fc6768cde9afb0b841a08d7c99bf16148f4940d007e13cc7d98cdf0e3e1c949ef85d905a64fda676c03d00761f2c676843902ca00c46f491e8a7eb502c26384c91f42132c24086830b0a47a4a0684f30c264fd42ec540d91de50329d4d417282608842be8cd326424cac9e4872518964ea40a385d89f6713cc7d94df19be22742a0bc2d7282650462be9410a82b0d24706541385ae132c37194090de21a0c8e49322a8234c84242932b0e3e1c949ee802d00124f7c01e87caa81f26fc51f89d51c06269aa06c721224a4d2a7d0c6171f41502e16b940994124b944e29407879a26ba16bc82305ad50165188ac5146d50061c5812d01d14fb602093f3001d4f9e4d98a1b130243d450e53a190824ecc2ec5317a7d20102863c7db04ca1f5216bc4cb0d0608849f6803b0c3e4ff48638c770afa161441e8841001e4f9c42693a10992131c378847f0c960b5ca008167262d500e9a489e8a7ff0e441c6828904814e8626586830442121437d9321005a1c942ec929f046e037c9d493a0a7cf00ec265868310be4ffc378847f280206649f381fca8031c7412285d901de00c29f3d1c927cd4ffe26586fb140e4f941b39106a18f187c01d803d0d0615f42c28841001e1f1c37186a5090a066401790c6a7fb187c1108faca7db15f49f653fba67a25f41db89a8a7f31e9441f421d843a10ca9fbc11908714fb6265868304424fb430a858510824fa49fa85d90a8201029fac0fd005a046424284c9098e192a9f6c4cb04424fb47d880410f7a4fbe9d68a84a7db16149f693ef25614fce0f7832ea7df1a0c22c86ed0dc21bbc242802d0c3a291c02087b31076212c9f7933927e327a49e8858ea7df4d149f353ed8b0a1a0c35a88411f5a1dec9d985d901fa00b401584850dc64fa412a8a850332072c9438a3315ce28e29f5ca1d14fa286a9f4cd1f15094f9e50393e5935e4f941d6897ca7cb4f4440a53e3a6b226ba8d6ca1f136627248d6899aa7c327d44ca89c3235a26b29e8c9fd0bde27a29e4d321278f4f7402053a7a44e06aa97ac9d1078e268a936c593022a163a686cd0d12cd429e0208d1d001d31364d78c4d1411132e41184ca9d2f014c0074e8f85c2265a6aec37306152c3697a92ae8997429c1108459274e15f42c28489090e4b8c5a8802d005e13f426484cb0e3e1c949ee91a7032e4f7c5868617278d2c3601e8fff046e16142be86b5148e3a5c37b87cb0c3e20f42ec885f01be04dc09f93a9161a0234044836701b52c3606a926d26362c344fb898b1d1e2542586cb0d27a24a5c6ae86552723)) (q (ReplayFast.packedGroup 6 0x4dc65208a3d13a628cc7b089a4a6ab20544089355286a0edc9b8543792be07544ca5435930e2d6c4e7543390aa0b3421c843502ea0dc2a18cb5b13894d1e3e184a7268d50be32e869ea85b0e9c4df542b9fea2042a14c95f13e627bc753897aa83326cc57189c8a55b0a6c95652c3a586280a9d9ca07140a2d5c50153a1938a4e4e5ad897c9533184c54c5387933617bc4ca5149a29228728add15b19fe371c4b55385858e10e29bfc961140230544cb40c38b06030a10ec361043a2d129bcc2cf06c210ca9b4c96713ba37544a44d2b9a56192a9b2c34113294c5e5019301940e506c5ab52e3a6fe26d2890c72b0efe448296cc97b034e257a961c829105a1e3c94052c185360e5a956c29504f546d641691b5175e1302953c9cb1656267252aca55248b0cf41a0895aa3c314e42a38802a36b273c59589a0a14f25a43c7896a9feb27fc3998a029da30794194822503313b1e3d9884b2709399e16c8b589b9726841e989ce99df010407c839e9533185c020463f8a86151c35944879b964912110c243033103de75389568187208c2be80c316a2161407b93690186088431f857d1532121c37984590d6a4aa44ff942b258233b69c3896e8c7f088406180f70d6a15f45a8858526d2116498042219046030c2be8489005e2a6424386eb03921b9c27e92c316a2161407b82210c7e4da42c2800f254e429c40d8ced145625bc4c58ed1147133b628f86b50b8a0e5c11b92e28c7f030c54c857d091200bc24386eb03924b0c2c280f7044233bc676800e8187161400791e101851326733888a898b38344e844c1a36a268a061c585001e03dc54c8683098213242be84c5264216fc76384a726ca08848198ff50dde18fc061929590aa336a061c6b50afa16fc94a8a0726ca170c63e924526f21dec3f2864f029a030c1978a091a8220ac94092ad15ce2b1418a8996a55b261c4e783b727254a064e683d3133d3fd62be932101ee40cc54c84a704421bec98b861326f24ab43bd928110793b1e25393650b0a213c7fa8ec68983161400784c123c3208c2be86e3090a13f499086e10d06161407b82210d6a17148198ced23c24d9496c851f072e08dc50392e394062814969877f14114b4e6498b570e5a045c3eb870f0e22098c331887aa3c315f49584f35a83227d2676cced18fa478492244c18d06161426088231e6a003c07b857d2642121428b84a704424b4c9b2839918fa175492286490fca4de2969c57d264203dc81993651532121428b84a704421bec98b861326f21924956877b250321344be8397046e281c50192810cba1c3c3968a04a503273491e8a309e6b15f4523882308b23cd2763c6fb26d21f0c9bc8c21a62e003a263d2b9138a0f4c4cb44c18afa208c34180f70442130426386f108fe1bb49408585001e308450492e320664b4c95b85d9255a03e476352e38bae0e62610cc210baa0e62610d3a118414a062c2800f0dda11fc07b822127664a04309861728514a0626380f70442192c324928102e64b8a9fec24300614ece30a884127434e842ec80f325c54e869d985d7260b093c1cf4c7998f20c3a959c99d13960f4c9594a998afa2a62971d1d300612a6654c84c9090e1a0c2e18d1f861e033c184463f8c2618fc68f52958c2a3eb28a4c5ef13e533b607c861f27412a66676848701ee088498285851046116454c86e72292003c8199294a54f00f401d80f90f920e7c0cb86b2a29333b42438a990dce4a9c07b8221260a4d946698cbf9fca010254ccced01ee121c11093050d6a2a643798cbf08b21614244800f206600b4a169148a56f17fc9925149904640cc22c91489a3f01049228d1f052a200a763c04103de491265fcced044203dc98285851532003c95b93fd008209241cb4a99997e33b407b882304424c142c284590d6a003c8198a98997f33b407b8221260a116435a93651d8e32fc971942da552066ca15c67913fd4b8e22c80f704424c144118ced09124d9476384870de64b8c65f802d0d6a1a9c8a4d2b50b0a27fc9a29148a78f43145405149940225845019149132d4e0e4f8895f13e645244ca4ec781ee0884982936519da4b0c971858508b21ad437b8ec7001e40cc0d887c326f24c5a9b2c0f90c2e176298bd24503c60102763c8230c2a176407c8ec726034aa440d867513fd3b1e66793c699db1a0c07b8221260a161441193651ba61b8c242802d0a2e4d447638ced0d061164523830f00be164c4f452d98d064b62676c6831ba621642c2864919da184c96cd301214d491696c8040a14f4c5c8534ec79d8e217c41d883d1f4e1efc9c14ec78c2a3b1c2ec919924894d9634180f704424c142c286b526ca1bb4242802d09fa4d44a15942d05da0ddc2e28a09264a28045428181138a280c5cc8b9f15862de43c7865d039614bc09a83d51016066452f823711820bac38a800309c54e4e4e79393134150b62c29368a8574ff407b8221150a3eb430e94298baa2a7c02052798f4a49e29b2c0f70d0608842c293650df61214016929ea84f1c7c9ee87caa6cb1a0c23f830f072e0e649b28a42a60b144c5a88683072e0e6418780fb1486090c98254259f42028aa11c1f5065150864e789a1145e246c4b5541fa01225822d1c9d90b4627a2a0ed39113e1506e9e88a06a83328f42f78a1ea7234e445195417a7f62052a09c09f0081) (ReplayFast.packedGroup 6 0x10fc75c867f0d6a171437d81bf0d1a1ca42be8dc5224628cc9e68a3ca24706fc346872920ea319c1b38df1189d37164de89ab136e26ec4c789ad0f0a2da43ea882b224620a25a2c43f1d722d143789314958f26dc4ac898f0f0a44740ea90831eaa20a432f86a10a5e2b1a5a2c43f1d724b2c37d9323135e19fc6e283c5079a281c2c18585001e06cc79b868d168a1ca479289769b8b20ac6e282db1c454d1e7928ac115231ca454853239d724b2c21f931b263a4fd46e2c82b1c463714607c3ad1e4a1ca4607531d887e26ba965c43f1d724c8c35a86f1259619fc4be8a071e4a1ca42c192d38d1a06cc8f4421d82320872965d37b0b8a26f44d589bb13721cb441487d5263a15642aa854f026a4b4c1448208a50325ec19b8994a247153c1f283e304113ae6504867f22463ae43a7868d038210fc0dc91a7236b13d48f444b790e2242425b4c0f981e0e2a891c43f1d721d3c37789af12c246d43bd8721046e448c4be8a0723f70eb416d838aa36b448c415504f869a0d5c49b4e5b83a6396a25bc4b7097214142af4eb99d7228220abc15715013ae6503843f1d7140de1d783b106f637746b44eb98dde258435a8a01135e280c2e2878f0cba2e7c561926b105214bc75c88151026143c39d83e110e235a448c85f50c1d3ae61bc8ac49a1325641a0898e8cff19fc0614aa7a06e2a9c4c3898512e630544aa4aa79a1225a45538a2e9a134fc43c78eb914d606744ab4aa7833a3ae221fccef087e3c0407985850b062a9c1ce4c218bb21c6c1ce47c3905a20a42608785250110fe9ba8cef0d0210fc3e18c21005a16142be934498431dd41878309005609cc1af8d088f8710fc9ba8cef0d021ad43e186f1184246d43ba802d0b0a413a8dac02b04e64184827c57d26a130863948c210eea00b428a85190afa4b2c8da92cb0bb24efca0d9462984309cc1cb83c528ce4b2a3e1c43f26ea33bc34086fb19d2413c3ba85150a3228243e18c21236b17fc8da504f805647ec139830f06d63426830857d011110fe677843f1a121ad49ba86f1209e0fb4a3287750a2a16141f68a8518fa474e197832906c65092827d2cb26f650ea21fcd0926ea33bc37d843f07da51a450487750a2a1464a2c93470b063b448f4443fa6ea10fc2ff904f276a2902827c37728b2515221fd3750df61f0c6778681087e1dd428a8519184316142ec80f90b06129c2a48c20887f15f421f8a331472262c82789a4887f33bc1398d0926ea1ca41bb94550df627a483082570402105435a937b132e20ac1e291d326f620ac1f283e31026204421f81170bee321c3eb4d09a6ea33bc68486f126e22824a3487750a2a1464a2b9459268f176407c8583072a4f0c9a3546984e6515a9b8ccef26ea1ca49b85455a8aa2632a2bc39728ae2822a33d37b10554dc69b8897d26ab299c4e24d098e520ddc35a86fb1a124deca338775005a145428c857d105217fc2ec93bf1052281450387d526aa4a3c3168980a77f216432485bd277d519e1bb8d0928ae519613983969a133424520537599de1d3c3b280f326ea0e62a31c811265151864f287f993ae17bc4ed456581861a34a2580c30d1a1bbc677892128c2030c2b2839d0ff203cc01885d70a3951860db8a84a8bf4b541cb51638c3a458aa2ec7b1100515961ce839701e610141f992d500620b443d88565100551464908720a8670fc41f780409cbb1004a284cef904633bc72e8a852066093ca1984ed09e61c840db80310f9603cc9709304a86740cc127819909e61c8415187ca9cbb33bca198a4106ee51544c680c30d6a1a340df8d0992e228ec51a8a3f0efa19749878b57192634243878e610d3a045c2808e5ca8ab28ec51a8a3f0efa197498786b516ae324c7a68d090e1e045c2808883118e3bec53e5433a86651549c2945b83662a1221fc9e3146228dc00789a30cba2e645cf843f1f32124453154598bfe4ed2a2accef28aa515e9bd8c0aa8ab43e49c2c0c30d19133632784cd0c9933be6778a089f530da48f84cef81864b0c7d48f1d1f721bbc061868d12421c843bd882b078a24846774f1d8f523c727dcc4f31f713ea67d48a08a56f0fbc9c24fa9a56e3ea273dc3bd1cf5514e9d08828a8a30ffc020544f877a2052a26c88711920af27d4c57d1f51512611b83969f531bb437780c30d6a3ea49619448a89706e454254499412291c5008a030f1e2e7c5cc89fd105214bca0d896113d227644be8609150e123c6cc44ef89de0102a19c0c32587161496152fd93f24bf45115309a612281a9d0c78f14054c26a0d93a0a5fb26347b989d4a31335048c4528987320e7414e82529f53161437686ef25124a542b8856b184e03cc0188fa903824d4296fcec500614a262c286ef2512030c961c68d0b064ab60dc800ea5134ab41e28a090d6a4b0c9448329065e0dd406380c11a554b0e6a091892586209ca1d52ad9a8228248c4d309105646249568ac31c1a28ca956ce0d14713ea642a8fa9078a0fbc1f883ed25be20ac3bd8ec50ad601027d4c2cd10aa50cc21c8fa902da0e641cb92fd048609c4956832ea6eb0f149ba5447931a2d6c4ea54458ab22762a21d43514714ab695681f8a883265c4d789c5078e2efc4be543da87a20fa687cd0f1bf150fe4dc89bf136e26a45bc898ea87b1deca1dc9611402280c4cb81d515cd50e64f6855913ad))))) (q (q (q (ReplayFast.packedGroup 6 0x181c3048e1f26a2222a218c6070c12297c53f85f507762052058c21d0df23fcc32a82eb179610c417680b1140d46260e9879b216122361e2938b072e31b41cc8247038a290c18742038a1e19d2058c57320e627a47a886b5218a18ac2ff85c5168a20ac578877b04123ebc0e791db0bfe073c0998e410b8a462405889c4839f15cc42a81cf0eaa3b120e7c03102e61332058ce410d6a195425590930846108453f8b6f074e23d40e7880b111a01240218003092a1a7c10182050cee02c4394880f0b2216844d7894326ea00c40b88d2aa6eb091c6f4937194f2003a839c75320e542761dd909d10293d463a38f51238110c650386b5086217143158b4515e212ac4be900b8caa4bdc72081a7212219e453f887f08c223d40e78fa310d12d1632a90c5104e04d4475cb450d3510c635a90c50ae619542ff84ab12f64b641a68f0f1ea619e439488eb0ef6209c70689c310aa4b7415484cd041616140ba84310396402ca1b507389da1472158c2b120e542461df9090a6a323dc0e7505d8be6417299ac02914fe242452f855d1f5e18ea5e5c6b508b22f2c061531f94fe15742fa815b0c7143a613890e8a63b16945b485ef189238e48e688149f7b424c7de42eb85d6280a989d0671215387e3048e1ea3132a2c0ea82e32311073e00281cf092a1a7a97bc4690e8e19d28c4c31f02664622175c2eb140141de0ad863c9b332d3c1e293a9073203cc3b388228e6b14ac7a042eb8e6a087495486b50f1e3fcc17588291b322d3c4ad8dcd8f1e49cc5cf8ac316f214bc1ea8135007222f483b81dc9b3325bc1c2d0591a062d845c78b9f218a2b0c133850b022e3b7a175cbe505da4aa42e28b99173e2b0c29781cf03aa074c3c78ec3070a22fc5f982eb10150e1609a852f03aa074c01c88e507ce0e1440542eb85d6009c11f8dcc870b0ba41c28d99088e2a92175c8c1117e0baa7f9c21d13fd2cee42a8aa782ea2cea39ac21d25522a9c39a8a27130e25ac5c88f0e9fdf069c1a6867908c23c3c2868ff325ee1e647f783d726253fbe1a68887123e1d3401191c705be3fba989d0670e9a247c491888711063ebc1da8420a5ef069c33c84610d361a74414882b0a5e04d47d18d988e6b1cd450052bf826e05de08c81768e6b2a9c5a787349cef20a45cf852f17321f145c48ac3026a0a3476f80391bca23945de83e68e6b087435a857d17322b0c146878f10522e7c2978d41255217144ff873512aa25dc4bd8ec3182a39dc1e68b89117e230440582eb85d6000c271870d0e2a1cdc77d4735851a04d429787c50e6a256c4af888700720f4c5c48b6f117a01bc7f581dc8e6b1f14146852f033a3c3c0d387349bc33bec38a4aa7843a1ad46f08415154e28cc5158a3912de4be44c5882924e6074c0ea92bf173d2a9e6f0821d0d6a2a9a475c8290d3620ac761844111d611aa178cb8f05e2202a95fcac30a5e04d40ce8b26954f2a9c50151899c3e0822553d2a9154e25a44c292bb14492a9e3c78aa7255227fc3999059171e1c3c11b880b05e20dfc4ba8c0b87da0e5a553caa7181625a44c28a251957069c82c4c0ba5521e3c6058cab12ce2f144ce4de1843a4aa435a85c5231237845198a2b14724e2c4e9896f25ee4be44c58b99173e33b41bb83d50f8a3c3c29787359d8619e439a88bf1182110477d84e3154937862be86b5043a350495f93130f1e46241e292a91bc24cd44ff8cab8e6632aa6f0c21d0d6a350495f91890c56378295fd2a9144e273c4c3896b13e650d495f83b7034e16341824de19bc24c4e4c289cd16f628926f0c5c51bc148ce91989410b6a275a950d22d065537c62b8803099df26ac2d489ac887f0d4c1aa8934843b282421f8e071be210fc10e8cef06b60c2434088229eb726b45f989c2968b14bc104421d9be22d1421f8f5b19de207c42986f126f61ad4a3393b5078a17fc411872915c2087426d8d710e1a19744ef8a31173a286a10ec21d0bb135c651b8a1d1b061f52677ccef1ae13d6e5a28cef087e1ad441187291eb64dec98687d727ee256415b89a89eb7207c42992cc9d73268c4ab8d89132137c65a28cef263d313e627943e99df10fc6778ae101e62d143ab9467078a0e625a2c43f1c0e10fc3b08cef169e35c221fc43f141129be2fc85f716dd10fe5a2843f14de37160df91e694df4c745a2843f1d7229bc37d4ac7813a003a537c4ab158e281c33f8a6f0ef637142c1868d0e3e07040dc84ed006237c4007940900fa41026f8c82725c93716394868120ea47246f84a6f8cfe1ad4415882907be0f845028a6f0e524b0a563d467140e4ed41f083df26f612ac35a8a05262629be40887d50a4a141c3168a6f1eb510fe5a2843f1d7219fc35a8dc509561bc49508ac6a6531a04184532381020c42950d2a1264628cc51e8db113494c8e99193d70a66209c99489a30f0a267a994c2e11caa4b0c3948f011022040c2be93290f0a1e344b489f1068217dc7aa8a80a65325b49ae8a30a64729ac415882912ae268c4cf83df1cc239dc991881310221f5429283b10a0e35a2991c99f13461ca43a185830d1a07040dc91a7001e13b40218031020621fc76f88692597197c34d4ac7936e26ec4ac898f1a121e1488e8809158d4a869bd932922464dec9da946714d626844d1899f26ce19746498525206d448e4db895913724a844c74dc5968a) (q (ReplayFast.packedGroup 6 0x1fbe43a848b035e02c444687ef0062040c58a8829105a1e6c1e28923168a37044d64b458caa3d445b387491ad22d123f7c257162a20a4416879b078a1fbc5a28b2313863d447f74b45935a4f344d447ef85961fba43ac65509160bb40d780b10de61ad44d58875164620b44e083c512470b3c3f7488d8ae2387a43ac9d728c2276c57192f726391fbe1b388550869122e10e80b10de6122c4f289f70b5228ac9988a330caa2eac13486ff035e1f3c58a882910ea1e6c5108dad0e9a247c491888711063ebc806448b843a27fc50081af0162122c3f789e890eb2f2c416907327ad1fbe35a8655162a0bb45d5819b1ea22f2c5b390c5105a1d241e293cd23964c7483990ef1391122e05881af0de6275c32a87cf0d6a2f2c8628b15105a0f148e590730b460e7ea30888d13b50e163aa915284b72e645cf8ac3051a14bc761848f026a222c45f88c111762df40c581dd07ba3bec39b825b0ced06be2be81af043a4aa405886f30d6a17141c28a25179a27745138a2b13de2e645cf8ac3051a14bc24781351d86082445f88c10bde2da440a873b0e7240dc2718de0870b06bc10e92a901621bcc35a8385146628e44f289f726622e645cf8ac308ce2e242d48737073d0e162458a030e662d9c1c289de891727c41c289f2873f0a349368ede839f29fc43a8905002a3e5a0d7c5ff01621bcc10e81af0e521fb43f78cbb039e15f451589ef28aa4bb20e7c1af0ea632ec3aa87ef0fda1ca41cf821d01621bcc35a857d020617fc2459455039e4cc44088f252755073e69581cf102620441d79461168a286c5aa89ec968b181c30485ef0be64f1c4f841af9fe606bc06180b10de615f45a28d2b93ee27945198655175616a4998826908ce1bfc3e78d2b144235447dcd26d1b4934ae4fb89e5146619545d582690dfe1f3c83994090062143c0818da4981f05c40184b45873e06bc91180b10de6080435a8fb91a5643c49d58585001e1ea40908b450c0e38dc2f785f313e225ec86288871dca2dba5a2c5c51436515c16d8b45181d43c640a881104d6476a695d223018641cc0188585020618ac2ff86b521e2003c3d481671a56170c4be82db1016303c32a83dd275233ac4cf50f18b8a25d44db800f1dca3d4486287a916de2d140908af1110d3ee60d7839f016243c42c286b50de60bb40e7941b2446003c0d8830906ce4d623d4cfb90f51515e2d18a1b13b627b400786551ea2119c0c08b67157e1d240d588b524da220a0e7c9ab135a4eac4db8b55039e2052911c00d2445073e3a385a3135626b44d989b708ce073c2cb8113239943c62c285ff0b06030c83980310de6003c87887e50fce5156324864f02e2170a878cfb903621bcc9d681671a56170c04090f08f5301043d493aca87f215456951db902a20443a3943f0c0e18248ed8b6b07624f1c4c2543f93662dac4c051db92ea476c4db54359ab2262a0d7c0b10b060b2c8f481af048a09ea25dc015097550961b68175087950264f2903913ed4d864db8ae313994cd69b089ac873f17fc1cf8cbb01e63082998ca3313ca2d544fb51db995e4f1a1cfc583073e093c8f4439f8e421c943bd85d710560f141cf518da31a00c2839c57120e5454e165824726613ef607c83989b333ebc31c4b639c1a2cce1ea8fbc8fe307e419342eb88fa14720e7cf511fba431421840b18afa02c203dc07b001d02c6175821d0df202c40e78a250fe2366441647f18fe21d4c276856f018614723f8ca3313e212ac3e79409139a1fc450d93910b4a31245b48829105a37dc3a3874905224cd23f8c85523b62ccc3f887df105a454c5b14b3390aa15cc8ed86170c262ccaa04cb2324ee26da0e7c2eb26ea073a9fbc5230d3549de9eb882c911b18dc31a8faf110e240c2ae84690a1219d20e7c21d13fe25840e780b105d6223493b89f6a7e32c546b4882ca4ef20a43bd93f1005a49da9f8c9ed10521e647a88e41105a402c4d693d7878a472a805ce371ad1223644681cf0caa02c410e82eb0df220a43cc8bcb20161d4c98fc4ed0ade1472989c3b11ad1402e25586b5140e20b41e28f511c82402c98e91cb214726cc7f7cd691b5717e46d5488d839e02c410e82eb0df212ac3e786b5231222344fb89ed1fba3d4458a882d07ae297c4438903263d223620a885b0f9e20a4446877b005e1d4c276856f2146200c1498722839f02c410e82eb0df215cc70f8fef06620d4c0e786170c26271442a8573105220b43bd83c527e205cc76b843a9fdf0bac10e86f90ae6387c05886b52626185c3098fef27ad4fc665d92dea7af20a4416877b078a27140208855058e454c21c4fef8f9e27a4446c4150caa1bfc4168fef1c822232989c21d05d61be40589313039f15cc70f88290ef6073c4e253138d6a2c8c8c485731c3e4c4c4fb89ad1ea239044148b15105a1dec1e283d714be29fc0818cbb006237a41cc824701f64dc2989c4150d6a19542b98e1f0dfe1f3c9eb8e41111a4c4a9ebc6b50ae6387c3e78fef882a462432a86ff162a20b49e6888d911a3fbc4c553cd9ea23ef2058c2eb26ea02c29dfc15d0b6642fc31e850523814dd63a88822816302c450053519c1620ac141828d0415476e2b98e1f10aa073c3bd87e90f4e1ea44158041078a05b421c4e1f8ea6030c83940b192c202c47f9821d0df2281c4f48e410d6a12ac4fe91890caa) (ReplayFast.packedGroup 6 0x2c43d288e70c2a20e2473c0b10f52210c4734e6d816239dc3d2884b1cd939de0588ba10f5202c43d2912d22c620e441d861f0c2a01042048e76a25b02c43d488e7909237a23d4c8e7016249e40798a850f52101c98248e791ce02c2061c57d0185313e2bf800e818702c406187ed189e1e94736cfa31076458c8964c4f81623afc62780c30fda1d4c65d8e6d1bd1418604092f29cdb03cc8e58f6b1cd93ee68b1917a818702c43d280c310963e8c3d48a849f470ff430f883e9ec744b441d40c3989e02c475f80c31bd337a45034e77a67237a6a0d93e291cf1e946f491b50e3d030e05887a5018600b4015918d0e3e093c8da40c3816249e41c280c301621e9437c931f006237a44734e6da2c649fa6ffc99113522bbc4ad4dcd80f2003a627c0b10f4a18544248838843b195410e4c218f1242c414087d69797118470f4a998f121f447368a5e91cf091c62793708f87019c539421d9f460a1a058ca09043a02c44ff42878caa2af453986748163280435a821d01621bdc37a84ab15321f0c73b87290b8a30849bd8dff1b9a28142be937b0caa2f2c47387d5050e17c43168be513e5373635a80b1043a1bd47dc8a990dee12ac73b8c2126f637fc39482010c563734473cf63004a47043ea88e70a46156c220917f1205373632a8f271b9937fe32a8dfe98431ad410e80b10dee1bd42558fb9153239dc394820114da040c8308c2117971e147b18abd23821f5473588e7035215445e54f638f0a2af48e087d511ce06a42828f62a0c3195435a89891c4641844c086770fae374462b826121424e9a830c4ab0d6a18ac830857d12f5418632a867723821f5c3ea88e708d209847b1c5231d390a1e9bd8201050e4dec4c48981130e16cc4bd858f171240ec3eb88e7276a2b0c7958f411d3e23047614e7790463ee26ffc989130e1cac33b819b0b0616145588c57001e2a8611b8aa0850f37fc20a89e91cee239c62b8bc1128e25342d2872b170e2ac45f28ac3150e428423082871ec539de4a78a37069e39da6ffcdff1782270c93b89f29bff24f493b894c8b6726042d9893698bf25d41a7893a989f091c83047c39402308410e80b10dee1bd47dc87c306da006c35a8c5703962e443c28c5f157930860588a048f8728044e2821d01621bdc10087c325521ad493b8a028f873ee405887c318992f2e2208afda2fe2dba3e1ca991f72087405886f50dee2814522817110461ca43e18afd139a26149d489b706920e8416d82ff00be37fc08f4afd843a02c437a85bd0dee006c3c286b50faa152c57e47c382e200b42de801b01e630842ff86130c2e313c1b287c295fb1ad432a878517962bf2627d04b00820ffc8e54a999f722a6410e80b10dee0d9c35a88230e5242ac55e8a0095333ee40588a99189b217440f4a998afa3ee410e80b10dee1ad454c937b2552208c39487730cee066c8f38c4f253e002407d8ef89533087405886f71f72291454c8c4d278f06c45424c4da3ce31342ff938b8b06208c184830f043e01f408d9331801e176438d8198953300b4411802b01e6472c8c68c21053a2a6298ec5bd06d602040b88ccaa5db208c979808114d937369bd8a3113a228dc6e68828a4ef37345f24fb99f72282291fc8132126202c1dc922390fe061c45981aaa3b7204c40882670bf23cf46f08b6ea2a70bd433c50f19db2287a028c06300a143be4f785ad129143260f1923ea147160c2c290c8a0e7093c0cc50378be62042806ca0110a227fa805c349126d3ee67dc8a009fe704741854fef927624f457189509f7308744ff80b110a13e5e4fa8ed913ed21465028ed9140d20864288821087a05bc3b34e1f96de2e4e5c988629bc311846e0c80b05d20b9c4314d2b85be21a2058c0b114112dae00082e7030a0e2c1c883cb01d12d561498802968b0a741cc46418c8205d4861492787de10e212dc009011106be1b381bb045502c610e89ff140206bca2986b5043a02c437981af255208042e289d92572209c12d8a02835f4dd40d748d1935e0b6c4be439f93660b6c4c041af835e0e7c992488d82220aea3f7c23f09c61c4a245c7490cee099c409439f8afa1bfc0d7821d01621bcc3e7848b111a0e7c4ff86ff111a19543f7943513791fbe37f88d1162a1fbc4d6897b05b60eb47a88b6b1dc620b47298d69117e0454085830303424ffa3f7c655162a16a42338bab1ea22d9c41687490fde3fbc4ba48d19356275c4bc8f511dc642449f8488d93be28944f88a33130a16a47729091105220b4148908d16de249c3ce85310a4e30421cfc9ff0dfe1bcc3e78655073e27944fb9331131616a42338bab035250242878fb8873f195437987cf0d6a22342d190c5162a0e7c4f4882d162a3d4432a846717562d9c13493cd0fde4c744c0439f873e275a446c88d24ed21d642a92dd072e10e42b5824d22ad1fbe405874d85ea164a245c6ff035e087405886f30f9e122c3f78a33145627944fb9331137a195458a8bab04d220b41e2938b1ca6248c4688a211b5a1d323f7c48b035e087405886f310ea1fbc4ef89f1136e16a47718829105a0f1414893a907c2248c9c88a1b0a9a205243ac2ed0de627744f789b5105a2c8c1e2938d124628646d6931c8fdf122c17681af0d6a21d458a87ef1ea243144168b4513da26b4771900a968b20b47a8865516ce1d249e6931d2145))) (q (q (ReplayFast.packedGroup 6 0x87c99493bb2636292c18c898e94f32bfc53c91e7081a0a749a54a79a25a1ca4736457b8cfe00f401f87bb09e6405441c87270bb221043948681109a08dc06f83c5274a39b44de898b13a60b6c1d08388814b030c052857b0e3a15f4503877b0cfe2a1453c8f35275650748c68c930cba2b14396909894f32044394868d03724d3205ec5c121850296503857d0e3a46b4378857b01621ef43dd867f018601048e9915f0d1a3ffc9028a790e4a13b42c285d7001e06dc0dc80311a7a02949d59347227d0296a0b83fd02ca052c219811f017a02928e9c40b107a217c2c1858519d612a400785c1003a134489e85790eb21a340c991d2a35b1c742bd867f01621eec3de80c30df6160c02092d322bf3c04667c71701de17622bdca070162030c546871d0d6a15f42bd86f1199e4ecc98c8f35283a46342f792eea247448c4db89bb0efa26e2667c0b101862a342be8ccf1f5a030c8fe80b0999f13cc393871f046e1ca466783c51081333e40893ab270e176417080df072515ee2be80c30e3a1bec2bd941b0cfe2044394868d037e4d322bdc0b10e3a19fc061857b0afa3eb4546885f107e44b43948a4d27c22da48d6457b807e13cc49487270e3e09443ac800d0af6129c6674fada2be2102683c65d1a0d24a62798928951b4a64420471d940e02c406186f50e3a2a3437b8fad278a15f4100893323b620f4152935ea3b718ac2e291db24754f1601e8541099a4b1c8bcc11901f93eb6058871d107124ce41e82a524851fb627989328e3b281c0588a8d109a15f43f680c30dee48ec38e881b255248ec31582010b8a3eb426d85d923b645e489887c700764f128bcd24b22f2210291dca31144a273492b89b68e3b02c4546884d0afa1fb406186f727be20d431582010b8a476c4ff87bd0ef61ad485881cb0b06010419490632476089400781990e3a3e828edd1db288728a44da89cb1c0626729efc0b1151a21342be87ed01861bdc10093dea86b04ec0a280daa7bf210431593df145226d44e58e03133a50269259178a7bf17148edc65527be5024502873d17de470483a8f250a16476c4e15409a7be26ec4d48a690caa26ec8a18bef102648fc8e053f1a66e4f7e408881522861cf41d389d0a4ef20447dcc9ff18531cf45024a8d940e030c2be8a0513fe506c5ed4a4f859210ca3f6ca070d6a030c37b87ed149e02c45468541106a1dec426862b10364aa401f803d04021714a088813150a03f461c802b10161c3c12a837f1da226d46149276951b02c406186f5149e159c42687ed10364aa435a8a8d1f72493e2b3803d0a924b1c07e84c30232192a546ca3d146628ac51c877d20762f6426d8a8c9f73136c7d68813139a0e9c4db4fad902630e4386877d16f726ec83a89d0949f15f406187ed1036281ca0d88108fdb00f406180b10f7613cc49987df805a03f22b2c7b307f620fa061c0c30162293c3ef861d0c3e15943b280f3008210141cc47df8186293c0588b7b0fda15943ef92d5107d2dee05880c3149e458c3f6c7ed0ac9293e06180b117ce02c47d6861501861bb430f861d0bfe1bbc2be8a07135e37a45bd804104fa293c4fe941b13b2265c9e6881510220f6c9274fad818602c45f380b11f723eb28bfc5ef13e13ee605880c322fe0f143778fb927994f5e4d6943715e626529e6d007275325849b8c341132d49e63d2874f225945fe05888490afa212c6f4513f92f617bc4c0512da5c2405639087519ffe1a320bfc7511741030e4ff80b102fe030c30a901507e63eb280ac0b102fe030c2be90150ae61bcc42586151f5a0f1430a8b3f0c9216f46969006a02b185442592950fce20e2061c17f169e15f406191b514052dee02087b31f3d1a9e1e2883e82ff27fc058917f24f2030c353817f0df11a9e89f917f0c561a9c5bd901505da0ddc06192a90d6a1714100912d140e49de5c7873320b2340c91fc50b04ce045c79e923f1c8d45fe80a9276a27f030c5014b7b816249e40618b7b02fe2dec379917f0afa030c35a913ea2ff3afc0584b7b8162030c95486b50b8a45fc3158a031d7e27fc9b889e513822dec4bc5371a25a281c5ca8d03171e41642338117263f099c723517f81623afc2be8a4f018645fa485c73712153d0e5b08d03171e1ccc82c850b022e099c1cb8b6f046e23ec3878f430e2544fe9b88a07263e4a5c89f53719472261c4e7918d16b545fea0d917ea63f1ccc82c928f25b246bc4c052798162210c4249277818615f450191cb93fe46d6a0d912ca31b452451c517fa27e510c5b089f71766279289fd13f145544b65b08a069db724bc4b546a79db6207c76d80c301622a24896817f8ae6185426686a70b7a458c0bf802d0232309a896c57d01623b6c54486f90c2a030c954912d10721f9c353864f0b86032c979512d9016458c7d6917b26353e8e204883a9ec7272c83a89b49db702c44218849151315f46f447a9a6fa4eac94b91490e6641d44e191af1391030e05887a50f521fb454480c29cef05cc3274a8981623e8c41c861d1ec5030e05887a90fda030c65d80f31ed61e9454488388bbb10142ee40c38f521d4439480c3140e39b69dd93de91cf0eb476d47a98afa02c43d28e6d0de61ea442582cf100639dc4738ae90c3a15d273bc02d005e49e2574c7a51071239e3d2884b0c2a2ba48af883e8f5302c45d087a91bd2) (ReplayFast.packedGroup 6 0xec9e1525d8dae2e6a927c6b921890a2e176828a83af19840eb51898d7a46228e3c00d24b9467e32e926a843f186c10f41af859206ba72cc2db275d343e1a68e588e6b0ddc68745659096159227fc4ff0e6940b601f919e9e8313fc7a05003826e40b2227c44f200544a61b6912889271afc8e3828703421cfc7008b6f0f0e124c431523b8eae1a22918c1550c6d075e3c481d70d39485e3c48f9b0d3947f63c38a5e8f271e4c0ed8ae6a3d3011c9ff51dba552202a8e9c80719aa15d28d6c467135546768ce86c90d8225b28cec9e30d8625728c9d107037e08d411882c303fd457e28a868682ef193c0bb85d8a27f06e455b5139a7ba3ffc39251318dea21027f3c34b1fcd43c65108a19143643c45114f979f2e27ba044c05502360222891c9711af2255a873ca95061533964b28ce5126942664ff897d12c23a9c5014c6981022b825e5cc691795409e71d89749f5b0a840ff4f37947a1e145204ed194521e145164e93807a4f2a2bbd3d9145914d629a85110aed39b674b830a999f119c4f34bcb92be2ed44e14aef8336439a462c193001d1f0e19f8aee8def4e644d64681a742282210ec9f30f1e27e207ec03d005a139c07e41b780de1f0a045c0c3043a1bdc4628a79150a022c80a81b927d21f1a045c08b0162030c10e86f70cfe231454281b70ef6160c86586b50b3600b466785d901be207c41188350e521a049f482550332072c5e58a0512c22ed44e68a7d139d2f2e7689440836f1db40db868c918b15f404580b10186087483286f70cfe23145e586fb25862b84340876b192e0c3c2ec8c27010244f429e80bc979721042c2858321962f2c0df86f50d1a1dac64b8c26918b02c442083c50186022c10e90cb0d6a23146a088230e5239b4502896125b63a4c32e877d1ab22ed44bb4e6d936e26ec4dc877d1cd9231605880c30116087442083c50dee432c37888c5135e25f44e2859b01be2dcc016802b184e066c01f8a850dea095479b81989cdb26ec73689589d2728dc4c38e93139d37fe1e38996999f150427c4c9790462b84340811b061d2a860df934e918b26bc4be8bbf13891bde06186f7043a1ad42c28583255223145e589af1406281440582e1133e2674542877d14fa2ac40d88aa09797003c1ae8694918b26bc4be92a91ab11dce4e88bad13951c764e7833d13411c6e500877d14091c5e3b988228deb00f49834417881221021cfc40b1081087604580c3043a381c37b421d8116381c04580b120ca02c4045821d0f761ef40208823199e29b213fc717104509ce20f842104fe048c462421d811602c486580b1011615f406186f50d6a160c2c28841043a208c536800f03624e2a10eca47078a0e7c52589af10461ca4536810304e60872101c50b04050e7e1e285850b06208c3948a6d0ebe040c16a89af043a09cc19883492146260c4c2801b0caa105a10ec9cb043a2732139c10304e6202417382db073e260c4bd86770cea35447c18bca84e7202c13989830caa261220bc983001e19dc0f29230843b270c10e897684e70e8421082ff029a017c08f80df0bae44e41c440a5938a0d244be408b818602c435a80a50c56022c13986fb0956105c51e8a33137a25bc51c92cf0efa197438d89d306a60adc77a87d717b249ac28487310a46156c4818905110e29fc1e58f30882f02c40618273192e029438e808b1f5a409c84c877b0d6a448c5028dff28424864649841706f244b656289cca24716142c18a79202a44c49cd938921870d7c05150158a822a142ec81b927493eb664b871d014a030c139808b0cfe02c435a8fad202a409e35a877b0e3650ea64bc71d014a030c13986fb011602c484c85830b0a20e4420884d078a325c6ffca0528421cb483a89cd149a37fa64bc841078a409c84c867f249610248618c970e5a41d44e680411a0e136c9274c9793a2003c83a81b9192d430e61c8a3712d636244e750998d6a3eb2813c67f0d6a3eb441c884d202b4cf46a0934723253eb689189b7137625644dc871b0efa1cb4736cbb5135109ce50380c3011609cc53c871d0de2029433f80b11cda06fc9d293e90bb215043e34e6d8afa26bc2c191e91cda467442687c70a76336a736c58323d24eec0d98c9694f300f401d87c68e37213459f44cda42e204a139c71d011619fc0588839108209cc26681410b06161400781b30d1a4b5c28a8c26899b1c741398aff00820a7454281b3033109ce058871d0cfe0294426808b007a00fc2068a8503660794346819904e6095210fc84d204d022e058871b0f7a029438e80c3043e1bec53c857d0cfe01042c18585001e457c34681b90b06161400787bd0ef61a340cd8fff036e064c39284ed0bae00c40b384cd109a20d46a0814b023e017c04580bf26a6192c98d854b060226244aa8ef512ed1c6e05880a50e3a030c10f86fb14f21c6c73688391082502442693388e3719fc01d90150d023c0407785830bb2161438d924b2556003a736c0b1014a1c74061821f0df629e433f8839108221341e2912d15fe1ca434085831cda16149d293309cdb4eec4dd895912ea26a466cc3b71b1129e63dd84f3249d15ee3dd8cd8843f281c05880a50e3a19fc2c1857b0b0a087c3de8041001e06cc8af868c843f161405880a50e3a19fc2c1857b1f5a21041e2912d0e521a0453c924b25ae003c38d81990396)) (q (ReplayFast.packedGroup 6 0x15f4501854d140a432c9804d8f9b1e18ea7a1c57d0a9a4ee481292b0953f11843678ff120b1153654f857d0a9a3afc6f4454d8afa2a7c75f84050a9a3f8406185c51402280c4e2941b140e19745ad897d236a3d0c4ff51b58c3e18743b193c328be4ef27a1c6b91e8545be50d86c513b515362be8a9f1d7e291c13e85ff13fa27144ec941b140e205431b83b902aa15327c3cf8713be1b445124fe1953e3f843708b4715093f8654f8ebf0afa37a44ff8a03153e10147f0857d23693b6e76d89869b5b52844be4d919356451432b8baa953f2a7c2be8a011406281438d86bf14fa072c980881f106e20cc50086bf140619748b74d1da01e15646d686c1092253da0f8c1f113fd2a7e6c88a9f0f82187c30e89af2a0607c468e55039bd654044cb81f508124e7aa80c2e1101553dea5d863a83e3463c0f88a849b2328146c894fb1b2253dc35f8a00a9ef25f450184051b22280438d89c50cba29f491e8a07103e20cc0e5916f972245ba6b7c72f1add515e2be89e8a2df1f5c3878da38552515a57ecb870f8a2e242308a0113fa1c6c4e28bd9219a403c2a88afc9b232a7c3e094f71b22463c0e581f52636292c4cb831922de26ba6c8ca050f8225f45018da30dd636426d1cda313fd53fe50286cb13fd53f650e8a1913023a9c4b254f7953e53dca7dc9af12fa280c87a8a00a9f3278c5b38a28a87350e44fa54f78c3a187c68ecd1d15092a7e2028a9ea97f52fc4ef86d714612a7e2ea8a9f150953d601d803f28e231daa79c2cd0ffd53c61548424a38707b48e154ef907e53b63d894a8a9d7094c77454e9880e0e62a73d4e313fd539600d822ea9c71ae450054e186ca006c9f954df80363bf2a6ec6d312d9536e32a89fea95b52b44204e798de239e28c3d3db230e24daa6cca7902822102671c36d19c53b9e3968a068ed71dac411415382a634ca55dcee715763d028dbd1b71045535e28585050c69535651c86571455534e7878960a9a3007426954cf8efa29f43eb826122ed375e0e08dd6a99b2f6c4ee54cb916645da6e8c559218e1b0432a92731ba21a6c1408b6f0922221aa64c73d13fd531e26689aea98b221c74452f3810a4bcaa61c35f065553061fe84389d5f16e475754bf8d7e1b144f154bd859606ec11a4bb18a962ec27c3c6b90d8a2772541ca831f0d52ee0aa9004a9731df450154b786d6319aa2fc0410492517aa5ac6d713b952ce51e86cb145508561648433042a09eaa58cd4105fd52be077859aa95b20e41fd885e9ec7206ca5692eb18722aac7b154ad947a28e481d8a2aa957259c1a0899ca773212c6e14f59a77226ca277c4ef001e34740f387bf1eb152a60208fbd880e3ef2a53cfab08061efca52cfbd008130360b48c0ca7374e6c02054a38da21b4c4ae54a1925e2582a4fc49f099d44c63df9130a93b10247d3549ba22a0cbaa4cc61d1605525e3dc8d90a92b1edc3f6520ba4160c2aa49c7290d0e206aa48c7b90e4d34760068041094a1f0468e548f880a4662a46c7bf09461aaaa45cb47008152264e983d31349521e2a185470d550a6614c82950d5952164fc8a3f147628b45b889e6a9070a6c14f86aca9034264502546ba8d627d2a3fc46713b151f623381a712b951ee12387550e4151b682c946ca8f3278c3bf89e0a8ef37bc51654758d522002a39c5410a7a2e9a121c243073951c6a348aff15521ab2a37c77f207551b66fa89e0a8d71dfc4f94e159c2a288aa34c6b1224a1aaaa32c5410a7a1aaa8afc6ad0a8a1ac2613d1c71509144e2ec8c270a26457aa31d44112a1518632e870ea8b310ac3275457846e0a9aa2ac26f072d36360068d8c950716141248a82a8a726d44db89bf13763b644de4d9b9b362a12a20c94b129e3b644a4533da67a2732a14cfaf08414f669ec8a28a8430224187541d80da0c0aa05c2c707ea10d2a04c02d00561de210ec21d13e10cd619a8bc6a7e70b140f4c1e904651aee5198a2b0caa1aea5a2cb450739201e40387fd05320b429f4c9f712a2262c515896f1fce27929f0c8151026463439992968d771aec55f53df858a08ca9eec06d0171467601488f108d915e626b84d50a2e15e289dd19d146225a436d89de868f169c1a34b7fa85227d21ffc3ff22750cce1998b7ea7b328944e58967144e4d8e3619362a7970b944344f979f2e27c23b1c7630ee11dd6016802b0ee94f160dc9072a78700ac0e08ab8a77b00c407992889f130c2418581c1010200c2360c6c11f114ece1e782af08454ebe2ac90050fb54e864398b6f002e068c108539b8c3e4e66203883c9b9f1d0c6e741598be2056431b5077a0ee29fa9c5c2af0fad4e2696a9353008217762ee80fb1ed54d4e07c9305150917763de824d0bba13d4393534d905a0f14636534b87a60ccc7064f979f2e27e29a3ccbb25b94cf69de89caa67308d4118829503fd4cc60ae815b00e14c660e08fa8a60f0b844cd528da0ea4a344084ead93963ab44a452ef900a30de61b87fea2670fec89952e18efa27ca96dc74f25c14b4e5438286a59f14642bc52c3808245ec9f94cd18b7a15cc668511180de4442955c74103522af2852c80d255521f63cb887ca05f3a148174e138e56429205ac5b50169083636e820c868f0d1c70952ab8b12506a2e7c5b50b9d4a66015940aa02b00f480a419d904a0672320c6430c81308635b8c20a4d7) (ReplayFast.packedGroup 6 0x36b449b426d93de25ec4af8bad0336479a066c57d0a2602f40918c0511de17142cd8041081621043bd89af13d203341368a1d144e24bc4c3922112d62a744a68e1f813e530a136c12113fa09b43658b87219a40ec55885511e8208ec70d426d8816387c4c1922104d9387e16d83a11af63ab46d68966819b102c09080cd140524be497930b12d625346d6c1ed24710336420877b13fa03349108eb513fe25843958bb4819b27fc4be86cb05b6378c066459b8afa144c05e8123180a1efc42083c5135e27a46d68dff140609b675a89ff1bd64a444b08bad1712118415b826d033e166a6ffd3c723cd36b650189ff16e236b44ec8c2783da49022cdcf311c3d144e0918c05140a048c47780bd2262309c020859b1496144c52a459b8b3627126f3c73105661f5a2cdd0c3024623bc05e9131184e01040908de705c24c6c4cd89a10a262a144ab81b90a9a2a7449c830f0102166a2a6c2b70db20f141e48379108210943bd815b0a99379e4cb80bd184e048c4778c05226201048618dff024230cc0e58f830ef6466428989fd1bce25828cccfe122fb507c4be50c3817a26ba7c1c5832021144e3728ef71f06144a7f0c6e5295e144a7c1c0ef15c1379e15b8d8903a23bd47988fe0984f02f46138a029b370b846b34c69867a265a613c9ff0cae1fbe6cd89ae86df26e41e389a085074b8c4ce40cd8e5643343e287d7050634ca05ec12311de529c0918c0511de15f46f383c5080e02f440f88350082348428f8c2706de0334502436f8afa160c54281b9156e0c3c184867f06e631a434640cd830216fc1b789c5019a280a0c0c6d70db22572066c97d149600840668783055e1f6c211814d209627f42ac815d127d0336525802113fa258415b8a9d1b12108c79883b3029a05548258a5f127e29fc3978d74817b379c20388ef22fa048c6028a050302379c20390c3233215f475a87ef13fe4b542508a03175a43345c3819b0a9611641878309017a033406784d08fdf048c6028de7080e430c8cc94808303048c60281811409098639b8f830ced06064ff91a11bce101c86191991d6a15f44f492d51406128428f857d148e0ddc2e287830cae1cac5d68b871712066c22c8461061e0c2402f83731a3e03342688a850a9606043ee82610b2227f42f880291106240446387eea36b08fc38951a18246379c20390c3233223bc4ff8eb5078a49fc5018a4b0e56128454286b30396065c8da8549234226449498976a36b175c1ce51a18a9630744b0519991de1bac59c51698336017c187511383ce457a861c57d024630144f4929128fe27fa812c46315013e1675a94dd14513ad636c8eb49bcf048c42087bf11de529257ecde714521b444f14a6593da299450c4a89935a16944d948ef95fa15f454188ef02462a2257ec12315fa1ef447794ac95fb2a0c477857d02464ac4544c5651bd123be0918ebf1f0a2a0c57e8a89149215f43de8417219627a450289af138a265c4ff8a0105c20f1c19e831911de2a12249cb51227a124c8b484ce91df0f1c32a833d007600fc47793ad23561ca40818c1b0cee11a47c18d59299621fa7c2c1231d7e2bf43de841721962a0c8cc94f505420a742c186b323561c8408187290d6a09f401f89fd140a26bc4e28997094a0cf4375896106720adc8128c1c9e8726cc4cd83c71391379e36594b495fb2a0c01d8123140628144d78afd14021afc53e81cb1bce102487a886112f9379e50091a11405366ea80899695fb26bc01f91990f82102415089970b060b848088deb10150a1e35f85a50e562dc4866828715fa18b45434d8f94361afc50f4cc7998e2ae25eac8b103552a2601d803f0f7a1d5c9f748618b0a187619490c3065d15365da8ef50e6234ca249d13d24a10f6e8028a7f0746107a0f8c3a314fd07be15b91128247187c30e80410a9a17742be81ef07f6432c0918a0727ca0d6c6cd41238a9a17742be81f103de432c1fd8a470f7a09f42ff89fd135e506c50389970246363c502412385c231244088e850c6a18dc3948d330e420f6c0918237072507c60f793b90afa153486587bd0bfe27f4502941b140e2f5c4ec8bdb03e107be2be81ef0a9a17746f441ef8a9a05fc2a68a8903de381c52441efa8ae15f45448a4717aa27142a6886103de17fc13e8a05140227f44be900f06920e8416d8b731bce0bfc0cd8067092627fc3ab93852475124e32a849297ab15342ee89ae90c327144308a050bfe15342ee89af140227f44cb900f067a0f1c48d8af303b21a5c6ac8bd490c317fc13e854d0bba26bc5028997140227f44e2833d078e0b8448d8af30636403c0ec886117ab381c4ff8b91157a306c7c194d7274d218617083c7067a0e845ea82ff1bce3e140228e0110c21e1c34d41ef88124e7c2c2858303de003a544cf430a9a05fc2ee8a889e8715342be85dd1bd2515c502854d1e861ad436c949712c13d0e2a687bd0bba09f47a18409053a46ac08189af132e27f48da89c49e8715342be8a470f7a177413e861d0bfe27f44e289af201e46d44cb81f50d661ab47a1848d13fe2fec4ec86eb273e36b28dac61d067a0f1c57981cb22361ab47a1848d13fe2fec4ec86eb12c2208c15b8d890e521f74812cb771fc30e8c6994f43a31e160c252454d9e8615f4523854d07f617fc4fe8fe10f66363e42582c7018620142a58d8e9fc3)))) (q (q (ReplayFast.packedGroup 6 0xfc499841696ef1f0441c4a83a0ca023a430c08f108a21344248b77150621845038a0514061cb49dd93ec90c3023c30a84170546102401d886096ef023c422884d10922a0c5674b519c0627d2567c9af140a27145038e03132d2a764dc8d671369187e30f8c2a94f71ecc7d147df98ee1f1c20584f30fbe5252494cbcb13ed23be4fb89f517b627ba30ec6e10d5518460f38f7c87430aa42114123a52e4cda05ec9bb136a26f49d58bda811f184405e857d011e0e847d8812307f237a2091c3a1017a048c47786110f763ec41e288390afa023c53d8929011610a4216884b13d227f4a0d8a07135e28044cb8a0505c24d747138bdb12c225f430e89fe9253048c05e8611011e0e8453d84f30f7600f42be8a4718ee334ca4c815512521c9c3ef8429085e383c8d287ed0d5a1acc8c7925500121ad424685bf0042029c99480db27ca33f253dc6f51f6129e6074818507210e8605e83a10afa023c3088a4711de048c53c8a7b011627a4a0d8a0710221ca453ec68708b2163a537ce8514de40ba53dd35f18ed29e62be808f0c2237a21d0c57d011e18444778de926be15f405e8611011e37a409183a1283649dc503449397b628121d0c84b27f10e7e0cb81f6871327fc4be8a010caa3562047c12311de02f4308808f073e1eec86584f310820f1439389af138a25f411b92c705b60e8406f8388873f13cc3dd803d0e4e3ffc0e8d3a5258d023e05e8e070afa27a405e812302fe281447781d10f8e280435f8bdf0082102c420877b0c22022c4e289fd13fe1954858869b039612341978329011e027c7d085c1128644f45a88e5f099e25f4924835d12c1074605e8e070c2226bc4cb82e111de0104090857d13d202f4091817f140a27f452389ff03a2022c5008a79078a0ff42c193cd138a12a419e8c33073e276424992d694f327fc09180bd0c2227f44778041132e07445008655135e0b8486589c5067a0f1c61990070396160c6ac897d1082161400781b103321c64411439f8d962fec233869924da37420e8c17f140a1b2c4d782e118ee1ed41e283fd0b06271419e8c3303961acc35684a50dd6258419c82b703a20e8c1cf8b910fb91f1e9218c768c2302f4061938886ff100c7d893530081030e3dd84f315662a1205ec0c30afa02f4091837f167e212c958437f86fe030c2be80bd11de048c308808b13d227f45038997140628044d792b105c2389c425897d23961f1c4b086c726ba0f14a1e492fa252064c0ff47c7859e0d9c30ecacf220e07fa308c0c3017a23bc091857d07e64ac442594ee8a9b265c19b897c86ff0dfca2b80c30246055488089fc86ff02f4503425581d20e420aac7ab109620e2061c57d017a030c6f440fb8816387a062d44b0d15030e06180bd11de048c7d58403107a53b442f40c38afa02f46f480c50afa291c05e80fb140a030c47788250b8a27a44fe941b140e265c4e28a0314020cf432e8f99102a424c40883b90e521ce443f802916de227448c8fbd0082147c3d88155110e18441e781db17a6025c18f415582aa2ddc7e3863c818b15f405e8de90afa02f44778123018a1eac420840713d227f4a0d8a07138a280c0208b5b12fa46bc4ff86e11a4252342be944b156d03ee2be80bd262d031605e885f02462c0c477939a817b432c12a88ef024602f45028fbb1536490a05ec255062602f42be88ef024617143e780c513d227f44e28a030e3628044d790f50d7e25f40668a7d06fe147c07d901510820f146e28961056e3bd48cf8353073f3cc48a840fb940619743e789ff2522118407d437f8f8e0e7c02040fb90160ba41738e6f05d20b9c4328007117224045be823b06fe36240ee40c58f9e095405e88ef024615f47d584030ef629e43e385450a7603ec4be89e913fa27145018a010d7e2b9c0e590f7065e023c72f894306ca0314063909912c2492426b867f09a103ee1cb839901e603ec30e9345032e144e138825284ab095475f8a0484ab280c05e8255050f26bc4cb910b140109563e780bd0afa291c47789e913fa265c4e2871b14020cf435f865d223a25845ec8a7d0396076c06694a90a3e09544be8287037e0c3c184805f06d6250c0ae80b30126297c6db8590850f1afc5ec87cf13fe4a443958bad16e211848c094ce84ab27143e7871b14021afc4fe857d13d2033463a865d223a258419e82d91bc60a1c70089ff0afa27a419e83d116ee304c15480930266250c68e89d90de2516ca7240cd856a1cc43eb40bd91de048c05e8847107a2c0c9af40bd8246301450289c50a26033405e854d06aa0d246a0859b126d02f62898585017a23bc2c1800f0afa07cc0dc8199253209522a6c54d1405166e52c81ed04da48e455a454d8afa291c0668513017a048c60288ef125e00f4090840b1fc221043bd854d0b3625f4804895907422efc672842101be027c0a6814a8b3725f44b086d9056e3bd45da8de70a1226bc16d83a11bca0f245ac886f084a34cc53d454d93da26b44bd895f0b3615341d082b71b6a3bd41e494b1084a34cc3198e64925f01043df8841078a09b48be459b935a25ec6bd895e84db07b492a40cd8a2623bc09180cd06aa0d241a9859b081609b44c38dff12d509b6198857d04da24bc6ff896721562eb2497cd410082260c6138b7112f1166e19888410f7e01042cd92210656027c49a459b9a82) (q (ReplayFast.packedGroup 6 0x145ca5e8030953f3244268801b06da026c06c8079010a017c4488b3d15d2022c0588a47153e333c16480310ac2136422c847f0b263e5a667cc9100360db405882332252064c5424c919122006c37584a109ae15840188bcb83760b248944ae989a2026c00d836d01b201e40428b3d142a2a7ca5b8bca953f0db400d82cf0ad208cc89484d7032612740074a158de21bcc5e546278362432402046238c46022c31344d189a224ce04d801b06da036403c8085112207a422a800e89a3006c1b6809b01b201e4042889103d2003c59e84d1006206ec76544d188e2135426886f30ac24b3c411489186da020405dc16f1995029e0d780308137006c1b68ae9014e026c04e88911266020405d81e9268a3a5c0dd8223006210cc238922d093a3372499d0410137026c448c085279d026e574836d0036026c82580bb061502c604580b08137029c574836d013605a46658081028a10cc111929e8cff19fc4f487c7942a164233fca1f144228646488bda83d306c494f40a792662ba41b6801b014e00f404f81692326437c0f4800d225d07a6574836d014e05a4665808121be24cc04f801b232600f477e813f028a3a5c54f933909aa06ec2298031112215b428c8fa1073244e4411867e814f0db4185893315d20db400d8079010202ec3e38e97153e135424e8041014e0b0c0f44a9f9d2e11c401882c9153d24ce574836d00361bac6158ccf0082128449984d700f214ec58380a6999f1bac1b6801b24c22ba404d814502d2003c665849f0102135c26a85171867293c0184c2b83d60b0c1194c2784261ac2609c4a117f715842694bcb940e324493b4b8ba41a281a5b5caa10de2464a574c0bf0d09285664885db14292a7e541823308660c940ff4a83807e00ec161823315fe10ca499c36d0036332c26b84d502de145c494d25900611fb65d68a048fbf403450447c7814e1c360d881e504611a161b6830a8cff281c648932e8ca33244503461f813618560b48c8080c30d3c16f806085e3416432b82f08bbb1b8c343457b8a76151c32845218afe1604007437f85a20a4c14b8396850f0c2c1848087234509ce5398592824b049c092831a83a3148438640fd81162822064d32b1475030e4fc8ccf1459023e49489f4811703240478615011644d4064808b0186023c30a8ae9140903ee3aa8ce70ffd030e064808b018503160e0868881871714047938915060314061827322662f2a062ca83271210542e28273018744dc30f408b8192023c424884d108a03ec061808b137628f406289d08117023c42689c5019203ec499808b018b03f483a408b819203ec061808f0c2a212442688451266074404580c512ea299c07ec7290af50316061808f0c2a1eec07e8845109203143f641d1807e030c01e808f0c2a1eec7d8840d078a1f7c669826d0e5219fc83a895919b225d2062c0c309e600f42bd80c50d0a074207dc08f10922814047884d138a023c30a80c9050e0dfc2ee808b135e24cc07d82db20ea1ca439e897d0f8e27fa07dc08f0c2a105c54f834906aa01044be80fb12852a7e54f83a7011e185420b86ff0b8a41d474290930e521cf4020812113fe29bc45088b70f8e25f417f82fd00ce2dac07493fe953f023c30a84170afa01042058a9f06920d544bd8e1f12812a7e2be808f0c56171457190751d0a143c394873d1c8e27bc22f897b0f8f160c2c292ad0d11105e3de84168bbb31dc20487c686ff17741bf4287811e21240648a05011e213442293890b8a09ce37f8a07132e2714143833d135e0e9c1e38e8518662e2c84e838b071a062c025827290c31b9477b428785c226ba068c72d17122a7c67f40c981920a1c068808f0c2a20e429d8541007a023c30a92c722f2193a143ca0310c20a1c0478bcb8082087c4e2428781a203244308bcb050e187e30f804097972f2c06880c9011e185441c87ab243626ba068ca0310c22f2c06480d11f7a01048b18a0496ef1ce439d887e81a3023c30a80d1138a0fcc41e40d19f7a03440204177880620f2068c4151f7a023c30a923d1072023c30a85410a7605dc327864901a2032c185897c8193280c064808f109a21245e589af24362712567c95b06ae24f233fc03d011e18548988a85037251cc0e844ef8e5a4014443878324321f6436b8eee8193032450143958e863d12064cbcb01922b3c28f8377011e2134424857d101a18ac2e289e914021c6c4e28a050d7e1cb491e85830b0a2a145fd87d513fe3bbc255897d03722adc184867f0df642243ba929e8193280c0478615159e1efc7d5851f007a0ddc42688491796218431585c516ee2714502872d10260edc5fd897d13fe0e545428d21037225840c0830f061230741b9854b1a3e0324325439590c200f42c28a850f7e023c30a88412226079c0d886eb033213bc1ca92c697f748f45ab8c930e5a195c3658bad16e233fc8b6923e96ef1efc047861510820f147d5803d109a2124315857d0b8a27d44e189950e5a0cf48b88e8316ae391c54285070a162e1c4f78d2113ae471c36b8c1d12bd2b3e43094a89267023c4228a0690c3023c30a88611266023c30a886117962fec5bb808b18262b3c2b28a04959f203456787b3107e0a5c3ff8729298d304e430808f0c2a2f2c4068bfb0f9e2b3c1fd883c97f721840478615080a20fc5efc29f072d2f2e5418a069267) (ReplayFast.packedGroup 6 0x14c7e550a9908e01fc4298367215642a418550b1905a4fd44d750a980be022485450ab86ce4f1c18450a9a80634ec504882d078a0e644d786f707ba16444cc85db133542664d18343129d313e37482cf045901fe1b3830b061201fc0d88c4e89a30d9c69784d09ce7281c50489af1ce62812844c811148142163d1875310021446288871ea07f17944fc503b9ed227e280ac7530ae21ff2804c3f108713f9e0ba85bd19c53f860f686e9121d3f1e4fc85e5142d3ef6327864d0ae6170a7d8c7ad1096306486e853f0c7e47ac5564fad894234527d0c50718393e0e04589fa9efb250c4b089d913d23f9c4ff4dc3909a370a7b6c9ef0d9627d27a4c26f05a53a3e74789ae8a9f0b843ea87d70a9e32141ec8f4914bd3d164e686c712b532062de801b19013c8e0c981f69ac706840008feb05fa044c6b14ef78812102c8e180409ddf20a4148882c95d70db45754ed18082186489a4ead8fa61092745d2e113e939be37a883b0a8e20f2732c03f0821397e233893e9bff1144343490d921a0e5a6fcc32308aa1ac2629c9dd0e562782277cb8f16c2045c3958c530f0213ba6f4c5f71ba31ce44084db5872a29fa6d6c1a51e79347e18082fd022609ac46e4d1da9ae163a25bc013096d33f60ea8cf5962a1e6429786a0977b195c5de4ce59eaa082266ec87d105620a41f18607110d33666fb8d450c6d333e2ef944e992317945fc4c818ae61bcc26b4c37859e1bcc58b4c33810605c406a4c0d8ada33d25fdc6e30d5d2f2e01582472355145e28b864e977727e42f78a40972f189c14c87af186d2dae0358590967b007426c47058da6416210acf8d1022163c13581130a1a2dbc4378029112e23c4492870516d601c41798b3d042a202a5b5c00300924212382c58f0a1a119c22d874b167a01c4024804710161c147b34b3d8b1e1434543821310c52bbe00180471ece1734568c52b09c907c61d281f0955347140204a9f93fa281c2ef89fa94af0c2c029920a942b14fc0d745858b06161400781e7064524ce9c389a4840b081418f492fa85a2752494c991207e2692448c39d072e05047b647359bf21cd49c7482195e626ba3f6cf8b0b261f2e4f2846714551dc64a189fd17762712342c9d30bca270a313c2991685187e01f82d08c2b14c486344d583aa12443c386a089a34f0401844bf8e7e42a2155c1c1006109c64058edd060a0b7c43183b516dd085678586630e95084e76e82dd17d21d2a0ffcaef0b25071ea3284f882af107c21082ab02ad06be0a3862281972c1c52c83f71551032624f847509a502360188ae10ee101de00d836d1856026c1679265225201040b48077005609e41388215286a05142dd80d300ae023203bc01b01360b3c1b692652252079c06481690062071c03b88c5093e11d4269843d0fe6177203bc36d00ee187a064c02d005e15bc0e3847f0eca51d4269409b86da006c04d8c0d01921bac6159261035e00c406582cf24ca44a40ff804102d2034c03c84d5093e23120ffc56f18261eb428d880081970db406580790615032e064836d00361bac9308e8b181a06bc01880c906da006c37592611856026c00786270c2a13440658c0d035e00c400d80c90dd616f40ff836d1856189c35884bf042610cc21e83fd10ad12fe1b6830883ff30340d7803101920db400d86eb24c222443428079001e127c23884d2835f03243758bca8193303426885bb0b7a026c1b6801b097e20840ff86f1019224a40188079019606ec0d781e91866479c7d640c986da0c2c058836d01961f2c1618f2308660a84152829d07de0fec1158d3b033646ac06447cb80f207a400780cb01620db44998a15061202c44978d3b007a1f2c0cd822308660fc40648a6d09d61c7a064c0c90fda28947688576942b01e40f480cb005e0db407f8d1f044610cc1b68223087a211c20992ed251124ce9a2821915a107fe25f8c0d09a216ec00d81ff059200c4342807903d2003c448847108aa134a497c84707fa10da0ffc36d0616303489481bb006206c41b6801b0466134403c80cb118a2a0c0ff862691231464411482186da19fe16788208c4f11c4020849d17f512fe25f805f0d0912fe26885bb0b7a16841b6801b0c4e123425f8b6b11220b3c89381cb140230f44ff44bf89a2189c25f84c30b7616f42d0836d003601e4065893314ae19fc0d8800f093a01040ff8a15046507fe1098a9f03fd19fe2dd85bd0b4228548944627a96e134434280cb00f2303459e8627007e16ec2de85a101360db400d867f142a08cc497912903262c3c26a8857172d303604d836d010205bc6404b3d86da319c01d84d10b7616f42d0867f142a24bc54fc3f7181928561678890925f0db400d892f0465189e26885bb0b7a16841b6801b0c4e01e40208b6b12520b0c50a867f8de602c433f4a1584664494448856f1002146c26948918cfe022c3ef46279122189c05880411267006c1b68a828c4f13442dd85bd0b42189c37886f30cfd189e00d836d0c4e13442dd85bd0b42026c26a867f23263c8c02044d586da006ca5e84d50061224600d836d0c4e13442dd85bd0b42032c5b58929150a19fc37984d5803615bc2698471001d134604d836d0036036459e8891010a134454f89331922285405884d499232a7c04d8ce302d2006c1b686eb15d330ac0204a15942a135677e84d50af2))) (q (q (ReplayFast.packedGroup 6 0xb647aa53f78f322b229fac6e9059e40f4400885519914fbe2dc859ea173183485c4f1582ea21545754dc38cde3c5210fc84d1b86087a9f6c5e527e1345e7f183f91a2d4f961e8815108454f4e91b8310a79f051405153c78d862a2c4048bc48d2f202434b831ca78305d41b1843a843f1664581821f00814ef63798c2ca77707b419742858a660a1444346cd8d9a1d040d28df4806b17342e58aef01ce00d427253b9859e4e96425939b87f20d8421a4899913206e4290538f8cae29c29c4c5f916d537a68498de916de2ccc9c2cf5d10554d7e7a8924f15014d4e3a083b303523bb453853458f1a4cfe1ea882aa67b31944dd53398da2416299bc6091f5e18da834c60920d14cbe37280cb20fd4ca679e93238226165a10ac2151f154c5e16f806706014c2e5e08feb90123fac78753019e021d72955c77d28c1132638887130f061e04264528d82da193a257c1c108fe3ea2256c4ad095e163a6eac1f30a4116ae2d58dd482af0d440ab513b901a4a323d4c80d0f512ca689d8b28a1bf195486f48198bde206292dc14329b1433636590cc9d3716a474d4b39801a496a58dc6c718291ade2d78b1a8b4f1ed459c41598b4e056207fc6b7255503ae3da871e801f03ac007405d80ba003a02bc057001d015602a800e80b7016c00740438086003a005c00b01fd002600480fe814700240514b2992d2252c4ef8a3116522732971ca3d25c625ba976c96f041a2792971cb2913c94b864a089451f1a254296bc5e512bd4b3e34289c6a463176c91845058bc614142c752c7807e00ec31184169a63213489b8d309663020c5984a5b8036296a958c1191a754ab6a448a40a04b40944b9529f94021b0c4b04ed1a26e102c768491b932e28044d789611236271294cc1b9033148de21e9237086d4a3694693aaa5270f1421b528da0ea4a344e14bbb9776288a93fc88714dd49f62f98a80a4ef525c91c52679792181c7508e76a4b320a475b882aa4ab441c928c07d0615148e29186a0a49327e437b882ca4872f8c4d752418eae281a91fc475293d48ee0ba85bd0c9548e602087b716710a5619482951a6120be1f18ca9105d48de14b9204a43728fc0458a12a41b021499f520b87e610da3e3c9f5142628f450f85df042a1f1a8f5c14928e1385e50d8e171445448655786aea04b25dc1e9898c854327644ff89fd1406448450241fd854207f26eac2ad204a37528f3d33d13a5472ea3189529e0f1d1478347bb8f764f4a8e1ca19143a1cac50f4b7193122dc44c14a17942e27e28dec53f0e3d46ae14e855321a2524268bcfe30f6a30640a486231cde345c2a18ba699f30cac1948cf9001207e261dcc3b00811bde37b89f89efb3df44be51a5807a00ec3e651a3937e0b6c4c640a18142003a8d0c2a3052a1ffa5b8c97916e225ea8ccc17510aa10f23b1c6ed0ec5464e53d8d30a3030b1c1fd843aa2fb10cca2a82d305260e5a8bcc2c724cd34c659f821f1a6145d60ba85bd0ca544fe330880b031a1a7a72fce5f1281337e4f189e119be33820a9c63702a618d26ffc00d227d027604e8dff001d45c60df886126462b828b2c1490c45458e1688800a2a31f3ca1c87d4a27b257c6c489f4a26b02041af830a80fb01f40074b499692201a898c4bd24f9166630c8598a25f022418551138a8e188a885c2ab06113f6621b843d052e0b4a6c6c543028e01025e7c365246d2316006832280eb02dc05c804500e91f9e8af86b106464bfc6c647e58fce1f94329813d0c910d160068009118a1a943444271868a069c35e8655179e19e47ec850d08c209c27f5c5ad00da1d042c9806d069e3fac3398061060a045c7825101827604e419750df8d6e1e1c9fb87d4a193195432d81de9b6b45d48498db49ccb00f473250c38e42150439250ab8e421c9c28a84f6a0070d845844f93807a00fc2074a178bb6285a113c22713d939e617a859488230e741cb814108210cd616c83349cef1824a6241799fe605e26adc5ab1f16163c846806b00c63e4a69dc24f07391e6e3cd83df105532464cd8be31365309e42a8e76961b197c4054af5909245922c0c5810afe003c572c4811cf1243624f8473099d19fe33f86e30b91211e09c864a8cff19fca01475d8d121a1c0e08ae48cff16042bf800f0b9206e457a442f929e16b44fa4279a4561c7c7f284e90081088e13c81c4817f27a42d489d880f30d9c9e780790446115405f4227a87218d205fc367017e1edc11340bf86ce02fc113c42f061107a658989ac817f4f3c03f8053017e3c04394877b0f6a1ee40f48040844746f418441e986ce0c240b4807901360d9c0cd81b1001e160c1118433078a07a411342238446309a2c2c3f1072d10be35582190d65089e4f28a2b13ee52cc6fa41e99056285c4fc89e70186324205fc02d00560204937877880a7014c0f480bf0eba1d7c7d441e986ce19fa05fc3670616207c429884700a6026c03f808100f22b840f4800f1ab602fc2c284551a761ac40f58cb3121a2c3205fc07f00a60d9c40f884710a60204570807903d202fc0078d5b0136160c1848d3b044610cc8018399161902fe6ad8367085e0c2404d8367044e02fc2df80da817f0d9c05f81452095356e91083c5150a356a854cdcd06151f26356915f0f91014e029881e9f97254c1a189a6961b2c3499580c280a742a490e92212082) (ReplayFast.packedGroup 6 0x220c43f88a7112e231c8f48067101624c41e28255260631547db8a3484ab0f7c1f0819104a924c68fd8b1d12620642560c3ad015e1f3c40a8f250a1e3d3464982db1f1a17ac4fc886f1106225c463828b0586307c1818a13869e47a2161c3ad102a17ac79282138a1e0b6c4cc40af875a203416d808b04260b0c79288150a1e39a456082ff08be09a44378883114e231c05792cf124a324c7018047142603a46bdcf8d13d1284e01983cb1d7647ea492ca131f1a27d2057d51504260b0c73483ad102a117c792850f158209a401489250c56162472380af13a2186ca87874a815f0eb416188152a2a39a422f82db1e4a143c56082690b12220c46388b510de225c17f805f19261cf48f48e031af6202c2da80af0cda41bc7574e03875a0b6c1c68e5905123aea6bdc2c31e4a54547348ac104d20eb440a845f05b6143c2c4862b1c8e202c0c48d65075a54541618e691e4a2b04134881508be0b6c287886f112e220c46382ff0b12324c8f48e4f1cfe22d433686d90e7a29fc45c805f0cbe38245ff8eaf1c060adc6bd8425079202b46c24eaf93963a444e04e7f85863c947348ac104d20eb440a845f0a1e220c45a866d089238d2734c34913892666913880a8f6721343da8238858754544268213075a1ecc16189990b3239a460c8a05011627ec1d68f4d102a117c16d8f250a1e21bc44b82ff1106231c7c691e91c9e21fc560880b031221a432f8a009cd31ecc50149998f66280ca8a884d22651fa64fa873d13dd0b0e4268331069a0d3c4b087e90b320fec161843b02ea253489b93da8fd30cdc426808b05da2cfc9ed89991d5e3e3494047b38116084c1d68c931426186e1d68f251cfe2052109d51501160eb416d87cf1e4a2054394850f0c361fa437f873b1fea1ecc17f845f16ee00a44928fcf04260b6c73f89eb00ce39a2109c73b0a1e084a7e7d5151e4a1ca430d87e90dfe3fd489687b390920cc41a68961059e1bbca2e87ff0f6601041fe8fcea25b3c942c4873b075a2054287862b08be391c73fc50f075a0b6ca6d880a938f46042cc461b8c360eb440a8f250a1e1f3c16d834916e6202c17f845f1cfe405c0c4887f2032198c38383910d4f011c434461b875a2054792850f0e525454424808b05b6271c405912d29b6273c39082370c361a9c1c5461b85b60eb4a8a8f250e5244b440a850f0116271c40594db139e203496786190c364eb429054db8cca1ceca88512d8f4a1eac89689cea8c7536c50051939092464a3f4d51505b61fa4a8c8a2711ce25ac8ed86e928c63f0aa8cd51528b321243d2823895d717944f747e9aa2a21241d682ed0fd2066c60f951910922bac1a7817512992bae1a68337069e25844d0894d07f22baa3f4d51510921fa41fe83fb00821664a2e856b28b11fa6a8a88492a36159441f87b100821a2442487e92871546ea8a86190b321ecc346808b089e1c7c50155198f4a1c8449095178dde40f2a88cd9d0e0e5442a8ac80d01160eb454f8814aa27156423755119aca0e42a87c3ad05b60d2480b880aa44f09a4913866ca3d7120c8e94da9a90e47aa5fec237032e2ff41c54931806603a21a5c94112620d2c4af4931875a0b6c17f8ac105da24c46d492d89c631ba481e466d8cda38c2a86ca7f0a0614347a78594aa171b1c4b85509869a25c2a83c9a7068225c2a82c6e10161540e1798ffc951f03e454755018dd202c22a8c5510c0218d2a7bc8ed08d948c630292308a531254294852f0b9540ae32d902aa19b15443c090cc942f03f450b48df90de21fc453886908863d3a0f7c1a70db20d340f791fd04c63c2c9d041ef910621fc46f887703de0f0aa09d42328260caaa40c7392901284650885e513e553d6183807d1e021a22a77c47f09b1305e60b8960a9db3ffc01f844ea9cb527c39054dd82da4022a6ccd3b0a41535e39087250a8213daa67ce5d072d532e01f803b0c51531694f943aa5ff00fc97f548f807e00ec311948ea9873bdc91054c1961244544694b9b8db60acc3a28b9a83ff07fc33c4f379e6e28caa5ac99b1446385453554b3a45a508c02054b18f461c82a57c4610cf139fe1de8e7f1dd92d2e3758b4aa95b0fe469f54a9a46e0c226dfc3d51b7d529e85c8ed3910e3d7476954a599660e6a8f4c073000247a2a50c6eb160d527ea41915510012cb605a8b2d04194e6623d868ca3fb1d045384fa38b324e6402047898f1247f26bfc8391f4616623f3cd7f0fcd52660b684369ab717946ad54958bca0852668c01b0e1a15cc2de8cd109b2113406ccdcd158e0362a44c69f051e1a6aa14c3d7285101ee03d80d8a2c321541679160a9031cec5f28ac31dbe2e7a8b0c57322c132b62f58caca8bb15aca2e547f909230bc2cc88388fd705b442a87eb2011518e30d94629c37386c272547588ce3f32a38c6e903da1abaa2ec84b28b9517e3ff8cd50f993f0e42a8aaf1f86517aa31c3fd2449517e5578041058e1ffa5f4c2e317d1313e0d88c4ea8b73fd450354578b7a406aa2ac855086e10d40b9944f859a00c2a25c599107d468637385690ff9436e42587ab21b53c8e8c891a11e4550f6a1e813f001150f602c813f00152d764268b5ca87305b4a6050778c6a18dc2848b829eeb1e1c3e8907715312c565b784bf035219f23cccb150f323dd2768ced1107550b68958328a83f3ebc0b153f9866e)) (q (ReplayFast.packedGroup 6 0x3bbc6248cd884fb0f1421a4109932e026c0ba827d087a2ff401784fd0ada214c42a923b0bfe532c16992bd06d20bb420a8e7306ee281c2198109078a20b47e3437d92c21b645024109941220444f4881513f628148e6908302120df42e64c2f801a469a429c43d17fa15b48ba443d90a610f25fec5bd257a09f40ba901b06d23e244f489fb140a281c553d07913fd2a3e7478f5484fb05d45fe85bd04fa20744cb862b151e01042b3864a951f048454789af0b8a0b845048f1f07ba3d9213ec997103a05d43158a0906d22a9c13e85c5135e0b84616c3dd1eaa3d92600c38b072604240954bfd86d2184c30b804102ea17fc4cb8a0917c626bc553c3ef072e0a4c219443d81360da40ba843c938f21340ba89c7154d10f6427843c903b4dc45fe443d903a09de21e82771fb12ff604d8960971f05d4a2b4b43801e047a58ec6d717392bde6758aed955e4822560c84d295929e617193ca86fb182c30690531f1a09ac2f2888b14be23b44608a79004a0eec848811302120df42ca85d10b52110c2728b6108d929e6451950c86fb09ac2c785910a1a044c53f8f3d06fa18343058a5e86fb17341be882c94271b9c5a1829715b927ae4f489998bb627f2207cf93081e0a948d5494583da48841ae912a9263101c1cc80ed1489239e35a8687149103d6127824701ea03b42758030918700ec01e94cf08211c1e39e8a188ce717dc6a7461b9ce200622c1c6f30ae630b461b82cf0f6250e4020445f909251fc61787b11f451126167836d224d0e460788030869b0db4760430382ea0d842de86f11fce006c04f8a830082159c69c923a858706fc8e4425f8dde2bda12ac6032769084e3a794b0833b48ac359412d9d3e0ae2085cf950c6d04161b4919881d3288c2d289f8815f02bc2f585e9110502be40a881107761d1c4414043815e010c50440b18b6e406a021c0b1075a010c40a82ed1a82067418140b1875a010c40a8201058639a422f4043808610541d682db102a230c05885f50216117c0ce838d12c20f141678449126227f2058c12d1e4a0eb440a850f05b606744cc4043825a084c1d682db0086253c1458f25102a097c1a78b591946393c134850f10de21fc0748e46808702c408282010086097c1d6880d102a19442c4810504023c94287812d04d20b6c4a28a0b069e328c727886f10fe03a607488a711662e3c12a4043816204147928729025a066ca808689008509560d68ca514f1010e2e283ad01622054792812d1fea1bfc02192970ce609542f7911f128d09561d68941069e393c074404381623c940828201075a2054287812d05b6010c9ed845f1331010e2c480b11e4a3fd42c186ff020a54042e282cf025a066c1b0822d03ca010c4a180e99e4a0eb440a850f025a09a410982db069e328c43788831c8e406445388c703424ffc65280e8816302c41d68815033a0954181c45f0585095642a833127b609544b042c385b604b41d688151e4a143c4cc419d825a3c9413483ad102a143c10988e7069a117c0ce901884bf0b0c09640b18c56097c28f812d04260eb479288150a1e09a405883910b120c0c4a2861b0bd640640d382c2860704b47928269075a205428782db069e328c1818e46872304b47928269075a2054287880d05b64b841a78b59194627ac181cd6915d902c639495050162334c7fa425f8ad62154096819b1e4a1ca466a87fd059a1e9c2a38ff5184e097c347803108fe336a12fc56b10aa097c66a868f059a120c613803084bf309c3b240d781a6035c2de802084ab0b3c9168434825b0b6c1d68303183e084c79288150a1e045412a866904be21bc80c88a7112e0d3c405870707160e440968047142603a20cecf2505b6202c0ce870723f5097e16d83ad102a395412f941d0bde16241e288c3183e0cc4406834d16e625842248ac121464b82560c3c5214a2b044e24449869a258419b8b1c84bf0b6c1d683031e4a097c1c880471caa04b41e28255102a04544618c1f066220341a68b73066e0d3c4b080731126228407485c51596112458ec99b13223c549ed4449889225044e1865115830b3c498c855278109561d68c1f069e0b6c4058f251fea1bfc1d68303102a045428788c3183e084c05782ed126228b480c834d26de097c72a89611fc20e4451280470cc2197c435886d114e225c463825514273e340394931875a205408a8f250a1e0b6c7728edd10de220c4538897118e47a49ff85e51261230e1098a04889314840d98bfd2545084e1d682db1e4a20546498f4d0a1e230c2c482130bd6112460f830310de220c44b88c71425112610983ad015e1f3c6498f4d102a3c9428785eb1106231c70180e5116a21bc44b88c30b121cf416d82ed101619b4100828b1c76542451686d91c6a0bfc2248e0900be47a47488c0113cd084e4618589075a02bc40a8f250a1e3d34176821304020d3471d845f0c56391a109cb1d1e4a1cf41d688151e9a324c10948c3958202bc3e78f250e7a3d341d68c93102a2c7473f89f90516084e109810b1cb2380c0c28f771185084e79283ad0426205273fcb1d1e4a1cf41d688150a1e3d3464982db212229bc44188a1116e22d4701893105fe0d340d68001030a5002498d0911e4a0b6c033880b01d204b44984b1d875a02bc40a8f250a1e3d3464982db05da307c1818331069a0d3c08a896110de) (ReplayFast.packedGroup 6 0x3fd483a515390160b7c78291530b2511be362846e968316d45a05537a0fa14827d2cfa524e5535e2b9884923a53e767ce90449a6f0f1c69b4da386be50841cc4d3785c20e9c61a8d370716072c6d151bf8ae61bb44024cbd997a535a816c3c519c1097e167825e90f70b6478f45198ae61bb43fe43918d8e467c32e8799182a2b0c5f28135164d03d6126824701ea0104274902d0721140638787110cc61404295887a8a23146428843fb90aa15ac020856507f60b1c8df553587ee5152a99c2cf06ce10d2a98c74714fd54be2928208aa5b02244694163824a058a0bcc35b245a10cc0bc8139254149fe750927eaa572424085547f821e18f213ac6550f324d7a03dc5bb010609d4a3f801b00f615fc2bc920b095151fe2dd86f328fd09d60b48274aa5319dc17bc2f71025549e1679198aa4b024c44343d187a2297aa91c59910bd428685082e30631548685081deaa3f044c79e4a9b9f762a6c8bd551d9986444aa8dc4610cde29e4405533ba89650e499d4a0f946a022c5074a0d941a022c51655198b2649b4038551593ee2d6c4e147258e4a1c8474985412249453e0d986e5229d54463d18800908f051c423550fa66e37dc593443da66e10f2a86c07f0c3e47621f5c03907d53e9e7d3859884e3177c5eb40ff88d2118413880ff14ed38e662486351022205471c8509239951c68bd91e1a3c22a6a791cc050f562b74a38854322f52b3e3708dd30f563c8a21fc43f159d258e4b1808b12e14676001919caa13143480c41db83b60f3c18c550587a2049421055018fa61e24845c41f024e10927bbd08b0d3a21fc0c18f76a9b744541cd4d6b9ad602d2053c56b0ae221544918ad3027605cc57f80a6898732ec66087fd1d8a130c01884e90a91527e10987a3293d0b5e1dd82d69f431d0c7d054d193f6532e2f289e8a95b1f442938813110e0ee45b754a382c210926efc3571bbd526e0ba835f07da10dc42a917ca0130b348044b3d85b23a32240c6ed090216dc2b98581167951fe03d94e1008151761ad85710ad648b4a2a5425859e50923fac4330fea10da6e8c5f31ba1515e85c87fb110d43464c3806d12993c1ea3290d086370ad47834045808a0c6a8aac72122aa200a06dc16b013e036a5b8cb71130d07f653489c483f707ec0fe8c6ca83b13947a75401811234ea8d8d1b11a314ffe4bc806d127d440e22c9102a7b7011c08380e6a79f18dc0ae9494a7970a6c0fc53c18bb62eca9d9d0b91dde297a9d6c1e520e531be57c8c6ea6df3c2c33c534188d619e2981c08b0f6a1ab435584a1093e42ac1cfc29b073d064e0c981f8a5c3100c63652cfa766221a951c00d0946497a940c863115d29de0338a76a4ef466c74b522f910e39c2914c9d1067a268a05dd0cb169e28145048a0113b23c9c4fe878517222c72041c0830175014e0298822a4170d840f6922e81770db405d51fb958e0cb252dc043135d158604a8a4681fb281c4ff8a05201a319407e89fa88fb12842b484d688e72a7c5ad4275813e296a03dc01b06ca11f4018911908e608cc0f28ac700f508ce1188275046511f623e856109b147a63c293c6850b0a142114cd18de633428e9c6e70f56284c91451ab9906512a8c0d2dd0ad6537402051758f16297a8accc85190d0a5e14b92eea29700fc01d8622a2772b9c50140d582d6456406a47c1807e1f048085133850a2dba896c149229520de8bd8835106e1522893c223061d447e01f87b122c54296201949b1609428e042835f2402148283cc7b70e4d41be4ff89c512c2384c501500783e637e230fc08506d606fc1884575900e474c30f8574a0033f3c29046c993b21b245004fcf83ce23127e3c2ab23913ede2b8851c9f4704042904f95a2721a32751c8871d453d26041811e9a0f36244b342818d7e0a043c2852510510a065d786bf05022b3409a8a5f0f0a341ca3088131022045c12e850114fd0a063c287d705022e62792c7851d3e1f5a768c9791e4a26aa760c77b04da4dea58fc03f06c248b458f4ebb83460ef47fd4eaf822e391a748c1b506be42a273fc84b07f220fa739c8111c6e39c639d873916dd39660dc8eca9917322c4f84e4f88ce2afc33a8269274d38d6503934b12f9380e15484349b3f25a44b38ed912d9353e89d88109a83528c6cf896699b727bc2d489dc971716f4a684a0b865a4f3c19449c78f4a3b4240ec6eb24ed1f1e81a8e968e131b1c51843fd85c23532025c2e114d62f8c1ee8d791e3e3d542998d550072012c463880b18a20e4c12e870882130424865881d132e042495e809b06d202a425588530f8e22244e383c507f60ff402089af15e6072c8e29006938f02a4045884b0f9e19445238437086a05340b482c700821ec441f85ff140e18dc4f6821514152226425808b06d22b641f9920b111205a4005800921511f1e523808b0f8e271c5c54cd385263d225c5ca47011619441768415140e27a44fd89fd0b223e348008113072a47324e3cb8b05c219445238a0710223a141d8874313d200a44788cda90a7026c1b481750b7a21344e38fd9246e09dc21b93410b321932084d2bd02120da4669941b10a5336e2c78f1b1c1214342364cd399a633668d88a4499a7280c04d8b4f0212282466988230e5228144fe877f175e18b41be87d499a704241b4885390a62ff602f830a90a7291c2c889e8887b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38aa06dc01b0b7a036c16a4623955e3f2216ac1ed00360b52119c01b0dd608ca2ecc5d913f50b56375823327e62aa2119c1ed169608cc16a8c5484371bcca7088492ab9065e35f869c82ff20043fe82c710b505f6018807d2a8d031e0be80c702fe086c0cb808b0ca227ec3e78a07148e27a44fe93cf13fe18045d988150b1e0eec1dc8469042a415c5f0404f8b961744097804e832f15fc04580c702fe2a7c0cb817f26d6086a0cbc17d018e05fc10d86230f4a2cdc979808b13f61e94063817f02fa086c311819714021f3c59b8b7f05da162454f8a0713fa27fca3189430d720d540ae8bd3102a4efc302860107760ee443f8b6f0c7a2254443905700ea12c4a444b7fa5e625fa59bc08b153e281c20a8b37240e43949d18d5d20420c3a59bd1bb297643a439045a7937a4b9c5154197966e188c0cb8fe50f4a43947d686e71a2a169c24f92d519312cde31187a5032e4394a918fe501d62bd43748eab22362c140fb4af59e0e1aaa0cbc6230f4a1c840bf80c7043610540458af5032e1484328935a95eb188c0758b3714233aac88d49c7a0ea31744d946f598ba27f2311c08b018e1ca40bf8a07153e204210dc9c521ba086a239c80b053b0b644cb421b938a26bc0aa87a51f3e05f44cb82e10435055642580c70f4a05547d891f30c45031e3d2817d018e2124a2c86f5053a558c56e84731092512c519899f139a26dc19e8d368deb212440f429d88be271c3d2884928b2031c37a8a010293022c60c81490b322bfc14e911b2922114c85549c782fa031c57a92d508e51f0e37994de8a8f1bcc00d85bd1df9130e4cb833d138911ce4ff86550fdd113e2b58649184e130a11cc9b5129226743e189668437518c405417d8f4a05f4424823902fa21243d2874f0e3e086c04592630ad6113c23992db0082101c93c447382fa21243d2874f04361c7c045851908e6031cab18a110dde246a0bec54716fe05f4054817f0f4a1d3c8728561011627ec3e78521138d2dfe10d87a50e9e439438f80f515b105f63d2874f0a8e439429087a50e9e1c7c2a3821b21ca03d4126808b16fe2104203804102fa13c42748057023e32f25bfc17f011619443d2874f0e3e136c4fd85ff0b95151e3d2874f0e3e022c10d85471ffe1a3450886ed012a4c822a3c7a50436151c14e884094231d3c34494ed122d271e3288a070ea308544f445478f4a1d3c38f821b011614fc8a5844f0ea111ce30e86e11e0d086e3a7936c818f21244e340598806031c02c92c1065d031e04584030436031c04a8586818f031c1cb421b8806022c197854703da07941cc821b24b60174a75800a8437100c195832f03ca284410d906308be2dfc661951d08e6188a5bfd00308be100c195835d065e07b414d808b13f63eac5bf8c7b9fea4e2a5bfca2b1f4a28ca508ccb3072d151e201832f0a8e31f40fc45478806312c1cc852100ba151c63d49258ada134a2a3c40306560a6c04589fb0056002ca748fab0f56249440d854725492496015835f206a31e22a3d05316fd0a6e2018059065e31f47748b05053632cc0ca868d08a20172239c539100108962c789e88183022c40a89251926284202cc403072e100c1cc80c10116016406f8403018e0a7c7d585ff140e27ec2bf94d10b9904fe228868c818f0e64129802b287903062018397049204fc2cc8fab080631f487b8225013e03040638547008108962018c7d214904fe50382251f56022c5018a9f16ae281458287b1027e0102112c40318fa43dc0a380a306c60d7c04589c508e625f210cc219044a43da7d2c77b1f49548e39080f50e3d40c641d9523108131de7f1952318ed1e7e818879eaac721248d555619092193aaafc35512a555762b985bd2ab7166432455598f5635faaabc5ad0b1e16440358f04a9774bcc5e84e77833647226edc6071ced314e62989e29a4f056ca5d45139e62108c57890b91a4d06560ca8512847f376c11f555594f221fa364c6c912c151a6355854728d155364e185db1391151e2a3853b0c9538d671a89c4a9d700aca75538b98ba204c4c083b7139132d665a803094eb138426e8a749e430d24790510b8f064e2a81bc1a71e1e301c17e8113097d40868748ee89f030edc1a48b5b102617d42f9873b1c1a29fc85d83d52a9931263a7872116221c7c6649262922b07740c5800516f9223e8478887111e312448a8b6e911f10c418fd0bf206d0a3e1478893008a01c40898f80808b0124022428f911e221c731828f063d38b61e69021083a228c53f82591c5935561af91352215012e57882e1009600046aa5023879a408c59155538db20842a8cc35f080644d4582943d0655378643f8f05112a54620ffcde103fd554632d8267274d3eee20188431f76547441d4f77a44e3ddaaa7cc4b1931553643e860714bd552e0d393509c7b0fcc63b487d90fa20a2699cd331c793fe67fc8c00aa931a74350865f092955161468b2696033bbca874819877a1d1440c4a998f0e2a6248fc3e316011d2e13588d91206247c1e080250226043caa2874aaa8f0c3c1858367038955162cb8467021539f639d8e7caa870d6c19455419dc64d7aa74c14329d154fe4218adca3f747ec8bd84a30d65008e2d4834900460ed46f1806f060a0b7416f85930b22119c22d811110c6109445782b7035954f67d78422aa77054404980b2aa73) (q (ReplayFast.packedGroup 6 0x97a418c2c70546200a40dc6e11f850a7e163829f10050cfe009833f041d1f0642a86bd8c2e05b47de46638ad6184c32742c18cc61af2137c26f058210423dfd2b700811ebe2b98bf08e07215416794dc81df03bc2ec46bd8cca29da070c38d0716038c070870304762dbc418860b110d1ac622c8bea845f2154a1286ef059e545c00f945f054608ba354c763278647c214ccb110dde0b3c8f5868684db1b94618826d03da296434387bf089a2ad48bd80a1065d052643086e11ba61d6c3d586870372494c0fb861d02920a6440084bd1b151a960f687c8858b1b943d781eb058a1abc40086510d0d191e377945f0ffe0a945ef428988fe11d492a8fc6847f0a2411f447b88f61a1a322d4491bb918fe5998ac28af322642b7c30b061202242044553a7324e8a29bc6031c71114e12d907c882f15bca77440b801600246e64409873a2d140ca432d95e2297a192c39707320224185830f06ba43a2191ca5f1182195c5528b7d000a111c5cf86a30d7a4112155c87b0731050e0a18a0483eb17248dd80be82931efc0a4861c835f2124a254181830225b436e89e28293150c29b92250659050e7738a02827f2814060ca030e5627fa047c72910460524394897d00b2023c09f8add071e20f441d922110361efc88981af1c3e4e7c5878c4b003a072c35286a90a421a242e0819b0af2030209fd49d00b21ca47c183f922f6102c3df8b030a8635fc5d3945b10c23484290863f028600842df8321064a390a047c1490e5225f404781f528b60d7c2058835081245ec1fc8f8310c2428c690858723f60c948fc805708ae128c09f88370c3a070442f856323e107d641a840b081245ec1fc80590e523e0ca2d867f1a42050c4308455091a14dc19681f505560c8c4e9895112de279435a92e31bf62ffa196c8610dc24f0c88f42ab8e5221841e294110bca203c1558d490a410aae89e86848497282c02d832c83eb115419081f300ae0c2a0a1c6b3039607b4190861d1baa0c240cd824b282204f62f2880f1929023e4be81490e52023c0e581f5082e1eac420813d1ba6516a09ed2210336114c2a986ab290e3634020832b028604f41838455140e129408f8ff50ec60aaa2a9c6e10dce3fd4125445386be504ca4386e128b5105e04781f303ea1ca440d84170b3220cc42f8a15161e016c0d79013291a04fc29c8dc92631105e04781f3103614840e5922100b21ca442087bf0d4a1aa489294930d12387c228819b003a028402e8b0f0296217c322864709ae030612580c1101e5042125d2ed12a1023e394808f273e148442087ab1a92206a047cf830b0e281c1979543244201647c18ff50eb6016c9cf845510821ac43bd86b52822179404741498e5225f47c180c70f6a03ac390814903ea105c20491370aa609341259543229621142298521135e1f0450384bb1af5052639487b50292345c2018f2f950a0e6268bc7b501d6031c68b8823142b217c5468a15161d052639487b50e4203ac063821f0292492c2cc8c7700823eac29e8fff0d660c841844d938e7a341e68389ca89770e9c40789d117b6272a1e5d49718ed0e3e7d3883c870f17fc25d41498f6a211479781491fc509664048713070e1742032c6b9174616942ed858f08c248c424a823d11f223cc0328871097e308211ec49511ea23e443281d710e1053e2ed903882530f2c071838f071a107c2108259047a0ba40a7812914ea174a598c65d1f3649a23c8c65d0f222b22240c48116621d945884d278de21a3a2f0c3b914fd12ee2f29086896b414c4bd44918ab216bc77a87d50fb60abc25a84911b26181444588770bc2349c0ae8e6b0975178631e90bf0bc2401225ac5590fb60abc8638ef50b5e12e425a8e6b1ef21adc31e86050c0217845404d938ab218ec6c98d269f630bb41a78c5f008625427d6c6e728593e960f9942c9e471f5c28487da8b5705c432542bf856616aa096c12d057d0a561ad82949ac70b746b14d978bea365a6e1c6e11f4932f64048dc2972f0fb45cb477192fe1dc2542d0e52a4527ee4218f2285031cb414046298f7e32f22e2c5c50c5100262e280088017171400545878b8a161a27bc5c509ed13ee2e284fa8c431714310487ba5e227ea077c0ef13f517562ea89fa81e703cc4fd40f981f227ea2ebc5d713f5185e30b89fa8c27184c4fd44f389e627ea273c4e713f513d627a89fa89db13b44fd46db950a27ea2bec57d13f516ae36d85aa806b179401a4337866e21ea7d2c74f293d3c1e529921e972f0d8c8be4aef8bca2bba367c03f172d034636780d09def20349f04ec98bbe2b8a715c84323c1377e6e2950c9abb0ebc9894af78dce2bda69bc34926a530ee1b18c3a99a316b49c44b8d9a4a2e32663c6ef198d022e045951899871b746ef4b4186ae2d0219dc33b2a7532f601f92a297171b7476448c38b0a230a267cb8b099d31ce1af8cd08d870cec9f245bb86d645c203bc6eb00ed135636184d4810716ec041447d8dce11f262ac6eb298530ce375920a967f212c59f45839096160a60cc84d287130361ad92a097c31eb48d0470d86ba1c32598c5bb16612ece371923e96ff1eb47d64b4b8dd63bda59bc5b718e5032637180c8955316dc6064a9f8b7230ca065c6e5019503d612780f48eb71eac8c8466d84d219b2062c75b01891e960638a088ca3113489842d588ea) (ReplayFast.packedGroup 6 0x119c75188290bfe3354104878714013a8e634882924da182c4439005097e1f5a74ec09513d13a6630b8040881f02fc3bd87850f16209c5ff88a3118227a44cb89af078a314c4ec8c6d1d363a6438f84db1d56174c20793db15f53a6637f8a6d0732037c07892150ba50d260118e07069220aa6a3ce9d0fb53356629827f8f721edc02080f904fe17621edc62b1ec907c663481f107b610842f3810d0b212efe25f8bbe98d311a474c4bbf8ab640143ee4349869227fa207ca251a8e42d435943498046281457e809513d231a43c2877b0692048485c8ea3135e2804591840f025e2efc4be92210db61bf4803434998d21e343c587850ef60d245ff46cda44248740a2840e8693025405f86cd06a60d244ec8a0112c225f457d8b0700be4eda366c0bf0c561b344ec4c69812a18ac66a8a8f18d227fa547c997067a2a3a634c0bf0f1a1e2c6344cd593fe1dec66a8ea3a172314a66ac0bf0f1a1e2c3158c6997fe276463486cd88ce221c7b28e9b24da401453f8b15097e107c3668b7c97ab29b45ea4c53979633546294c97849e3262629cab30db5008e501802314112eae3058d6916d7179c5b54023804628144e2912519c1068653881a9034208fa5cfc2b71d5220a43068f231dea4d1475143218cae29c40cd8309205a368a011ca0900462814066c6d713b1008e04a80cd064225f44f48a05223e27144ec8a031d36008a190ca03064228145b8cce1118b0f14461c5bb1045008e5d78ce1026a1dfc01145bba3422b82256c6db15c203cc067c3991cba184ca3985d8819b0c8404a80cf019a2822067c6b5030252fc6ff85bb037e2184a108ef8819b0c84067937b012a27144f49467276a0f1409a83d507321db4831860b1b8a27645018a01140a258452f8e9b019a2e7c77a8a7f0bce12b23b6d1371045033e19080cf012a418c2c3882315c23be407880ed023244d464b84550b8651a2067c09510461db457080f325120e6420491c720fa0f141848081105a20ac06783730bfe1dec9078ba70a7a1762190c377012a230c19092a913d227fc462819b06120c3c411871722ca0d7c12d48c595fa19dc5d58c52918702fc5b8948513fe27a46f588c31016314c5d582f515f5008e9a28023019a2a02461cafd0cee06a40d088c3047e27845b389f2847f2ebc670877f0a4a04d411f48c3a9f227d2190c09510461c5c8b2832106be474c18588c30b0e015a190c71710460c9412d830b061e46dc1ae83211189474e1af83090db63e940d886fc84b7096c0448ef8a2cb37ac04a8afd20da208c394867520c6030a067c0cf0b8541b64e58a27145a28a4836899c969754fc56e8b4b22f615a48e94eb18a7a497a248cf83297212425f6cbed28a134ae16e8d2a87930f24758486d935e35644be466790da199a737c0c71409301629e84f695bb210c56e8c051cde45928f0ceab15651d9e3b391a181e60e628c8ca190da2276a8becfc912c145d64e48b2b133537266e480f9198145c68eb9087104e453e4e28b2b132d402e4e28355201508ce1b28232a27b1dec67d513781e62b82801d003138908fe11f8ab09b3728644d9899b1b362872809c737202544c651f83cd13754496a038a08a23f3aa450450dd92621eec5e550c789ee1c9a855d47320f1428e33b93d89f4f0d747d35087905241c630189fc94c7298c18c50639fce27123b3c7671045412e9648a08a07b101c005503593fa1dc4819c603141140860cd92a92539404e0d286769967280c5029071135d230e0068ef9001600ec65988c2a00728247f3ca03132e41b45024c6198c20e5a7f1c0eb0f6a2bd2462c6fd118a071242ec93f06aa27023b3c81f0ece21727e7c9c51f570d544a14fa78a424bcc767c1e514152b260ba85b91d9d1e1e32a878715913de60f98a0a80e7011403943d18c0a297a1e7c3cf07a13bf656b857c865f0fb40f98329065e0d8c0514d1b8ad6346c55992b10a7e193a773c00d1a362acc01684f689c73ea42e18652885705cc2159346845b1c4c387879509c508ae115822d0de6007a721c695274537ee41b8fe5286601046eec0f9073137260798d8b1a3621ea6c6d3f50e3d362e27a871e91bb13b4a1345f18be217b446e4d7f8a2e12123dec24d0f7a1c826bdd08324b106ce0d98d4983ce41ca699c175199650cc5278ce3993633562768b030061332e2798c9ba0661b6a64ac0370c1d316e7f290e50e3e13cc27a943319352ffe3c6917497e3420c6539175105120de3db883697ab2f5438f42d582ea16f416a4bdf9a8a42fa5eac4ed00612ec64148bb10c692df633a95510cf90bde17b867c85731e3415c4b39803605d42de8fe7209650d40a3864b0ada293c3bc4b0381e62ad669d86da954b098c643812d172a1194465865b17aa19f216ac01b1996338c8a78e97093e0b523fac76502de1fd250acb390db5226642582cf207a33549c048459f9e1b6a093c3c50ab216bc368841510822f5c35b814d0222049c21982a90fba1f6c3a0873f0f1a34ca420c6090c0e209c3ed90c71d3e316c096483d8c06177c21e483b8efe1f5a41bc4f30e3d1a8e5008a050a570a045014351869e250a103c1752805062e01b865d0a5e14ac5cf86a30e2a3bec0c583a7079a07741a88207083d20d641e8d7f0f6245ea2a2c4d70a8a3bf2419c16d155d150642a856b0a82309c96f425f90aa))) (q (q (ReplayFast.packedGroup 6 0x28744d0871d13722e8c91885db00be163c2a8830f08c2102406f85d109ca240447f887117aa3c4c7944717812a008c7c18e1b05da042c3658e9d175a1cac5c387171b36263c866951b135221ae885923111151c5e70d809500463e0c176810b1d3a2e1c2308bad0336195c634830f00be2e8c2c8899b0bce3e6438b88231fe240144b2410b943e27444fa8a371346176c32b8ba320722fa47cc880b18d2163c5ea8461120e21ac085889726610ad636587d71f0631a4176906b056a2e144b58e7903364e9c9a785e7152939e63658a711bea4aa462a89e0970b2eb46b38b8703560ba4230928086730b841e48339071a03945c24dc18d9640ac32b8bad1b8222bc481855b1d45386e83280229b2b2a1c2c784611dba355c1304d1d8bb633563019337228e17b42c785cb1dde1fec2218e1a8f3f0f4c8eb42c584260b147ff45338a661e7a626c9950b4a266a60bc15b074a10825eacf8f14f1008e6269375004517b62f68d1c841b08340384b798b9609842708d2b1149242e451826091931ac42c7489f93da270c7bf89948ecf27cc2d28a1c8e9b270c10e8cd48047008c7788c4c8c5f1f1432b8edd10160b7c782859305ea4a6a2aec6572025008e0118a0884c316449ed85cc8047008c1309324868f365450e426184c22712191cfa50db509864ff80231cf23a748a78023140616948078b23189a0254416882921760f143bd8f5d04c225f419186d322f909867f389ae8047008c838826086672de44ce43239712305a130ce790c12181c4e28a0313fe37ac1308a010f1e1ae4597869b15ce2b0c83d8bf31d8600e419188bf118222f477d890b1229098604a89e913fe008c4e285610c12181c626855d12fa44441308bf3105626bc1e283d51116221c3228b6f1e421cdc69584610e9909864e280a512fa158430486070f9e1dec3cb88271eba220452f88c9113e098436886d3068e25842ca862f150e025c1998fc9132d157604a89e913fe008c4e28c4d0aba26bc5f9877b0ece130c7e491dc8ecf18247ae88c90c0e1e5c52f89c5079a15843e782610da21b4c4ec89610b2a05744a1804b06d6265c0f68fac8abb27fc0118bd50aba20ac1e2876697ab313426191dd0dd225122aec6070c121e5c7ae88c91126297c41382ed012a27a401189c50ac231343e782610d6a1b4c4b0859502b60574317855d128a265a2aecf9900e23ff2130c903171209846db8b6f1ec22e0c2ae842108ce4c8a5e5cbcb23422f52801cc570caa0c5630486071056202c18a828d05b62c9a7b0cb831b6e18f2796c6b5160e3e1273cc02313f939264e185a51391378e5c38f4128dd36464c38c8f130131360118c4c8e9b202c3a6867a84e701b48dc827306091266231845b0931351e0d386571ace0b7416f87c50cf22efc7824cb39a5621fa629cbbf18d2305e3e28b6e977f179c7964b9f9b2226e25c9c4671fbd231685c884f9e3e475234ec6e922a912b64f9865713dd008e4278022831b264c368899c8183110411e40239412030470389c5196627145c980c1004612ac3158095140a12b4501877f118a08043bf831321724d144158829078a182c44588bb173e280432e86bf158a063434e4b9f94b24eec2c3849f00b523161be8b9f12c112b60608b93095a2314a3344ad895a208a5c9cb9320052eae7b08a009727381c0604a8f8b5a2eaa3dcc1352a8919be0b090c08b2b108c85e84208183030450444999b822dba225c6eb04ff07b4a1640c1818233ec4ff89c51c921dec0608023012a28144f4827f06a60cf44b094a1132d09fe4d783cd0f1a1e2c3bd862b04fe2ffc1ed81f10b5a012c2898997056e52844b0427f935e0f345478faf2942305a07fcf231a8d03064e289ff0f723a745c98a050182008c255897d1cd21b2c414882b268a3b741eb83d304fe2804a3192730f3241140d380ff1c9509fe69b86cb0d2209fc7548a5f10e2222c47c84990896202470c8de3262e019c53f866f0bc61652225c80b1a56118422586790b8e39e20c6c18d03b91ee65c980c1012a20ac1e283d30f72265a5c9ca050182008c5c98e9d13fe1e1450086cb0f1a1e2c3c2877b04fe42e45ff8039117a25f47348edd177e25840d393171c3252bc4324bbf840252840ef90ed132d2e4e4ff8a051d3a03041908023095618ac411872914da040c3c6878b2172221c3658bbf08d2178c33e91690b290c864118c53148a1c64079839c83a351ac7ad40c1818207449648a3b145a468c6b341d18182008c255862b012a0bb419089d5147627e451f8a2d137e1cac3658657175a359c17392af171211845c988af12063a8c2ad878103a13a8e3ee8c1d056a06aa190c0c12591068676e823e8183030409f83771412280c50289ff1bd625f436581a081833a8c504809526f627145028a0301820c82802c30f06120dac12d432193fe2cbc19089969fcf0e5c910832521d24d0a751ca091d4637b44e789d113963f9c630c3c518c13f9e6f6882a9d47008c5028ea320dd2efe4818bbe9d471bac4a28fe699ab2cbc4ca440f90161d3455f427f99aa09fc30b861317962f5402080f316890d2619e8c34804728244e280231c0e0d24502840f00451e1e0798030881f2bf41e983d5079a0f5c04a840f1d3a26bc04a878713b11ee619287b7a26a29123c3c0bf0f0e27fa13fc7b90f6e3a6413f47878c56) (ReplayFast.packedGroup 6 0xe0c3c18f9b05eb065c500426d836e008c5f389c5067209b401183131f0601744be8e691d3a2efc0db882509be2e8c6d785db2462019c5028a03128615442cd837d12c20bd44058d9d0cca21a44318d6f10d50bd615b82db05ba540c17a83831f36082a136c1b700ba008c04a87570f6a0c9413680eb1c4a4c8219cc09500463e0c02e897d1cd2386c74e8339139255344c889d11b5e2a1c2c782d90aa2116419289cf17d236744328097024b18140928636812f226c52f809716790ce60118f8300ba25f47348e9d177e06dc33484df1746176c91880670b1e11641928339134626842a883d11b3a202c332886510c6297c6b782af0f0649743ec85571abd0f460118f8300ba25f473485db0aa2163c5d1806724622efc412880926360b6c16e950316f20e0c1578783084a107c31983c50fb2191439888de870738041f5917286732e8c033823d14050c960db805d00461d5c3da8bed1cad08f616c92310bb636bc6ce8be910ca21a444d88a5012e3dec746823d04c106de70d8095148e0ce402e8e1b014a008c4be8f83012a20340db8e9d177e0c944e4954d139627346a88a870b1e0e0c32a86b925a629cc23089d11ab247f46598d1e864b0c944ff40078cbe198443280070f1223c473593af08d90c9674e8e1b00ba02940db8339004625f47c183250707008c02e80c7184a3eec4364325977e29241c185db174648c4543858f14e62dcc1d283d11e420c921e8c5db0b1e11846348bbf1a56365445288ff0c0250721d2cbbf0c5d0e0e1c18a1e836f27fc74e80230672017470d897d1f0606dc42180c70f5627ec7df8b4b1a822efc31789cf1a822e7c3178eda836f25f40db89c50f6a3cb44be8f83014a28141c1cd37064b2efc1928edd22a506de7c18a050d960e0c2ed8ba30b1e06dc1d1cbad14050e0e5df862f14390ce602e8e1b00460254523833886df2c347da880a867325f47c189e9014a0ce21a4cca9219d0ce623989ff138a0c964048c691e423b7432c828394ee3c5c18042599916202a11ec60107a108ee1b9856e83e318642cc917b242103064f8895f25a23a2c88e405d80ba022e011809520ca291a032c9f31ace27ba02ec0651c0e27140118f8300ba07c474e84df140201942ed859100be2a842c7808b20ca48c450189af12c22b1436382e9018228144218a9b14f61d843b485ff05a21dc471594711c3e0102060ca0300463e0c5ec84910aa20302045c02320ca0254201808b1dd215e46d18195229646a20f8c05d00460194832866905da3e0c04781f11d3a371411d89fd135e27142ed858f140a280c4b0837d1aea30742a882590a0a21ac6ce94f684771d8411d41f18046419404a84030116523c7748579032a368a02ec0651c0e0172071c7b501d62184390839f2236463c75540df9d1e2b1202ec4df00ba3a7403280231f062f9c5268ba300be0c3c0cd81bf1402037c51b89a112d61afc0ea820b056e273a06fca050e36531202ec9c5004601948328e9d09be017456e836f1f061a44334858f08b22fd452a89970b22163c4d783c705c230d460b804510162814704818f01c6199a02ec0231f06017402f8ba280bb4194a47830f20fa10240ca805d01be0e5a071c2e11b3a2fa44058339074607c407280e31aca0e0c53a872f099107c62e8870b0725037e31492d480cb27fc26f8e9d00463e0c1b780df018e019470d832503e2292450289af138a40ac2a8858f08c240e49188a010caa202c174886514be08f4a4441f180464b1c1928f83012a1ed468b85870ebe29b4128872708ae016c03e921d224d019670d802301be031c37f8f83012a01940f889cb143228a44f7899d050626d42ed833d05c22e8c40580450b1e2bcc9188551088a38240c7866683e3019470d80df012a13744f489c5132e008c7c180c706920cf49188a050d9615444d78e8f078e07c21a4ca1f133626cc7a1833d05c2163c2c8880b08d2118432a865b0692011419c8f0b074a0e8c5b744dd80ca386c01180df018e1bfc7c180952a9a27a42ed85e70bc6287c4cd89b31e861b2c19e82e11016195432d865906920ce41d188231aca2dbc3948393116e3ca4120406580ca27fa222c809088a298a032c9c51d3a008c06f80c71f060dbc81c84df0b22017c187819b09ba29242c78c69207213843358a01140a15443a080651eea1a6a270ca4928c619da26ec4dd13b1137e70d89fc89bb008c4988f83012a207486e858703890dbe74e80231c3626647c142b59f323c1211dcba10045037e70d80df064a0254011810b047627fa12cc5db0aa20ba412c82e709ba13846af88690dae21aa11dc13f1f0620944f4823b139e28dc50e89b90d96176c918902b1746154415a805f061e066c73c90d912d6433c1a98e0a847727a44e28f830cae202c176813f06260dbc81582e90e2e176c918825909c2137c4328a5f04761c3c3c18a048e2f3e0c81582ed027e195c5b38c69143e2e1c15a84610f0237021b7c9bb13661b2c9c790cd174621ac0c3804911090c9601180950806022c19240df81be042e75f802281bf27fc04a8e1b00463e0c176810b0d963a7406f83772056366c2ed85510e2e273c4d0871d06de48c417081f183e23c4c7948a5e8e2f1b2c2ed858f08c215443958d6705c20ba44c8886910d5037e04a80231f06386c176810b0d963a746348717139e)) (q (ReplayFast.packedGroup 6 0x4a2c3658a1d128e26044f6823f069e0682136c097012a012c1368e3b05420e0c130c2f5228a4d5c4ac893b12ea2f1c03682608707025c945800711a60e943018382874b03cc5224383800e0fb41898415105220b4777877b2a1e27ac5e542a1928e26044f6896500da4c2c603429192820d3c4bd426d812e012c04a800706c209b4150829086430b6c6f2806d16b20ea47024291852228044688d4c85430c8426489e885230d84225897d13b227a44a1806d203d09b610086cb062626044f68edd07d6112c50d8db90caa2b349398bc90f320a3409a9044842345145d641ef9aee2fda0d4d07f000d03de1548cb91045012e50289ff0096025c00380f702120a8402583c301ed06866f2862e81ef025c07b854d13fa08440d0898f12e626546f28ea1194a3cac76e8e01075206a460f41a18422025c02580a901ee153498d86cb13fa20340d08e3b228a4d5c4ac897515123fec98b8d512222202c14881ee8343025c07b854d263627f410881a104023cac8418f55110e297c44588d9114622ec2228975151209b44d641a18c062b5c5f181a10ded084604b83d101ef281407b89fe824f156442040f7824e012c0548097000e137407b810906d2141207bc3770a9a53f410889e90706138407b43838b4a1b2c6c881a1074a2682108c3770b120e0c2be854d1b223aa4753821113411376093804b012e001c1b684dd0212141676592bd0b460c2c0cd89e900be2eb457d89e089bb1b2c09383770a9a13744d0815912e5137604b8377047e13742be89e909c316947959083194e221c4388a5f11b224041368de3130d13766c0823f8d96287470a91c313021f14558938f030a08fa093c9ff0096049c1e1854c824f012c1e18997012e012c09384dd09c20c82136c2d92222202c1368e1889c30ddc0548ea9034213844af821112f51386301934d0a41137636583770152001c20a880d133625941e1898105b2069c108878b15f21f5439f8d1e878733640034211a1061b2c0038415101a0b649fc81a7180e221c7fd811311b20f0c13184bf004e08443ee8dc709664e82093c99706420ddc02580530342049c4f441a18b4a180c26e4127800e0db410080a91dfa049c4118a6d01062762029c09713f9012e50289ff132e014c6968097034227f44d793c91af20b841ee8ca500962ffc0488e19101513762ed8ca712162fc20d0ca0513fe06841d98a028993176c7a343b399c21dfc630438392ca25ac5d7877f28de2e1c3958f2b0c062c7455d40f7934203dc4b942619fd63ff20d0c1a1012e41c419041a18642014c04b83830dfe0ddc9a6882d078a0ecc13081a113e90ece0038399196e0224aa341a19a5a3aa4777882d04c213244f7899512f6257c4a092d917e20f9416c8061110e386481b4053940a0ecc02981a0888b36c48848d7905c20f747fc43b3800e06841b38097012a15bc185808907320f148eb832083430ecc222810b034111161d98377034225f450189ff29fe05620d0ca29134628dc5de898882b31cac3e281a082a715340038415101a2ebc4d0894d130e0b644178b59178e056413385f102a50ece04b854d0402137498d83b3088a28144d78ea1279232947958785111622ec858897d13fe265c41388211dba077a26fc007082a26d44dd8975136e1e1480144c9a51613244f644dd8dfe025404b837713d20c84130d28b0992176c301933719aa098441488a317fd13262a68a191336251c4c08a9705b23c645e34491944e2784868901e80a726bc9e487851402014c0034473936a26b45b389aa88d332445f18bd71325111650f899b047a26ca1f5ca1913b62a5c80f43d18afa0ece84391d7104e42c21c1c0970afa475c1e2834998da148219cd4b513650c964fa85a913c50bd6827896081cb33a4003405185c20394048805085ab222c52f886914fe178c54342af86da0b52148c46715f62c540338f0a84db001c20a880d00ce4c5c17f8267078508f67508c2c84332814085c9af0216280a0dbca05140626bc504810b9b76265a04bcf27000d022e4f88ac513e5001e045800680bb09845438d56800f042c00340238d8a275a003c9c500ba008c4be84df036e3e0c74e85db0b1e116400380970eae395c343819b16e626bc2018218812f008c02e897d09be3e0c74e85db0b1e2e8c033923122220a4413681b70cd250142a882f504da2802003c05d004625f473484df1f063a742ed858f08b22e8c033923122220a4413681b70cd2209411e86ff0eae395c473819b05fa0ecc1578551000e176c2a8858f1746019c6d7899f0692025c7358a7e855f008c02e897d052239a426f81b71f063a742ed858f08b219a4136823d1cae066c17e83b316e61d5c47386ff1746019c9189111104a268c51889bb03b61ef41578c751c22147c4988040855f14cc2f686370c6a149c5c1423d8bb6163c5d18067246244441578551047a0bd635f8007800e202a11eca2f047a267a157c9a3047a28da148c05d004625f473484df04da3e0c412880905b20b6c16e8e9d22222e8c2ed923105e6163c22c832506720f442a88383055e3e6c20f829105e90f4601181b700ba26ec51b84030eae395c3438219843243e219cd2310bb6268c4cf855107061afc90b4325804601744be84df1f0639a41368e9d17460bcc91885db22220b7416d82d9101220945bc8601140a) (ReplayFast.packedGroup 6 0x39471d89af000e014c045809701ca38ec025854d00ba020c0008415101a208c570808d02de03cc4d0898712d627cc3b3811f05b2017c17f8301034617c42c840e58096042c02e8083000e0004072801b0de20db4025854d103e208c570816f01e62a0c08f805f011a26844c38adb033608d4118842d18fa5292072c0e50402012c045805d0002001c20a80ed01ea4caca5f823f024e519a07ac6e5142903b6003808b13d20ddc2a680970b460394100804b00ba020c0008415101a208c3948ae1011a040c0b780f31342261c4f08d83023e0b6436b8b1d0fba017c17f878d04c6321c2f884630b2d0396025805d0002025c50e8b710671023667083c50b75022e2be805d8002025c04a808b143e27d430185db011a28dc02e82191e8e4c3202ec5db0b4a180c4c489a317c60b6499b8be91b3a0172046c0970116287c04a89f50bb6169437f8cd48117012c6c080e4810728140418001000e022c8e481b90db6020c00381ef0116410404488d30002017c16180971c0e02345fb8ba328d502369458a1d128e38544f68965248e26cc2c888290bc6379c5478ce08117025c0418001011638ec04689af0177001c3b688d2811b025c0458e3b0096023491a8c8f136502360f7804b010603d411b808d17ee1324a35408d812e07bc0258a1d1c2a09b44118baf0b8e1ca4388408b8096025c0f7808306260004003841504023b0407680f7265e02340a9808b14a2261c4c289750cba2f2440586090c0e0b9c5738ea12089022e05d82db011607941a78b5928ce0ea41d583e107be2f1c7958e010312202a0f2c94d158a252a045c2db011502ee4dc89b70d7e197405d8ae682a728746c78a1b136619745e48acd07c20f7c47540f781da0004041804b1d82080404b8007082a007c0a994bf04c203dca338ea5108215646c18979135643d44ef40ed8002020c0258097000e0a2c997808d04aa4f9a046c6f1000e0d841f688d301ea318c58f8a4f04a602340f280ed01463fa2145cec10626105400f8153297e2fdc50e898114362ebc670865d0ff62b9c3068d592a8909b64a38981178227b2130ca1d13b6286c5668829026a4fac3c884ca84333b04414415386c21b9461586a481cb012c04b8e15210d020e5028001012e07bc041804b1ebe0864003881f0ade10a44614083812e07bc94580e50002001c20a880d1c76012c041805302a6265c6f9897d135e280c4a1896113d20df41e288271cce0cd46f385bb033617c46fe421181822652041c04b012e07bc94580e51b22020c4f68bbf251634b44cd8a1d128e38544b289ed248e0b647a5908300da379c7548d9d1a1e0b520f7c04b012e3d7c2be40e58002039410080010cd2025c0038415101a1584025821113fa07bc30186090c0e265c4be8a03128627a46f983e31b761dfc0368e67066a221c4388267115e24042f881ad0b2e19940c284ff0e29084602580970402000400384150b02276436b826126f64ae410889fd024e2eba130c0010b0209363729000847f277c4c98db1135508465c88d7083df342c0a9c15313d1020e3018bf71a16054ca35404b9c0e000650289ff0096001c00091c90106066c1d140838002020c3db804a82b305640d4d22d2825020e025800700020d6c8e49041012e020c0d492e5078a352c0f790d7141507be874822314ae1c9419341a986b605649168179284648120acd0e9218642ac1114083800e012c0009041239206c4041805303de1b6a07acc0b000d020e910921d07ee49da000c9ff00a6020c0258313012e001c0008e3b040203d49bd92a917ee3a846528f2b111621c450088bb1202280c48a8c5681eb37cc1e2907e8003020c000804b000e056410883ed03520e5c9bd80f48423084491a41a9800e0d8c4698b9723ea477c675816f03e62b1c00586da82b3001c0258099135e020c9bd804b000e0fb41cb80f5846e2ac450140999fda26ba041c9ff0002012c04b800700a6020c04c8e3b0712080436583630152112c2b08ea1194a3cac4438873002a27a458c89d881771e1418a88288107025c025800100a6001c77e83c5013238ec0d480bb0106291204cc09700a6012c4d78313000e10541bb83ed11a608fc1cb856117ee180c310824d01ea1dec3c6878b0f0a20b459381211f5e010435b863b13b2152c50084a10a9100060258313012e001c20a80952516056450c8949130627bc0368ba3000226d411f9477144e2ebc6708f2b0c122c9c74f80991f0a1f6c3168b5e8133001c07b8fed149100061a7806d05163a846528b7505b63cac52f888711162d645e388b110e622741d481ad150236dc00085970132118c79d423f800e0fb40d0cc6d0db5056604b80950096001c13681a1047e38ec13083ed13d20e5c11b81591c422ac44c341598d960bd40038415101a0564868896b180e2ee40d388091ffa47f42f8423f812e025413681a10d96012c003823f26f6095407b8f2b28ce0a4462f8e5311820e0c6f1834f12990a4604b809525161b2c13680070096068411f937b01ee4ed4a338f2b09be394c15088c1070503de003836107da234c63180f7086508fe94586cb1fda3cac11f8ea1194a297c44388c107060a84148834f129a314c6f142a18d9632947958ea114be23041508de5064218bc4a64383930e36446f142a193e651ac5fb8de2847f26e40ac89748343)))) (q (q (ReplayFast.packedGroup 6 0x4a44375836d135e066c894844b16720b24671425592fa0866007815303de1b2c502400f93d227fc00780a50a9a0b6c4be8e51043203d60c4801f03da188c1fb8bce801f000400782db0b461f3c07a8a2b252e28644c189dd16b6389c4e589b5212250ac40a88110dfe031c1de8729203228b423190bf266e37dc66a85971b9201b44698d45066e267207ac00f05b6168c4be8283018e095413682e701ea1ba43d5884b059e4bbc40285391071095600089e50f96535412a42838002003c16d85a312fa0b9c14182df1f0e119c0f78a330caa103a173c2e703de464436885ef16b62702173c00113ca1f2c51089d30da23b7457d8d51081e202432c8f2114ed0a0e00782db0b4625f43e78153008607bc8c886d10bde46bc4f389ab2856204466a832083df3b940f7880905050b6e4f489ff001e0b6c052854d12fa39441678a47274a003c16d80a50a9a25f47288c3302a60bbc5118a3505ce3532177c2db001e25f4052854d1ca230cc4fe85ef14021ae4848933725a61d24879935e85cf17bc1778ffc85b727a44ff8001001e4c24007897d09560b6c52382df8f9e0b9c06380f5a552202c7c180c705be00045198a2114721ae42ed8edd0f8a2efc07a858e85cf000420a82e71dca424416f828303de1ae450d9391146a2da482e93371bee3c4482b806d0657354c31e42df80024244772880905ba0b7c0f78f050d724e442c742e7800228cc6a686b905cd0b6e0078a4712fa0b6c0a98ee510160a0e32d828286431ca417ac7a318b50a0e32c867305050b6e007897d05b60b6416e82df05ea0bfc77290911e0a163c18ac00128350bfe00089bd1fda269217ac97d01ba0b9e000880903de281a007c9e9001e054c15fcf830bca08fe063942a80d303cc65d8dc8801f27fc007897d00d2086605f8153140219547c381ee80d325f4034823f0b7a15cc007815304321ad48e886b9003632043e184d90a8a34e424e8489186e146c4e6864b10020edc0a694f0847f39a47288b3b190211248968f148433086450441ef9dba07ba10cc5bd0ae63b940b78a010caa3d443cc8b63138a258442a8175186e15ec3e1406992fa003ca01815329c60d447728edd03de202432a8f1b00d2252a0f7cee52122454a0a5c679238209a4911400f801e25f422f80c703de25f422f814b008626d20a5c97d1092117c06395592636010c11f4077909216f42b98a132ab5003e4f48001001e25f40a580770f4602fc50389ff141205bc4b08fe1186e08620b7c6d3034e3b7477290911ea64c5c5b78f0526dd003e4ff816f057e054c4be814b001e28241618855284a3b946a08edd0ce625844ec81a70daa3f1453b42d5866e552c4ab416f82a625f403b87a3001e02a43e78fe100860b544da947b292a05bc36d42d592fa054c15f80770086003c7f08d410f4602a43e7949505421ca465d8b03135645146fa42bf82a625f403b800f057e02a43e7949503462824161c9c52696265a15fc0a90f9e525414842a1906e362c2528ba70db50a46373890f051707cc36d414b829639a203bc9ff02a625f4007807704da3fd440983b7138a09ce1b6952684db3fd46a0946d28fa456a03bcff5001e09b464084a100ee4d52136cff510260edc5c789cf25f6256a0a5c54d0296394212ac6d1081d003e000800f08be25f412a89f704c3010c4d642559092117c063897d03de55642a6931b04aa25244a68bbd127109567668a9c847f359c4dc41ef800253546ac89bc82df07240f99072801f27a44ff800f02de1e94000897d001e05bc0a9894300da07bc10cce35132d07bea018f8b0346079680f89d8834721543d186e70ae62c5c80a80fb058e00c40b98c270cc63a620b7c97d13d2500c0a98ff50a9a204c1de942b13fe250c034c06d0b2632f40b7400f801e000480581a31fc20dd44be81ef138627bc4fc894113ee257c96c834b076e3f7453381e50da601a403082fd0e8e275c16e820790fe3f1443441ef834625f4a01900b02a642440f789d5145a254c1db827283df3f840a9804306ea3df40f2c7a30dce3454487914d093e07cc91c80a106560f1420094151351068e4be81531fea4d520a9c001140d052e42a82cf06c2025c311400f82a63f847be8fe105ea1e8c42a86e70ae62dfc68a890f229a20143fe922d093e072c0f9923905521ca465d800f014205b40a58617034607bc82989ef03ca257a0f7c001145625bc0f2c6d3034e082a0d1c001096a262a0a9c0012806054c00f818927d225f46a081a313de257c65589f2834735047fa8813077e124431789fe83130b3c3748b4c82a70004619897d02a627bc4af89f3095a4aec4fb4153800230cc0a98a39144e25ac8688ff51e1e202460341539866054c4ff865729a505be4058cd105ba0b7c7824153800215cc42a94030e523fd45f093951456473c4b780411a8e1af2085c2070ca503de94581090b4503d65438f0481db0f6454540e592ca266c50e8a231636286a06ec6d312c102ee30380078f2a20a2000c007169e000204bc16d07ee10ea046d4330871022e0cd929c8107280c38d943a80030004865800680bb0da40b7808101b9012e36c855900262e2c15f84590fba2a44aa9400194120004041804b000e0da43b58f8880a7439c4f6404b80960174000809701764b34000804b00ba02ec003932f1c0e53ea025ca05012e) (q (ReplayFast.packedGroup 6 0xb5436882b9018e117c7fa8ed11026160c9fd42d592fa010c17882d514090ae615c83a982a600945028f83018e3fd463d8c5d21b63d6215cc02505723e146a0821f29ad0ae60a9802512fa010c17882b914ce0b5451b87b313a10b56063845f13710ae63948ff5018e1ecc3da896d137627440d38a85220a2c144cb4025804a282210cc2d903fb07f48ac87d683fb220c4958ca9190e31fc3d04025801e15f4012897d001e162416a815303fa27fc53486cb0e7a2f6c1c385df0bd627247a68f5914fe3fb410c899a83fb3ad47548387195a3d341d4873d18ca0ae41788b6f03fa25921d4c387143229fc2ef860317ee31745ff87d11b310ae663282b885ab0b544ff42f59af61f6a16ac2f5040200943e782d515fa054c1c3897d1e9a32b40218a690e7a29fc465812d0fae2ffc9fc89c5071326bc7f6899685eb054c01287cf05aa2bf44be800f05ea27fa1c3c74320b50bd67a68cad1d5218ac2c4873d17b60ae42f482f116de25840fec8fb034e3c3c9a88fc510123c2c0fe888685ab003c2c4897d004a18ac255815313fe0ae63658f4d195a3aa4534873d17b617a44418a7f10fe233448288ed0ab6316471487dd034e0ae215ec837197d07860f087fc852727244cd83d31c19082e3948ff50f461c8438f80fb0dce33245aa915481f71c8407d87ff05260b420e4c7a30669043639482f51fe90096007857d13fe28240a9802512fa04340e48a0483c3332438f41c9a6aa3fd40adcfe1058504360a9897d004a281416786e9021a421c2b091d7104e27f408acc5d0bbe1ca45d8410d9dca045435a86d1140a32b400780f5059e215408688110bd20e24768899314fe2dbc19b93f914be147c3059433105210e43bd8f5d02e6461465d89e0822b010c1788a050dd20b3c42a8a03135e1e8ca3d8386821b1ba43948ff50f464612012c02513fd037662e8a18804b00945044047901e3d3a012c97d001e00940a980471f0a1b4c6a080dd05ee299c4ad4107a1720ea206ecc5d12c9011e348858912c220442f585e91dca21fc4768883119a22f45b78a7f14ce069c78781e126a23c2c9fc8adb14be011c3058f56804b25f400785890416009406e87470e921a440218cad14fe2dbc4508107076e383485c83d514be182c414852d12c22ee49ed85d2820f1d243a38cad10fe23b444188cd117a256c0f0833705790096000820b12fa003c2c48a3d239e25bc67689d30b4e0ddc85c8025021a0eac083815b022a180c31c86371dde16bc637410d8002274c833810d25590096012850d0a1e140c33c90490cb619647a785d10d4e2292086c00113a625bc8e7872904ae1cdc8338fd7039228e41e281cb20e61e8c35990472499041e85c82d507560ed480b8bb905fa19e40248107021a0b742e884210b9a110c1ea860b14c10eae85c8da516de0ea67ae933f294d0b5608a83a8841725f4348800f0b12105406e820b02a60b544b082bd8e9232b43a38883119a21fc47688bd14fe1ccc0d381e11ff64fe44078a5f0c16451a105c313082a25f4348800f0b12054c65687490e8e220c43f88bd119a23b44b081e1834e4d4415e820b03c200146b1865b1a524d0208ac115022e0c121d4ce450bf90e965ed873d1026045c84186cb1d5217a41d28a7f03be42e40b743a597b617a4841873d0d96099c131905914e21f5c40486591eaa05bc44588c11c3222ec27290c906320c744138d6087470f146464389816220cc61b4387a10a201401883838ad60dd60b9808c83bf29fc79e88b905c20f748848f1f2142077a087c10f2399009e08b873d0642202432b865b1eaa05bc45188bf11b6233c2fd802704820f041ee8c011af10d461ee8f55109d0bbe2da801305dd0ace5ed873d1026045c7548b1318ca17a41598f3d16de4d1485c888685671b2c13382b30cfa1f74aa984b31ce90d2e11b94ce866b15cc37394e481eb30cc07a4321822e19dc101931e85ef1b9c2db8b8f27620074557847d1dae2c5a177ca7f10fe22ac44a941f00e90b6e2b986e70ff9086616c8f55210605be52f8bff15f238a2007c001001e05bc10c82db13da27dc7cb8f830bbe23ba16dc001001e08640b782db14564a5c50c8983145228942d2881921222a1c40a83952a060dbc43f42e78d82552216dc00f043205bc16d82ef03de0b9c7c142ef8002003c0b7821901fa288210cc9e9001e05bc10c8983000228ac94b8a190b4a2d6c4e58a291c4e02f48488f4d072a50ac1778a2d141a38f43da838685df0004515942b1e564cdc54090831dde267430182c884330004007816f05b6054c10c80a50a9a39447f6804301790b9e2f28bdb143e169416fcba300da525210cc00f02de0b6c523821885b700044c589811e7e26220b7c16f13d107f660384e5008e18342e9416f82de27fa0eecb3314fe1e6457c8cf51172198477a81dc82df003c0b7897d02a607f450242c98db60a0e636824f215639720b7c9ff001e05bc0a98f830bca124a136c82b026a16a401b8e9f051a1f6c0cb86a1092e17943074255806e3a7c07f416f8002003c0b787de83df00043ef416f93fe05bc4be800f03de15347288fed15fa054c0219143235a0bda0f7c16f12fa00040078afd017e07bc503416f92fa09540b789fe84ab15346198e5082df000412a897d001e281ca018a050e7a1b2c5ed816f0bca162c4b080430cfa) (ReplayFast.packedGroup 6 0xd94055811507120a4c04a8a47065e27e450b898d1476164440a88110e720bcc13582c110150cbe4be8a0306ca0cbc35ec2fb132d0cbe37083ed11a60e5c07c9483155e0cbc020861d094621ea2e9c5df0c0620a477793371bee2d4c43e8e388713045452d90268527084c4908dd8822b02ac04a8a0906ca291c16786e1022a0a4c162837714060e2417d897c858b296c4be42938f461d3c62d82c51bb102ae14980ab0ba64bf426546a5942e511a2e9c9fd0f9e0d9433482930d4a02ae14983650cd21cfc05589fc8aaf17941f5cbc1292902ae14983eb1c7602ac20a87330ba6149c26f844b21e61b1c2ab85a50f9e1bfc35e8d1d0a6601a416c935d0ed30f143b0d3050db51cce14983eb1c7602ac1b28b6912fa17bc40a826b0b4a19a4657873314021d7e20a872a8eaf01b4868815f872224d2055c4150f9e25ec27b89ed13e226b44af86c7195e0e4487989f3148e1d5c4ca9437123e4fe475d90d5110e2dbca2688a90be6083c40890bf0156057a3abc41506260d1c1e843eb85260d9433483eb0e7f28d44fc84cb1446285c4c680e92122191440a826b2a061ccc5628a3a8e671f3c37f873e87d727f43e7836505260fac33486a5948e1a940a983650cd21f3c2f78b69266e20546fb826b0e6625dc8498de90e7f4064286858e8e673dcc4e246a592f613dc4f889c30d4a4a3c65790f3076e3e0483d90bb0be6221c80c8893211e09a40ae90fc84c3098427b43eb93fa0a4c1ef89e9082a0d9433487cf0e661cfc0a983eb12f91cfe52387cf0dfe347439bc06915691cce14983df13d2291c1bb84150f9e0c4c1f686bd02a617bc5b488151bee09ac4be8a0114060efc3888dd126f200a4362814d2a551af63e786ff1a3a0f421f5cb690bde205413585a51bee4cdc84895030d7a2b142d285ef2032268428690bf123e165c0368d4487bf26bc4be804302a50aae3a78829055620b217dccaf07bd0a4e50482fb052638ec1b289af13fa0fac4e2815314063e044be43eb8a920faa398c9871b9650544e743eb98921dec414882b0c060f141f542fb94120a4c71d89fd06ca10544d782fb0e5f2804395c9610722280a17dc2fb0af9155e2ab8c150e211af66578a2f133e0f7e73d8dd10d7a2dba1a3c6030bbe2c0456b42fb8c061d3c56b882905570f143bd8f2e852725f417d829307be132a149c1530e560bec1b28043135e0aac1498717257227147c08dca85571bbc10083130e2e4ae44e28347078a2d6c53385df0e5230c423d82aa8e570bec1b28153138a299c3948b108e4b25dc4c0852712ea4fec8119416868f286c70b834722de28744ed89c910562b9c09a8791076e2cc47ce471d83b2090238dce7d1ba229fa17dc153059e0d9437782fb0e2f1bbc3a787168e2b31742ef8125245d0bee2b082fb0e2a28221b0c3ed06c21bbc3fa87179862148238ac347022a15f2388cac317ca1ee45cc470fa8f632d2385c175159200c454f92751e911a761f68d3e816316dc2b980b127622e3c8148173003a17142a18cbb19e61a7236ac03f0f4e46021c1c7a310aa0b3c3748e31100a0e0c65d469d90aa16dc814857301624ec45c78d1102e6330400e8aa925bd07863d18fe50e3e0784664869c86331e345ff952107ca0c62369cf5d199a221a35ecca719b900060008fb0828700040a1417f800205fa35dc00128a5016600080588537000414d46b7800240c2353c00118ed1a9600095148d0b0004a0440fd800203f233cc00128b519ce0008f368cd700045dd46678002472a332c0011e0d196e00092ac8cb300048f346458002422231dc0010d0918e600087ec8c6f00043e54635800224a2317c0011265188e00088ee817b000405e46218002403230cc0010d7518460008f628c0300043ba45fd80023e5a2fdc00121e117c60008fee8bdb00048c645e780022a322f1c0011e69174e0008fc08ba3000497c45bb80024a122d3c0012755166e00092b48b2b0004828457b80024e422bcc0011dfd15be00088588aaf000451c454b8002215a2a4c00110b514ce00089a48a5b00044e945278002262a282c00110bd140e000895089ef00044fb44e1800228f226fc001146513760008a208997000452044c98002279225ac0010eed125e000877889270004515449180021dba225c00112dd11263a49530885b422ca5142e790fe3a7c14688f705cd037600080dd1455103e414909b10210fae0348398822b180c08a43df944627545ad85df0af90f4603488d2879716bc00b43c3880649ac7b543c18002214201cc6b9218a3d4432a848b00723ebc1eb909d10ce165201cc6b90caa1e64862827500720eec466888d10290ed61d483ab87623f4a1d4cee30d7219543cc8f5126be35a47e84365812a003a1a4c85519821ff43ff856b1dad0bc6a2b8fd516dd0b56a79803085732dbc53a88b72369069e3088520804b27fc012897d1f06003c15c86cb02a629a439e838700863d346328cad05e2069c4e48f59143a08661f98348834f2dbc36588250d220b543d989a9034e256c1b2821913210d960f690f706ca42920d3c1a71e1e371c4048f0b08b2301c030805f27de24f216ac21f139d0ae61d482b902a600944be800f05aa1ad41d58afd076a087c53389d0876b00047c187291fea03ac3d987b5292e2074a3283cb0d56166409d849f166e13da1d5c02502a6))) (q (q (ReplayFast.packedGroup 6 0x1641ff91f519d62b1c3dd804109e21c7c3948521001e27a4829924080f726d499e89b280cf25f40008a0900ce1a8c0a9406786ca00045048313040210540a98a5b06ee01eca5f826105261dec6dc80f500ce27a2149d2e5105228144ec812713f909862b09087068e36e207ac3ed072e091c07a8759090613b4288851c81eb1e1c469407b8002296c2b092e506ee0c4c20a84ab0de201ec4f4909113fa17bc0338a052a1e1dec7a68395051a29fc47a8a011bee1afcaa4406796d21ca454288d28003019c052800100ce153407a8d428003019c052800100ce1534425897d1ca20b3c9cd400192fa09840338e511cd209cc42a82cf0a9a0cc400083ed086909864be8067069e250c13080671ca202942a6829313d227f40a985610bde205417c859085270d84055426180ce39441a780a50a9a003c149826112850a4e5048f8702a60a4c4ff8ff5255254a2149c0430ac2105418989af07a20d1c4fe42618de601ea073ce37194a09d2046c38f1b5220e2033c06702a501be7c6826080cf0234037806712fa3e0c0a989c517862d6a04fc5df13d901be0378b8100cd0236033897d08be296a037c15300de1f3c0338f8312fa1584155406f82a6019c4be806f21b6296a037c36500ce3e0c063897d140601bc20a8825011a027c07387290de9039e4258298813f296c1bb8a010ac2039c4fe85df1ba2333c6568a7f132e258447082d90f2604941f48a8a811b25f452d8a0106ca019c7c180c712fa280c2b0806f0cba02344cb8cad05b227f44b086c7233e07545e2869f0a621c52046cae507e61bb47c189fd18ba1ca444c847b193101be0a9806712fa031c02c8a5a80cf023404a806708de019c04f82c280cf282404a808d0712027c046809500de019c1b282730526054c05487cf094652544bd89f3132a39ec65682df0581128e0ba85a1203602fa04fc095011a027c1c4c15312fa250c82689e8813f0f7c037809506ca023403380a9013e0e22237c4cb096e26321c4c7cf017e054c1558388813f1b842b985bd17662bb404f84012a9d0986130897a88af1b845579209229a18742e180410946150c9018648860b0fdc21b42c392fa0b0c0a942d58eca0b52056c06d0b26443c5e3406f811a019c31583650cd21f3c037845702a625f418280bf138a2d6c2f28a01015a27e2182ca09140227142c4862b0cd21f3c05685410b9102b61db8b5b102613a42f485eb0ff641eca2b88e912062dbc2af82692182276418280ad08dd150605484e9995a2d6c53390b920f6515c2f488a90cde2dba22bc06f011a019c1b2845712f912de81d89d488af054c24089c507d73da44f443a38a1a0ee480c433f867e0c4c08a433f9382256c4c889cf0d8a30520e1c6c7126901be0378a08837b12dc00981d31d021a82037c97d07be023403387cf0386054c03781bd017e0aae2ab89e8837b0d943818021082a0ddc0de872f0e0605b442a874f05560cfc5b641bd82da215434e90090e1501be04681c302a60f7c03381bd140201bc054837182a6097e05f87cf045f52544f441bd83860f7c0338365037a0d9420a83770e5e1d3c66082ab08ae1c7c2ff84e90a8106f642a8717059e06f40b9892706e106f612f8765006206f41174371859e1bbc12f88550082331c2b58cd7184d0cfe1f8816d10aa1fac542843711a60dc2037d23306ca0e8c42a87cf07d601bc66084570e9e1ad454286d50aae234c15489d712be2654a1b833f1281115e6608855008250cc16383750eca21d21f5c41506ee27a43ab8f8a87471f3c4f482730bca48cc1f541c382a6019c1b283df011a0e8c03383f106ca1c0c0b686ed10aa115c82987290872146416691a518da32640e184750d1d115e24089e887472804376806f082a0ddc395885522c20b3c61b87650ef60e8c4154337902220541d8879b2901071e32e9481081d02361b2808d00ce0f7c2b8854706ca0cdc07c86170dc2176436d84570ec6071c3a781b3039115c62b885478dc21b6c2be8b470a8d07ae0f593de8ae31b845bf85708a8f28542a34571a9161b6a2a3c6db1bf207cc3f34337866e0e461f88ddc866f21543708aaf057605cc3b287fd0ffe15c4a2742bb90aa198c3df418b88fe11d44698c0b01e64ff443d408d941225f42be8067011a0cdc50081530c561f3c4f489c5076e42445338b5b20f650a49a5850f14061e3c73d8be529022ddc738863f110621bc36388bb116e2334456818b02c20aea08ac9c1022a273a19bc3df011a054c03489c50ed250520adc5730a8d0236500836500ce0f7c0ad808d06ee1d7a179c95f072227ca0adc74f00d2332ca198760822b1b1432e87990e21039e36386c512b902ae52d8152811b0b3c42a86470eca05cc331808c80df1d3c1a4406793fa045405587cf02b602541798603066e149c29684f70b4a2e8c2ed933700de019c2e691e31bee039c45193b2866f1a4419b4389a92a25ea19bc5df0ac24e4c2e9415b822a15f41798153015615f40ad81150a920d94370897d251e1ca419794310bde45247c089c2865f1e8c07d415b822a15f40ad82f38d4a132a0adc57d022a02ac0a9897d05e60d940ad832f0d7a1cc2197c6e1160e29645578c471bb90bcea0b87250bde098216fc33727f23b4a160ce7120b62dba08ac9fd02a6105405586910f9e025408a8a470ba627e416f898c822b) (ReplayFast.packedGroup 6 0x2542b0804301fe27f465685df199e317440a8c890aa21d0c0148b6f1202228413089e881ff155c4fa403392fa003c019854d1ca202667f68a5a806725f401989fd000228240eb8a04806727f4107800f0002282401285610086026400e8313082a0d1c0c58181140a3d3479589430afa00cc07f9445213d00ce019860920d216c43fc418b812a1b8c52d85c1031638ba107ca09041e27f405581d783ae265a107c9fd008626bc5048561082a02a441e8363001e0a2c8ef41d7a1064fe407f41d3a0a627b207fcf4d195e0b0a039cea9070e2a02023cf4d05320e5400ccbff01e9003e0a98a0112fa00642a6800f14b6011c5048d3100b1011e00c854d14b60aac1a78e510156003c023894306260c0c6568f4d13b23b643c283770d7e18ac20a882910561fec3068b271d3e3c8c5b7891104da3a72023c0010c4100de7c181ee803325f450082c506ca19a4055800f0556074c1078f4d0d7e0e1c6568a7f11c210543158377008e28244cb82d918ea2c3456281d714061eec090801903aa4f1c35083e9006e321472d82f501fd006643f886905b221bc44b8883116a29fc470889b035a006456d93171cc601cc74683e8841f0aac00782c5082a18ac05583650cd20ddc023877b0efa075e5048a03109a0fcc8d541d3882a18ac1b2866906ee011c1078a0881ff297c15680fe808f32b435f83871e9a0a043c28acd1d5220a409a8a7f16de220c4708a5f114223ec45a90831e4a075c14681d3032e06b4404865f05fa0c04272804685573e0c50480ab058a0ddc007862b082a15f414989e880330b6453f86bf03b20062149cacd0d7e1e1441481351e9a0e54848829b07c6082467e82928537095414ccf4d072a424453f4255826a23844898c9507cd074e35f8785159a20a430683e7213e074c12a8e5b09621a82149c6bf0f0a420c07a420f9a620a6a049c36d1a662c0c7804061929e10bc2da858113c50066441887f116a0182007c153001e000420a8293230e006410789811436287c6c7899b12ca46cc4a382d900863aec9ae8c9f063a024c04888e3178a31d432f886910fe1d0c40885071e71083e4be8a01082a003c1498019041e3e0c2ef88250156461c14c420f8156461c5048e3b05be0aac35f878517922b3416c86090c0e0f8c64f8a5f1e9a373c53f4019801e0a4c8c383650cd2000410080191f0625f41078a1b143e363c4cd8947070e0b645868c9f1e9a220c43f8a7f116a0764030c1ad00c221a20ecc1d918ea0c740498788841f00644be8f830402003c149918706ca19a42ef80ab12fe010c6578f4d18ba32242a88743110600a44378a7f116a24044538a01132e1afc54c82d918ea2c340d684e51e9e0c02093c7930f221c5200cc201001e0a4c8c38001082a28241078e2314a226044c289730b6624dc4c48829159a0f941f18607110e222c43988f7024e210400c95490c660c5c05b420f9412080420a89fd008632bc0558f4d14021afc3c28acd041e373c1f180f48527003c1498f8305cf02541c4429392fa28241498e3b015627f420a831314020aae35f8785159a20a430486071e9a32bc6e782e7164d0a4e1008a09015627f400092e51e9a10540218313195e2804107cf2b0d7e1e145e48dcf0c12049c53f8b2711ea0a34aa4400f82a6003c0548001082a0a4c69e820f104a3e0c4be82ab1436287c6c7899b12ca46cc1c38ebb05b24d740218c9f161a220c014831d11ca23e409888e307d21a8401b8c851cb6125417ac4b10fb50aae5008415001e0a4c054820f12fa02ac7c185df104a34f414cc811102a0e1c3a283bf075a1584441802914fe239447c8a990aa21afc4cb896105b207549ae81252a920fa464286c0841f34f40008e3b1412083c4c08db91436287c6c7899b12ca46cc4148acd05b23aec09a83e3193e1a8467a8edf070e0822107c001041e388c528898512e626244aa8829159a0754304860707c6222c52f88f71cc2373c14c954914fe15642fa947f1029083e69e820f05560b7e4cf896905b2420c64f8ebb194e0b0e7958e8715010aae35f8785159a20a43048607195e3d346e7829905ce38fa14cc6070c121e142d78631213e21044458b2703aa23dcaa4420f9a7a000451889a312da1b1c16c81d526ba3aec64f83e507c633d44458d4514be513443b8a7f041e0f2c18f4293801e0a4c16283f906c6016487b92c718da07e2149c9fd141225f42b08caf0152105400780ab1e9a280479586bf0f0a2f246e7860912c238fc0148d6d03a623e42ac9548801f054c4fe83df06ee003c4be8f830bbe02ac2b08cad18ba333c40a8c890aa21d0c014886f1202229c74e82619746540c2c78f4f1c121392055c0011409003e00782010002105450480ab0ce6149c26e84df09c214cc35f8acd05b20f941f188290c0e025452f884118ea27a43168631150e202c32f8864815725f420a800f0002152c504854d06da08040558db91436287c6c7899b159a0b641f183c5193e3d3407a8e031e4503d653f8c8705e902ae20a80a9001e28240558caf012a27a45b485ef01ea265c3a193371e9a420c71f40f58bde20541de8df7266e2da465783650cd2000451889a305f6247c5ef901881570d941008415000216942d789e90b0252fc4ef89e30f0a2b3441486311081019e26f8acd09c1003e1b680671f0625f41fc90e10156)) (q (ReplayFast.packedGroup 6 0xd6c0158ff31b8a3f62149c02f1e0213b48d3412ba64230bc24240e58f36039471b8ca521e6297c45188bf0e364f5409541798fee05e2033c00f00cd0a3667480008257448c4ab812b05c20f7488483931caa1c72073c785210102960a98a09014a039c51289cb136a4e34130cacd15c6098483a8ac320ce0936287901881cf280405286b90caa493c24589af076a039c1264261879a4272126c9c513fa0e9c1e6942907b50296052815282170ebc40b40a593fe2824500820f140209340858415014a18ac0ff40a58d72195424580a504ab039c4fe424d940215f4107c3b5135d07fe4d781db8342265a085c9ff1402042c50441ad9cee2fba085c9af035a07bc00086b90caa122c07389fd06b62154a2e89e9021636ac00086550d723d4424581ff16dd042e2d0810a835b0ed42be41a187ba0b845f18f1f15e233920cbc00110aa0b3c053928d019504c60078f8d2a3e3e2a096c3a715c642742fb8ee316462fcca149133083d04462d685e51f1640ac0319556819b0004a2e885506b6025c065c7291fea330440140b39a9e26cc2d389a9151210c483b40ab943645fc9b040a5801e1aec4db89ad1366169c4da8a890f9e493c5b490f3102a2d843a59337110d02669278e4105e101be77180e712ca35f44cd40678bbe14da021c9cd139626a44ea89c90d7200ce77180e6801f0bb4000c97d02a6000405980950156019c04c83b7001e0d94019881514ce48f439480a51f06179403789f30f6a03ac7f28042814b02ac504406780ce486a04cc0b30066029404a80ab019640ec20180590f6a0262065c095014a02cc1db806e8157029405580b3076e003c73488150bd63d34a1480b9a68a01ca052c57d1f06282452d800f1cd2000405980ab247a3d341db881514ce143c394836500663834a1483c5014a0a645b18bff15f2050c77a8961015b06cc36d40a593e60af407c876080871a9c8728eb125a900ce0a98a01015600cc4be80b3076e003c0218a4b06ca19a47c186bf070e20542ef85eb1e9a299c53f80cb11560a7458682fd1eee0adc7198425211646e40b04099801e000464186b68087054c02180b300663e0c1f5897c80cf3da44fa404382a600cc16280ff00b100ce000800f014a292c1b286690066132c4c68a35147e27544d386bf076e0b64a8288151ff6327c7a68a6703b61d0c065887f14fe31d44598a5f035a07542918ef480670294019862b015a019c0888099008602640528067015a00cc31580cd076e003c52587850d7e0c6c56680b9105220541ea85f70bf221fc53f8edf14ce22cc75b869b1dea19b47764043801e27344c889c30086083c1494111814a019c05680330c56162404c80b3017203369a5899e81730edc0078a4b0d7e0c6c566881507a602e43a18a66813302940078a4b00ce026405640a5814a2822065cead2a02044453f40a582a6003c05280cb062604b405580330c5628047a687850d7e2b3441480b3076e2d6c533907b0a1e02e4849829916c63adc066412d8002003c528898512ee2624711897b06362b341ea839521260772066c7991dea489c77640cb82a625f42c48313006618ac0078e69016602ac7a68b5b14ce143c50080b9876e50a49a287850d7e0bc405c8e47056e0b5a05cc2f11c8e327c40482dd032e1e6482240b3801e2712033c00f0002196c03340ad801e00044c2902523150266007800109821312019ca0902a600cc4be4093943a1cb450f4033800228140078f4d13fa2714657934521760b0a00cc75909da326a007c0190066087c007401982a600644be406d8c26011e2b3923a803300642a68e510132003a012c3e11fa10066504897d008e0b9c00780330c56006402384150afa02ac0599403000200944a1899706fa27a416c93f921063284049829900da1b8c52f8131015a1ca429240b3815600cc31584150626500c0008ebd128627a414c806d212222ac098941f04aa02cc415813317fd024e2e48f4d1286265c4ec896105b23d2c8418ca10171011e4be8a09019602ac0238092819725f450480ab008e006404a89970196000484193f9006618ac1be89e91eca0a641e28bff1af61f540d081428197000498a404780020064019931502ea2e5a00cc97d141200640078001008e02640498a04808f003c01280ab265e032c2be8046819700cc05582010c561054255809528063d344f48299072a4244455861b283e4f744a1401992fa28240078025006605d406580ab0032024e1308996803302ac0078025006605d415780cb04021054000824d00860a344f48f4d053242440498395019a232c09682ab27f2420c00c42aba6ce20ec4d0428d93561b5c146424d855e0932065c6e503da032c5e7915f163e0102130c2d9193e3d34130429b9f5e434a05cc013017229fc3a185551022142c5c540b997fe297c74a8828808f48cc7a680330c56105410080470dae264c49f89d727fe0b646518299072a22ac30d941f0171011e100841513d20a64848829b27f2420c023429ba12222aca0f8913008624e403680b302620a6c0998af10c1d0a364c789ad27f2420c650804684db2b4401a4261a1064fe4039420f9d520a6484193f914bd04c6455941f105220b4059813117fd075ea8988e911e2221c30a802883a732a479940338066054a0c5cc5d03a503fe9708520806700cc4be8f830002) (ReplayFast.packedGroup 6 0x3f450d8a1f035a286204ec153013a0f2a11cc5df27c503b600080852a6d02761f582390152037c03e8f83082a109437d84950b46062c394809d09460e1c3a2849d01da27b42f28a7c81db177c71b855101da156413884b18c7a18146a940ed93be264c4ae82e114fe03b2251d49513e912764dd89ad072a04c204ec0011f06062c3948369220e027458744958002037c21282390df60da41f5807d1f0627f4000910718ba1ca423d90a8890b00041b4846fa20e1482212c00106d201f47c181090ac20efc20bc00113d2417c82043bfa03a000217ec0011f06042467582fd03161ca47fa92c70f7630ec8de85e685fb000404290408473000406f807d1f0608e41ff807b037e187c2d18d4f0e521a3422c83bf1f9a0bf203dd3f100f6177c50f89c924ae28621ffc28d07d7037c1f343e98e0e287a1f1c3e313b90f9e07e89fc87c7278c63289da8473000406f807d1f06026c97994b7017a4fc42f282fc825321242b985bd277a556a06fc15301be08e450086c513b1037e06f807d018e3e0c11c8a01135e280c4ec89c50f222b8c1d38b311cfa17a42f58129150108e606f83cb0472120403e8f8307bf26bc4f483d18bca4d621e5c07d1f0626bc4e28bc315c50efe2d3858f13590e3e05f822e85fb270c76489ec858b319c00040df81be0b143638a00858b000411c8ce912c107e600082c50211042e2f28be91ab61cec08540df940201f40fc9193018e037c5014245a92a25020fcc00103f208e4674807d018e0bf44d789fd1c6e280c9e68961132e075412242fd8002212c67480c706b60fe4886940b039633e473f877b227507e603e80c703f2280c32e838e83f300041b480a9047201f40fc8109203a01f406387cf1f06168c17e85a3292a27cc4ca89ed13ae0b8471b812685fb52544d641f980020da46748f83221a2cfc16281f5229607e40c99201241a0bf21decf83076f0edc82989ac876f204483a863a875b3fd4a634393a376000211cc07d018e3fd411c94c683e307c4424883487133fd440885df139254e44d9423980fa031c11c919307110e3e03e91930fdd0e2695487ee847308e403e836d818e0d967fa818b1f0508e611c8a00869f0ec440b42398002003c20a807d018e4aa47fa8f83069e0d948e888110bd217ac4098363075e21fc459836d257a08e455e899706f345dc410436d86f2202a1b2c07d018e3fd47c183651f0e1ae42c180dc86cb000400782cf06ce01f41a7884b082a031c9548ff51f0620442f485eb102610d41e28363075e21fc4598997104245dc55e89fe86c7003c4da836189163cf21a7c001018e3fd47c1835b23264ee48e888110bbe28648578a1c80fb01f40a9434780021b1c35f8dc512d9098695f864e80fb01f450440a580021d3c38f86db0372040434486ed264101f6500807d014a19a44d789c5079a098203ec07d02a5091638d942f272e2b9a03eca09048a01f419bc9af1626281216ac00109061d647d14293805a0a4a122c9af05aa091400080a5063b0d6c18dd1070db50a4e14984ed062e3c04a134317807a184c84a85d8861b52fc50289e9276a519c7428dab1ad2050c2924303800211fc08086da85f300040df8d2685ab01f44d784150ac24b941ee899705aa421c0338db885ab000403e854b135e02941ad82991f8e0a74780829309da1c7c9008e930c4a33c42ec429d940228141409267143901f600089af014a19a43e78ce900fa0b9c16a82f9060602fc0129271053a17946d590531f1a163c1d7850d20321e5415643038002029403e82e705aa0be442a8ce924e20a743bd90530e52146217cc00105ce2154a2e82d705f20c06000802d005605cc27142f980020b9c16b80bf28ba0d6c42a876505f24a542ff88290ef61ff4341830d05fb017c17dcf8b13d10be60008fc70eca0b9c16b945d19d2040417c92950a3a17fc26d88290b96179410e42f9800251741ad92950a3a13ac29f922d0b8a00ec05087f085af0004a2e835b19d21bb4162801d05ae00b492a945508ea48b424e84d285ab000405282ed24e21dec16a82f5810e54da16ac00110aa0bd424182d50d06167217ac0010eca3e8a176c00106b634bc3b28fc709063e8a173c561082a039603389fc80fb00040528ce9135e01f436480e50c56076c16c82d681cb00040528ce90d9215f40bc93c914021b1c349910912ad01f64d7807d01ca091631581da825720ac5358d691cfa2682072c00100fa02944d793c90ef628043c780e514061d3c38f872109da1b6c2be8101048a04aa072c00100fa28040528ce9135e1bb4072874f05bf1a24153c1b90db501f600080a500fa2154a2e857d05b21d9416b92950bfe184c30b8829245a01043bd82c710620a7c15342d9800221541ad802d02e65154331922c85af000467482c5003a0b5c376945d10aa1d947e387af0a3211fc16389250a3a14f43e6407d80020d6c05289af0afa0b643a7910705be00ac8d3904109ea01f216fc00105263f1a16ec71f19d6330216cc9e913fa17bc501833714010366000835b220e01743b28fc70d0e11e406c41798dda0b142e0801d082e0004162801d0dda0d6c7e3925508ea136488c81790d0d0b5e000835b0dda441c06289170ec600c423a9250858b00041ad86ed0d510abe384896c855b0ebc5b79019055735749c2429d93e21bdc9eb42998002))))) (q (q (q (ReplayFast.packedGroup 6 0x11f424f82f71b9a03521ffc17f0ae60144373951105961e8c3908e0f121d0fae373816a85ef2abc8fb804085231b9c3d1816b98061482064c001034605fc2b980510dce088c17b816b280600741488dc327861d8c0648aed16fe00c427c803b05a203bca6588110e522fac40084590ef6163c7ad89f881df185c0774291834601440bf829107590cd694189be85230bdc11187a30522532c4088729066905ae0008051034605fc2b986e70b7a2bb401d816b1c3e310432542f7844616dc1c9801d08fa16dc2b986e70a4207cca459101108e192c6d48c4a82cf16dc2b990291dd6194c0b385c4844700040f6835d1f59068e0bf8051043e0004028817f0446042417b85730dce068c67493c30ec6007401880c907d61ca44088c270bfe0ff42f2924887fb000437393c30ec600c40b9885505ee1f043318aaf00820b1c8df43eb80021b9c9e18763006249540b98fc31ba606e41838b4283470004028817f0446042417b81a31fea50ac409811705b600744d783af07a204843e085e50bd227cc5b789f907b33d7493843d18dce2abc7e18b170af20b1c16680310082146c60942db800230dc419943e8347215417b87a303460b6c3948cbb102205cc2f28fbd13f226b4786899485ef000403f82f6844705fc02882230797000442a8c3305ee2bdc1ad84570ec654d2111c85518660bdc00086e706b63e9457b8a57061230341118be082ff0004028817f1f06031c1e5809503161ca40a48ff48797003c028817f1f06023c1548379938e31744e442a98f563e7a0bfc00100a21b9c1bc83cb0e6a02546a789af0e520aa443093c30ec605fc0188a09138a280c0818af1074e39c44cb94290da50aa66a78729135e1cd42a480510f521e8c3ff82a91a6a27121e5c00106f2152402886e7012a353c39483cb0f5237145f593c3100e282425e8cfb0ef618721e5c6e70f463f848a687ff19ce0b421c0c6e71baa243a1bcc00100a202541bc8109135e250c0938ce902fe265c1708a0913fa4f4450193c91e963d74739417f8dce1e8c1098dd90e9e245c1cf8fff17f612f40bf437986de4cbc0bc436f80020a8c373835b1f4a0cb67fa818b0db50ca64a2800085470004373835b1f4a36f45bf8aed093e02846064239935e049e50489fd13fe265c7478ee3194a417471b83dd1e3e29fc19640df9f4e0002028c05102a503060078f8d0bca204413589a919de424c2c8886f0052225c4808aef00e101f619284a280a3037c0288127012a01f47c180c1035a500c74e85e50b22163c7c68395282217c49b0881100d6018c22c872904d621bc43f8f95114e0dbc26d8f670702013a0d6c9f50bca5032060c00101be0144093809500fa52dc502891b00023e0c1af89af07a23e0c4e1866512be41d41d38d890e52161c1e28f710651027653f90b680a30004093809501be01f47c1823900a248cc4f485e51f16163c408805f08b21ca493786fb0d0d01460008239024e19a404a809d01be01f47c184ab054606b4028940301823a144f485e50b220e547c68dab1022163c02f802910fe1ca48ce830f11e244e423684db06de0e047b340c1882a0de2028c1ad00fa037c04e8095024e08e41518f8307960e1c74280c10bca36ac5ab887f129a28bc4d082e100a20dba060c001132a33a406043cb812a01f47c189ad20aa26e2151c001109a0d6c1fc910d161e0a6414a83091f8e2d7404b81bf032611fc8cd803f054612a4320883e8473000403e809d109a049c04a80df1f060da40ba8239017e27a42f2859100be49bc9e94379935a12740ebc5e50e8a2042093c09501be01f47c1812703a74fc42f2863b135a27bc92b89f4824f025404e807d1f06105409381d7082a037c04a809d00fa3e0c560837903a62a9c12cc99505c209621bcca2913ea278c192947483af105404a809d00fa3e0c11c8127824e0de41c381d31d0a075c512894b022227c20ebce85154e075c4f7437981be28a451889bb07fa268a11cc8530001075e007873d17b62fbc86f85eb14fe21fc459899707b20de20e9c0df149201f47c18387136e26d48a1865517b6204c2f58362835b037c5024127800221341ad83f9052a10d204ec15300fa3e0c4fe8239013a037c03e8f83092a049c0d68a1b143e26cc4a389db13da3a142f28cd117f212643308d5a835b037c24a807d1f06049c0c5809d19ee0fac33484150bbe2b2c20b826b093a38dc2128551070e29fc1ff81ac824f27f40008589013a125467b80df297e0fac334807d1f06177c62e8acb0e5209ac23d81270aa21d0c14686fb03a64c0408183cb135d074e62e87431912177c67b89b9187e25ac4f08d831a2638dc170801303a604940eb84b8824f037c1f5849500fa3e0ca5f8c5d0e522b2c23d826b013a33dc3348a311376278c4d1894f1c6e0b840939019051a14242868b8b12d911ee0008dc52392410437d81b908f64e8a24ac00107d6027406f807d1f060254945818b092a286c50f89b3128e27b47428a6f0e861cb46688f8b11f621fc02f8aef20824c1c1b74495800212ac33484151f06177c565826b19d2127471b8417084a3a243a188f314fe21fc476846d0d7e1252236c99f13e20b842c78e0908d912562a88a992a9250dc2c78ee1259611b2212ca3113ea268c2c782e1158a542220bc4171f050f2e53f81ad932e0f649e640fd8002) (q (ReplayFast.packedGroup 6 0x5ac37e813b02fe1ecc7f18729031505fe09d815502fe04b209dc15500ee05ac37e805102761ed41f1c6ad15ea47b209dc155025a1bfc09d84bd041506d600782b3136904ee000800f02aa01dc0b586fd00a21054096835b1f4a410402f8085140a0e1c09d8811102617ac184819b038a095c79e8b13036905ae03b815500a204b41008251075a05ac3d983e3013e188c81c89fe86a32c4c00780510d2226d41d2898e8513158425a425180fe0002105c0510d2228fc10589ba82ab04b4128872907fe00041288cbb010e41040aa4251825a01dc12880bf13d22764a3a89fe84a309440aac05102aa1f3c37f835084a30144128856100a205543e78415025a1a444fe85d314110946000835b1a5e1e8c42a92bd28ba3de49ca8ec52082094401893a309d61c8a0f4c9f90ba627b204fc5e5013d06d64f38971165a254a096c1b51f0607a4144857d135e04b4257c9d5147e495c516412d899a12ec0968a29271a341a096c73d13ea2744898812c851306d47c1807703d24fc40288201092e510c2be82890c560eb40ed940e875b450c1d644978d9a00020f4cf83036a049e03b805109221bf42be81e9024d1246000836708d90eb600788111026045c57e89bb135626b44da8395047b119c5be420b8146268a0dac0011f061bfc03b80510f9e06d41d6857d041618ac05f84910e5232ec4098497095e28241b985c3047a3fcc2ff9196895f00040b88081023e0c3c2eb90e91559125e08189af000235041d383af1382272c4e1895b08ce423480f8df50052017c0cd890906223f7c1af893c892301441d680770f461c7c3908eab09220e7c359449180a21e8c03b82a084173e0c2a4820b1a9d0eb602880770dd221120dacf830dfe01dc028857d036a0eb42488a090f9e0b7a248c001197600841ad82d90b7e01740d143ad80a21f3c7c186ff05160d4650482df80a21a444d780a3132d08f603b89af00a21a44921882d10523bbc4c9895712720f842e78b52836b000403b805106ce1ba4167908501a232ec3aa81b5003e49949308e0f155a13d40be41b5a0c20002068c7a31b19028e170835080ef014403b80d1014602540da8f83047a50442f2863b13e626b47b789f4847b00047c186e30f6a0314662918f0d56383c250849f218d06d604a807701a206d417b89c5230626ba0dac1b50e5212e20dac00100a20b7c05141598c6a3ae2051c0d1075a08f47c180d100ee028c0ac93f10bca18ec4ca8b511359056600080a3047a01443da807701a205642908bd121d206d439087270a2a125a229c7292286203c39e872125ea268c11b82e10715028e007805100ee034411e87b51f06023c03d924b076e00043da852123762e9c05184a1258508f60688077095e4fc4a65807701a2124411e94430e7a114a11ec4af00ee03442488d4f102618ac31a89af05c241d44e8823d13a912be257857c8923124425cc0d1298d124603b8051098203448a184bb08a61cf46c9938d1459114e03b8a048513353c39e85e282d712e450240d1800205ac028807701a202543718ce905124c0c7c1814307fd0a260078001011e0d6c1fc91ff061248147c1818b109a10d211ccff5043e062a0b5c05100ee03447c1821f140a532437a41598dd61ed40b540d1895e0344394807700a215f40ac8289047220421bdc45300010a2624886e303d105662be80d10e5201440ac86e3102207a411cc4a927a107a6000835b064505662be8077024e0004028835b186605640d1cf790db50566000835b02b20c22013d083004d034603b8051034608e40f4940301a20bdc2f2942b0b1e11642ee40d1800207a402880d105be01dc093c4a9024d0346000805106b60a240288077047207a47fa942b25d6045c26089af140a0dec5168971147627e406884c585d2359a1bdc3af022e280c3bf8baf19c20dec28044c18dd60ca20f4c239034601dc02881b703d2000225ec9af09732c4c50444b7935a450c82944b59412019c4d98b13143d08e611c84af80ee0cde19b8a0888af2c4c4d742398002014411c82df8dc60b7a11cc457047212a631589af03b628220ddc1bb02f911b600086950db5049e09380bc88af000402881a306b6115c145846d05130a242ee446d80ee05fa145c001106e48b4145954288af000402881e986b606be7bc85208347000403b805102120da467581a90192068c0f48ff5035e2044206c5e505ef26bc4fc8b1313e907a600086e30bba12bc34441af800204240288369035203247fa881100da4f420d1c03f00a201dc9158d21106e05fe502813b102217940f489f88277450c39e8b131459032695e800080ef0004028817f0ae6068c06487ab1092535c5098c5500ee16640d79029081a04ec7de40c985ee03221ffd4cb1021032602883ff012a068c0bf81c908da500c064845717d6116423dd4cb08f5032600081a300a211b406483ff06e605fc0e4831b075911b6028817f03460ffc0e486e708da0eb424ad3c3000111b6000817f0b7a01440d183ff039215cc37383ad0ec6374c5d98031037211b436d447b8b1e4cd2236c00102e23734325846d05a220045a18aae88db00fc01d85c488af532c9be43ff87fe0bde39482f6884b00042b985bd296e0dac00d94bd09b2146c25a43ff8002014443083ff1fea0bde0d194c681ab00042b986e70b7a0dac00d8c8124c2) (ReplayFast.packedGroup 6 0x4cac0fe931126ce4c9c6528e370c0e29ac156927f28d508e6051807700fe168c0fb8415096a282437f820b046a203c4d780771d4211a46ed81a1133508d640a85a70c5e29ac1ee82e10ef636ca0fbc00100ee028c024805110c2060420a807f0b4612d42a58a0905320a2c7e384fd03ee204440991490b4e178c5d78ce10a4a35720fbc28b028501fe03f8051043e028c19b857c831b0004426818c80ff000403b804900fe10542be81f70e5208d20fbc0010afa01dc024807f082a07dc11ac81118ba204c2f585e912ca26cc4ed83af10de22b4a9b800100be02144a38d6b168107f63a18739146d07de007800100a201dc051807f03ee023c0a180eb81d61ed4390839f142107de2be80a3082a0a22096c9d70dba257a077c9710dba279a070c0ef0eca05cc42a828d0042034c3e0866300820b1c21c83c51f7a17fc416812c81470004028804900ee1b840938dff01c2028a096c0010dc237fc0708a0881df1b84343932101dd038614686e110961d6c154812c8147003c000812700a201241468077014610540fb80e1031620444098c5d10aa17ac2f285e913e6275c4fc89ad12be00941d782ef058225047ae836902ea4a4c41540e180a201dc02480a303ee1b8409387cf082a1a44394868708b207f442a881b02da08d407080bf0449038628785e5101e27cc4fc89ad0dee265439d82e101c108d6000835b060907f62d1809f0b1e07a20dac1b500a107de093805100ee01240dbc001036b1b846ff86da828f051c60640d9851a008437085bf01b103be3708687092a215440d861702da03bc28b80308277003c9948814825b07dc01d86cf07f6189a093c00100a2012476a86e1092a0bd401840a38dc212543d182131bb2245c7078fff25fe1aba024c00f025a3fd40518f83024e06d49758811036e045c61c85e90092080409d9075075e272c3b9902b274d04ee007812d1fea049c0da807715fa2dec0db80490402028c7c188110bd24bac61c8117135226d409d8e830cae4e9c0edc187101506d60db81b5009301dc6a0812701463e0c0968ff5102217ac2f488131872012483a83af1382272c4ad887f20b233fc0cf845d098a21a2024c001025a049c7fa80771a82204c61c80a31f0620442f485eb135226ac4da895902760ee467f819b033e21fc22e88691ace012402690e3016a24ea0dac1b5036f049c0968077025506d602881a70145049e09380a31f0604b411c8050831b0d6c1fc910d293232c2093c0a300a2087c128807701463e0c0968ff51022177c0da8d9a820b17ac1a740a3825a3fd403b80a315fa4bac4088117020a165461c812b16f6337c3bf8baf0b1218448408b9d0faa171c93d4105825a3fd40518811020a1034051812682af003c57e8ff51bde51aca3c908d047904160008077025a014495e810506b606d47679041244247bc9d183f723350416051812d036d028e096807701460414095cff5102630e409583a71382272c8ae89c2825726d432b8472820b15f4051812d1fea20442f58813187213344df89a9020e0ee416040a3814604b4a1594cb014601dc096812b1a82062420a818d00a250ac0ab862b039a076a069c00110aa0da40828175058e0b3433184370082051430b80d3252a02046f841cd80020d6ca2e92950c2e184ca594189818634120abcff510260ebc1d8866b252e1fe42f6865716ce0c8410180bb194a0aac5b7412b8002028c0968ff500ee01441b382cf0256062c0ab81892332007a0abc00110aa0144374836700ee0732095c00100a21ba41b380a3025a01dc194942b0256077c42a95270f8254cc00f815683bf4a5c36887f88257000402886e906ce08040518415025a3fd403b8691031a204c1d883af025621540e6d527287e54cc00f816d02af4ccc574412b801e3fd440988110bda18bc33592970ff233fc23281de814701dc0ab8d41025610543e7812d1fea014434888110bd617a40c68813075e06d45b78a09004a0f64051412b8f9e055c03b8d41025a3fd42c48415102606340da8a09025a3fd40958810836b00048dd81b482af000495e815682570ebc0968ff5022e014434880a3025626742bb81a1194e1e543cb927c82570ebc08b86570642080c65280bb16de3d7409540a3814626820dac0011a820d6c8e490410336017c0da905913ba259c5968948836b27844a68b2d12d506367fa942b1026045c4dc89b50cae080c1b14157800201dc00f812d00a20d9c37482cf0312499411a81cb0336055c51689e7267228ea0abc12d00ee055c0da9109031906d64d586d11369055e09d9109134241644ce413b937241644da412d80ee0144096813b02ae4fc42f281b5039a07f40bf863b0483495c4f741fd836a01443da815700ee07f437e83e283fb01dc0ab8afd00a204ec0da81cd0f6a209409693f10bd217ac37f86910402037c4d7944308a641d4742899105c207f20e6c00f0f6a4fc45148b7b011e114a0dac157027606d425789be836b04ec0ab812d27e217945028b13039a06d44ac41cd80a2055c03b812d02762814100849706a1055e09d812d07be031c504813b025a07343e786ff135e4d6416f80250bd20e4c4a189c513fe25841e683a702ad07363e786ff00a23f8416f87a482ff33bc4d589ad28ea26d20b5c1cd0481055e5788fdd02ad05562ef8c42827704b4028807702aa))) (q (q (ReplayFast.packedGroup 6 0x40248ce90096032c0828fcb0292083c99641598152042495e838e8197012c167803310aa012419881051f96032c2b986f3014905264a58343133d04960008923287e4ccc1529156819700040198ce9020a032c024804b059e21541988f87003e029ca1f953302da4ccc2098aff054a08ac21590208197000416788550e52458400f80a7032e185c0654105806601241989526809700cc0928a09000233a416780cd0096000467482cf019a517442a84d109fa26bc4098105004a0ebc5b7943f2a660f14415877b1eba10ac50140e592e20d5c4a940a5900a2cd421a408f99160c82037c99506862502025c81120a617ac4d689ef075227c2019c415009200cc047950701ca1f3c019808f00de19a42b080491a5a0474a8380a9082a34246528e3714021e6c8798d45063e4f243bd8331077e0294025412786160002037c0010092541c69681090d9228046848127068201bc4ce408f800200cc1008ce9011e2824093c12713f9023e024808f027b24ec1a1898e824f003c50090f30ac2105402480a9135e38dc3cd8ca5110e351446a831f06b238fc17083dd1ca903962b080e48237019c504403394120b9c504800100920cc418d803281d70d5c4b0404b8ac238dc652804b0c0e4f4408d404b887a20a42f7821c8067049402491d1009601dc4d780eb06ae25a40198966809727f41c98049066226bc025812709da1d4c16e41278002049c27a83091d223ea2093c00119d633048d8412580920cc4236404b9fea012c5b490f313e104764b283411335046e40882ad1029023e7e5808f0217266c1a18946811f38dc65280eb0686267c047899c81d7329471b894b1292023e8799540811b1bb4635407792ca0d5c4a340738ad21e9c400404b9fea38dca158813142e45242f983af194a012a028c5a50c06176c3808cd480972dbc6b493848093054c024804b298d01260078001011a0144039804b009201dc394808f10c203ac9b381fd26224dcc1e382e1074e427472a838b15e63e6c4058b6f116e0642046c051009201cc06087ab0dc2042c424808c821701cc7c1804b06f1030600780010e52023c430814910922b3a039c04b00e6049c08d82f71f1a24bc000805100ee0124039812702360bdc2f2881100961ca4430940d0e86504437f8f8d04d62c4c08580c08237014403b804900e6049c025856f027a2dec0928813066a18ac08d8c3919be1dfc6708baf0dae486409a85251d3e082208dc001023a3ecc680877b0bfe056438f85d91e02046c83e86da82b3000427685352642193c3248dd7181e170a08ec00102b21b6c780800d03e641f489a9299023a170c38c86530c9a14e4808413d80e6049c025813d282216540fe9311101e07446d59373079a107ca148e2d084104f60288077009201cc0938729009615bc09e862b02b207fca07415980020a8436d922b068a00340808617220235fa09ec0010dfe0124028872910c201dc03981270096282409e873504163ecc11a8159101e50646538bff13d236d44e2413da27a0a82093c0730096049c1db805100921ca45f5845900ee049c039804b017e11ea093c001009201dc03981b4824b012c6a740a38a922d242ba40738096049c825804b0dfe01cc0938b7b0afa26bc589928280e70004093857d00960124028872910c2028c39a940f04160564416882b0e8a420c30687d31626012c4d48f3100e5028e00081270092014439488610afa012c8dd80a3101e09aca0685f1125e042e0258b13135225649a282b71de602de85c80728147000403b8127009201443948861030246ec189857d00961a4440a850f0bd628144d789430e8a2c4c43f897113ce275445d8013056e0f246c2407faa6e0002025c001009618ac03f80a3082a012403b805103423e0c3d9884d0216204c40881170bca17a467489f313ea275c4d6895f03020634742886f16de29fc4ca88ad05c2058c05f80b712820da40ba94a8821700040078f830e52023c0fe931126ce049443082e1027a205413583b102161cb44f0896b13e640bc43f8f8b1bfa23ec44a880b0b1e2bbc0cd845b031d0686051807f03421ca4408840d03ed068603f80a3082a01dc0d081f705ee17947c6881104d6083411c86ff0e5a4d9c092810b8216128a11cc001001e01dc024805110c236ac2f288111f1a09ac1058743205e2c4c47d887f12e2279c44a85a917f23e2c6fe845b09322bbc0cd818f831e21a2106ccef093902de009854f016e3a043c09524831f063c10641f7834212a402541a180ee028c024807f01260c74000416ba1023cf2092c3250e5a4ba2049c00105ee2824820805f1f160c945898cee8097003c000807f01461054028804900ee168c0b58f83013e062c40a8729011e09ac430849d0762038c04981fd26ce0b8409281a1021632242a889e112d6012c4f9410b93c628dc08589f4834301f46448d830655038e071800082d7028c03b807f0b4610540248a090a9612d40d08729102620442d387f90bc60ebc36b8ea103ee17b478082990c5e2f8c53591091af20f7417085250266222c5ff88bb114622fc222816b180107de3bf8baf19c2454429283e124fd06860008415014601fc03b85a3096a2824024805110c206040fb82391022169c2f1862f1d422f8c6bc85250266221c74481a0847307dc0518a0900fe012433482390672) (ReplayFast.packedGroup 6 0x124198802501ca010c6968149024a500c01e81a2808f253c1ab896c807b007c25b82f720a63b8c39e81112929009600080d50c56007c00a80c9082a012405480251a12541c03b810926e204ba012c0490662005401e80d5003e3e1406481a9007e00942658a2d13f228fc39e9053019601b40238188804b00940a9406d851613cc34283170db5009601e8049066206a428f80a9003e032409c806d096e0bdc012949480db035400f8015007a012419881a900da1bf4191413d803e281209cc03d00920cc40d480d5019202fc2b389af003e28142d0851f007e05d409c802587563a84012927f14be27bc22481468273032c32540c981920004024833108dd032600a8049019234b4072801f066206bc092c04328820d5c6cf4105a082000200ac415003e012410081050c560054092814b1f96019c037813d21320a3499681390e7a2f6c36584ab102617e42fb83af1d42321c53f87d70fba24143c5855a8273003c84c806f00ce2bf4996873d17b6204c2fc85f716fa119c09c8e5e8297000409281050c56080420a80a901360a340a9801f00920eb4504812f801e02fc57e814b1d0a3a845898163072a36ac44188d706b20f745f18f6513b227fc09784670e7a2df46284163801e2c4c7508e8515fa188c4eb89ef0e7a204c1d88aa524f61f720a5cafd13c628a44fa8467211a3b8c6d581ce828f3b8c40883ab212d04960008015020a18ac00f80490b12377c06c8fcb00ce4cb409e90990e7a2f6c40983b1075e2c4c72384fd09a10056000801500920cc4092922107ee47bc8cd81ed04950056000800f028e049491083c503da37141898201082a0124054809b06b2235c43c8015003e282457e80bf10561dec359848d13b227fc70e89e8828f0004092922107ee47bc024833101b23b3c8cd8e6c827b04f4024412581422824500801f135e28146d88996821713f400f80930526282418689ae820b0a3406ac41501aa054c00f82890af9035600f8153140a27fc9e88bda814f01244cb8343128502860008dc5007b007c0f7403380021ba498e80d51976109200fc049007a130c00f803d2752012200fc001007a00cc02483310dd20b3c05088552a4e0b6c00f80a7024a2012050c033051a0124198805d007a02840a981050216148403785ef01a350ac408872901a104e61a18992820b00cc05080490662017406c8105051a0cb40a94105800203448308cba81b34bcc00040a1800200cc146803d00920cc408480a10b8204143d180d8820b012401e810b00ce01bc2f7942a81b3000437480d9020a127c35782170611041616786e9210a0174146800103760c2206cc001059e1ba4842828d24ca07aca5e847d1c1e0104018816515a6036424f872109121fcc26c40d989ae1fcca5840a180ba148203bc44b068214ca033c5330686140a02ec00103ce313a01ec049007a0cc401991dd00b7000437481ed2256488201ec0010066016c42a945d029600f437083cb06021d943fe92950f5a051c557403d829600cc024833100b6058c02e8f79003a010c0a4803d039a097c0bf83571dc604444af403d80020a8c1e8803d07ee3034a2a80a108e2127c7fb405d829600cc024833100b602a457b83710209016e504803302c60124198814b00ba05e406c8077036e35cc000910715aa016c228845523362fac30e81390fc21f8c21d405d82a600cc0b18561082a0124198805d1ef201dc03386da80bb00040a5803302c6158420a87cf00920cc40548af7035216fc0108d410f5a01740b689ff0db642bca398d19140505b6a4a806713d9058e3748328829700cc0248331072606ba021c44b06ae140a019c0330086048e2618048819b14b419e8532808700cc024804323b9025e1a9895e8087054c019809700020334100804300661f3c0248331015231cc1628f8714020e3c50480bf024627fc007907b0caa3d444d783cd074e2c8c4ec89e907b6424c233812f02960e32091c123138105664e185ad1279048e00789a91396270c32a8abf211a3b8c6d593f704ea393c6b48005030a20b40978eb281a725241aa89ca819b00cc00092f3012d02ceaaf89d48157252c1aa89cc812f3f3c024404b8a5a0d4c22540438066010c8ee80488087054c01980490662010c02582c501561ae4091404b800200cc055916719f6012c3c781231642280a025cd4f0caa1d243a390c50f3209540594043800200cc0248dc507263eac021403382a600043e780490096025c01981591a5900ce04b804b0f9e012401980cd01d60e3a066c0cd00960124072809705da05241078a008067012402580cd01ca007404b80330f9e0b5c0699403048a0d5c4b48967076a2562069c00110aa40a4290800d1a222aa49629040819b000404b80a9257a097c5c78032812f000402580330092025c69681090042029600092bd01a5025e000804b00660124198945d05b2041407280970afa0334052876525ba1dec56f9294814b0004a2e88550df2029204bc04900960cc4019810501ca0b5c2be9403019a025c0a4c96706ae2522066c001020a0b6416382cd019600c43e0804109ce44bc2ec4097801e47442be88550c56012419880cd012e20444098117011e10d42fb83c507ea48b441580cb089e4aa44d790a70916202c815835705d23782082c00128ba21540ba91790c9e032e3098e988097)) (q (ReplayFast.packedGroup 6 0x526c0848046804f3e144fc89ef007a27d44ca8bdb0e7a204c007802680f3000401280671f0a005495e841501520ddc2a5806f021203dc025807b0126026c03c80968137003c00a837714324a5c5148b690ab220541ca810f0c79025e0078f85082a00541bb908d012e37ec394881316d220446fa81171e7a06944b240978bf617bc024409393c627743fc8bda80f7003c00a837712be27bc4eb89ed0c4627d45cd873d20ba17d479e881280df00041b483ed086a334c60540678002005495e809b13d201bc24984c900ce3e0c1f9807b012d019e0008015257a27a404d806f099216a431b802509c2124c57e820106d210541bb84cb0b76019c74d863924da017c188819b0c3237d47e2869105fe1d0425f908301ea23cc3c587d109363042033c4cb0926019c1e084de80df000400a92bd13d2026c0128415015201bc7c183f300f201ee426834c80f300541bb85a3031601f43a18745026101be000802501364af44f48415015201bc2f2807d00ef01dc2d494cc80ef179400a837717b6163c4ee846303ae04c2037c001001e009404d8afd002a4af44f48201082a0ddc037807703123fd4a1592eb0bf217dc79e815704ce4204a368a2880ef009400a806703dd01be00092bd013602fa033c00100f237ea024c815102209ac00a83770e8e119c09d4043802a3d1c3d2402582a6000400a802511121f3c95e80a9008600846a0804900ce08bc05240678f9e105400a83770096007ca4a816d13f1012e007942b1dee4a5c3fc81172292195c2458b951e7901260008047a57a02fa021c001002a00941b492bd082a04241f68af7293647440218cb718da42ca021c00f002a0ddc7fa942b2552204c94b8203022e0d82012c001257a0da4054809b2a4e054c4f48201004a077c0688f86804b168c3e78025292a007a012c00f1dee3fd4a158b69252e17e42fb8a6516f9007e39b80158002012400f8025087e47646e28014805f154c0004015808e012400f8025002a3e0c069802f009606b439e80428097007c024802523b2037c21f4047804a007c024852d06aa140a021c01f077a0052017c015018e3fd4024801f004a034c8b58657066200bc42e86d1005500be0008049004a007c00a80c722d6195c8ec843f0662315405586b900550096024801f23ba0004a5b801f002a3e0c024802f0096011c02193ed0049011e024801f005e010c0128015018e19e402590531f05010e024802f003e0e4c52a402f803e00547c18049005e03340238049005e007c02180cd002a031c06c80668087012400f802f019a00547c18043008f48a4a21873d01b20eda021c049003e00bc06680151f06031c0948388805f000405492f3008e02fc0178153003e00547c184a302fe4fc4021863a805f000401781f10029019e00f812a808f054c0008015005e086c979801f03a63e0a021d183048100be00f80151f0600bc03d8152805f054c0008015018e4bcc023401f8092007c01780eb128500be0a980010086007c00a8f8300920cc40338093021200f403b85e5005e21340ba806f17f2116413b92370d1901be0008049003e019c049803d021201dc2d48015015201ba017c0010092007c0338093007a042403b85a9002a3e0c2f28d090152105408e806f005e09c42ac818b102a3a6c302874507620caa037c06f1f0501b61a3806d1461024e00a8ac10ac2105c033c4850087054c00f80151f0601240218067158200f42f28093005e2f6ca5540938092007c021801500ce2b0415f803c80df1f3ca4a4067802a010c054841500ce0bf40504067802a0db4021c00100920214198830a803f0a340248093003e4cb400a8f8300ce010c03785e517b608fc84c409382a6000404d80150086024c0df80bf1f06029c22c868d0e520ffa053cfcd13d1024e0498152812f053c26e40938002026c04980a90086105400a8097043e028600a8f830b4602f404f807d0316188c5ed87430e8a0fa44ee855904e236ac25840978002026c021801f002a3e0c024833102fe02fc12c8bfd0c71024e000809b008600547c180c704e633a42d18047092613dc26493c109b9011e1b280148087007c06c80a6805742b4000401f800237140a9801500023e449dc83f901fa213414a939a802b012400a801f23b9009604b89c2803f00040248015004a47646e280010092005401291d90166007c01581ed244248742608f93028a466c252819d259100ae059865906aa199a012c0150246005400f80a104660e4c0a9800100920cc46338015092e04aa00ac0010056012400a809306620094883801f008e010c0728b130db503264af83571281024e024893b06ae2562015c015009200ac9d4407792ba0d044c9403da6ca257a017c9a3068225b2015c153004a00ac01680c9002a007c0248331005e06a4675803d02ea01dc06a80930ac61b8c250847f099d035630984e70bb101de678914101ad00f60248331005e06a428f80250056007c502801f141213f401280c9082a0a244d78e85007a27a46d58d691be500f63ac828a805f2824012802b005e0324085801f027a115c2b6829326f62b7c91d402b80023f1c0158fa8805f0004012801f1412152c14c8fc7005e281401e89af053a3c0458988dc807b005400f803f05a600f2036c347242500f600f854b14120124198827d25c900960648015003e) (ReplayFast.packedGroup 6 0x1243e7809b072602a405280d3817e1d42052c3932995026e000835f006601246a080470726016e315801500b61cdc7fa881300d227fc000946d03360c4402f81e480b7024c00a4049808e00cc012801506ee12ac024805b012a029451689d513f2179478188112126026c3a38449146a2e3443788f50caa229c294880b088e013a052c02501a6532c052405b809200cc00a805b07262824069c025013247444e28a01102220541dd826b217209d44ff40998bca18ec2f4895f13de02644f84049808e00cc01280150afa01240698d2512e227544fc89a721261cdc5168a3b1a0a195c2ae8be90569034e012857d095603340528017804a0334348862b0f9e005439b8ff51026479408b8ff500d217dc4ff802514aa02a40688fdd10fe00a443b892d002e265c1e9808f10562bc44b58e810f3903464c8808f139d033600a8093001e474400a83770e6e4acc7fa92a92706080c40986770cea122c2fc8f3d10fe546c4cf80ab134102f600a809323a218ac00a87371fea204c08b80690bee02f495489cb144a289c1dc80aa817b003c8e88ff510264aa400a837709163cf4059ca03140202ae3cc863e814b204404dc72903923fd2024c0150afa011c0198025138a016c0248a0880b7016c0004049802a474402480938e6e50aa024ca010c56005439b8ff52552280c4098799158601a41dc83d71bd1011e01287cf015200542a480470126026c04f85a3031608543948ff5009227e204dc093008e00942a480150726026c05385df014a288a053c81128561ca40f040a5804a177c4e480a18f3e266a04dc0010066011c37c80250726152400a90e321d20e5c20888911cca0a5a04bc08f270d024e023857d003e3fd4a159149252e1fe432b8b6713d1011e5048033008e024c0129170812700043e780150726024c02dc6e700b5024e04f8025015247442b082150079023e00786571022045c00a837719fe080c245802911063cf448088c707a62cac59784ff21421e5c8da405b95da100470f4047803e50ac2be93d0807b270c4af89ef13da27c485d91891c82417402382748067054c01e803300b501ee08382c080b7000497987cf01520e3a019c05b14120004379836b003652f498e80310ae616f426c851b190211340198c73004a130c4e28d11132e151432583d3100205341d0404983c20122033c9f901d2525202dc001007a4bcc3e780a9148e08ba01ec153007a016c033807b00fb276436889fe80f7000400a87371fea4bcc3158201017e204ca15806900f327fc037c00f0bee204c08b8b7d28da119c230858d1e2e099c4c99555101501a64f784ad0641019e0008015007a0dac00d86f30066320424680670db606c411881cb00d228b461e8a0e80d33fd401994e700664aa4379801b0b7a15cc26c84591902123433a8a25179a1a6a033c0010de60dac00d94bd263a00c4019806901aa056a02dc001002a00f4979862b040231cc03b805300ce00041b5805a80cf003c7fa88132856045c95489ff011e4bdc33b848b16ce4e9c4f089df030e2b1201ec201007a019c06c806f018628b44f386d10f4a166a037c01f00de077ca15406f801e3fd400a83771026012ca1583bb07724a5c9c385ed067a0f4c850865720b2080c9d34067800200f41b5839300ee019c037407780020dac35a827f1f0d01be000942b252e42bc2f64067802a014e36d800103624eb2024cf870b46270c4f789d713da322c4f88fdd20ba4fdc85d90c526be011e2188d96807b000401292f3008e00f4516866b134e27e44ea80e90c8a424c781874710fe2f5478d403d8002011c379836b003652f401292f3002a014c024801f007a07ac9308253082100f601e942a80a700040078047004a4bcc1008049003e3fd4a158b69252e17e42fb93870bda27247ee833d07a642849d390588093000497989e8808f0004379801b0e1a1b6a01ed2970d7215ea013c31528550096000801506d200947c48e59296e0c2c0168dcd004e3e0c4448ad907e6002c1cb816919a610ca013c15300020da4185805f257a009c17d8001002a0094a5b8047000200f40138015004a52dc95e8369082a02a4504854b013e01bc07b883d00a500f60008025257a02a43e781f9071e009e00080251cb21b6a012c015004a019c01e802702a500f600083691f062b641f9839721d2334c1888433010205a42054027800200940338015257a1054054807929360424013807d007a179403b403d801e257c4fc89ef007a0aca013c00f0002019c00a8079293618ac01292bd082a0ddc013807b009228a41ca8093102a20448e681130b21024e000800f00ce005403c949b004a4af420a862b004e01245148395145a3e141bb85f901264bac6f7816a8127003c0008415002a4af4012806700f218aca4d80270bf201244ce8109145a28a4841839512ce0d044ee8f8506d20ddc581809310263cf412b8e6100621dec2768ab32165024e39487451bf628948f484d507ca2a02024c001004a019c00a80792936042495e84150c56009c03d89d9001e3e148468467082a00541bb80490bf2024c7fa92eb012e51b2049c00f211a119c20a801506ee024c39e88131bea025e6d68b7c8127003c8468415002a0ddc4b689a3012628c46fd8729102636b46fa409388ce075432a8e4b187a3e642478ff080f7000400a8067008f)))) (q (q (ReplayFast.packedGroup 6 0x26747848966806701b4016820101b2014404e803300a200da04ec051002e009400a8037013a016420183c3028e1eec35b409d80a20364036802d002e414c2fe406d802e05dc524402d804a02a40d881b5036e29540dd817b00da1cb43a1874512c220540df802d132e271450085a9212602720dfc1b513d106ee0db8f8302f6282401281b9932e2eac4e241b7836a06c40c78729002a034c0d084fd036e05ec3a281b900b243dc2c38f70837328244f4817b004a005c75492e5166627120dbc015031e06843948021002e3e0c00c930f0606024a0dac1b1031e00541c9817b0e5a029450141b180a2063ea64817a806f005c01b417780a204fe94f82ae817342e405c409d813a2eda036c02514aa00843158017015217942f485eb0c76203c4fa895f0e8a0adc43788ad085900ce4088017149200942f285e90bd618ec4fa899513de322c4f8833d14e2122c86f8a7f02920f3c8504021804200cc0c580210066158404f801700d9038e0718a08806704fc408817b027e15840128f83141200840bb818f102a09ac84189fd266e0b0c01983bb138505ee00b8a04827f00849e840338ac205dc01289c51bee00cc4cb402181da15f437a8015004a005c010817701b21ca409f8fe5032e43a488b841082ef06c41c9817b013e00540108071002e0094282817714121584069812723ae421c02f83c50ef6209c7c594231a42089a0d8c39302f6027c00b8025002a14140bb8a0903163d1c1f4417b81a605ec0d7c11d0db505ee00a802100e20e4c00b811302d34f4440841138e520af409f40718802051a010c0170ac206bc010809f031601b650288150e861cb43a289e9005b02a42c88113005221fc480889515de01c2010c021035e158401280171f0628240c789c507a64b92010c1af0ac2009400b8505015200540bb8a09036205944b0806d13fa00b401084a3210e1f4487f4021802a009400b850502ee06c40b2806d141206bc4b08021005b009400b81b68043009400b81af01a600542828177036206840b281b5005a11e423f80210b7e1bec0bd815b02d106de5b489c313ea39345da41b5802e009400a850502ee06c439481010db505de20181771f7e051c88941b1802e07ba0d7c0ed002e0f9a0c7c025002e26444cd89a3132a18bc99b8e83268a424c161403381520cf41e9882b031e3ff200bc153002a005c22f80171f061f3c0548561045e03b4019400f801e0aca0d6c00f0749000611d80008357003c5be4101820200020d4cb2500010696721800083472f7400041a19aaa00020cec1f5000105f60be8000832f438c0004191964200020c7c00f051d0636aa38000830341f4000417fa4aa00020bcd1c900010316062800082eb53d4000416da60200020b5d3a3000105a66e6800082cb37140004075801e01d20b1c75d0001056e6ff8000829f2184000414d8cfe00020a5c2870001052600793a6828f387c0004145a78a000209ec00f1e7904e6857800082670e14000412f98f20002095cbd1000104a69308000824b48740004123a442000208ed1070001045600791cc8223410c000410f97ea0002085c35b0001021e0438000810b0214000408181020002084c309000103f600781aa81f70c3c0004071801e01c207bc307000103d60e0800081d706e400040e9837e0002072c1b10001035e1b3800081ab0d7400040d386be0002066c36b0001019e8e88ff5255220442f285e90bd6202c4af89ef132a27c44f9943720b2340c1728b0b08823fc2019c017002a117c0a98017018e3e0c7fa818b0002005c0638ff51f060364871819b18ba03744b287051439005e0a98a09000200cc00b87cf0152019c35a80ed1bfe02fc11786da80cf00cc00b87cf0152019c076838e81874dfc50140a5800207ec9e2852080cf000400a801700ce02941538dd2814b00043a7876501e6020483e8ef880cf00cc00a802500ce18ac4e287370135024e00080250c5600541898d550032024c04dc09b10561a04500409b94020f5c1ea89d90d02280c41487910411024e00a8377022a2732033c025002a019c39b84c680cf0004019801700a20084012835f1aaa00b41c985bf02f6017c2b089e913fa17bc2c84051a96e0002023c0010e9e3c740629162808b257c36389f0806728240008015002e01142b985bd296e009401986ed132e27141e98b2b105617fc3bd85ab0eca2004137837e808b005c00a80ed0f9e02a4022804700cd01264b286c71435011e000801701da00540128045013e1524a5b80330dda1f3c0548815102209ac394889f042a01447248c4d22ea42e41e9860b1bd220ac3b3877b01f5011639b80010dda1d8c9e1803101e6020483e9288806700043b18d54802f054c01987cf015200540248d41012a005c4f380c313f234142d494950e6d005e04a80250066012404d8a55008e18ac3e780a9002e034c01280a90bca17ac31d85e913de26547ee90b910de2dbc1e98b2b115a20ac0b08284802f00540498d41004a295431587cf002a1cdc7fa8813022e01a42fb80cd0d22029400b89cb12ce26744ee92a7144e0ee41e98b2f10fe00a45b78af111ee24247ae855f1f5e04cc64e82050845005e0078d41004a295400a87371fea18ac4098069014a17dc08b80a901a201bca368fdd033e378400b8997203e0f4c02240a599b64ba42c58cfe8137) (q (ReplayFast.packedGroup 6 0x2aac0b78a36805b25c451a8a3f26c628ea001c01b1fea005c01e8003005a10540498810805b01dc01e4003807a006c9548ff5002e004400a83770b12020401680bf1022204c33b85e90bd60ee40cd8b6f10fe03ec33a88ed00be02744b88a3512a628ec0cf919f0572476c001804d016a11aa04ec09d020e28ba040c03d082a01de00d92a91fea00541bb8813285617a42f58076807b282404080170afa033405e801b1fea20442f69297007a2e244f4403d802e3fd440980bf0772204495485ed007a02ac2bd4081802e006c2be8415010200541bb89f905e627c2066c011280502fe4e580b3a5523fd400a83771022204c2458203022e04f200dc1ef0dfe006c00f8011280602c602789e8813300448774093813240fa029c7530295006e00a801b002e15f40088a0100a6271400e80b310222054394826b0776024c00885c9141202c404e850d0a124da2059c01b0afa28044e285e90163282483d82f11fba27fa054c26504d243ea04ed0b904e9024e2db85730a42439466087e50a89014e0088bc32069006e00b80150afe00ac660805310221ca400d4053802a01c42bf802b008233042be85df13fa215405886f90692346c80a875502f900ae2c283f1192d008600885c90ac215f442a80b0802f005c010802b1f064aa410080359fea50ac0368aea8057005c0108f830dfe031c01585e5006a013e2f2801506ee009440a858f07760ee47c588110a1a00a44378901114e3d3c221826c806b004421785ad17b62522015c0170042031c7c1820113ea1fa44f78c8b070e2f6c53885eb00a5008600b8201012600d47fa92a900421f3c04e8039009e4bac4088a7107760ee42fb802a804300d49548ff50126005c10088132856008408b80810bee0ee4054806380c628b2054c093006a3fd400b88130402008404083b9285617dc95480b280c700ac33b4035806a07ba027c65913a900d604980170dfe080400a87cf00421cdc0089403002a0ddc4e285e51f163e34500824521260ee42c7881100c6143446f9019005221bc002913f1e36240445380350a5e013a010c0111282270c4fc89ef004227c2027c4e5009d024e0088017010b500c4f48415092200962f28025102102069548ff5002a0ddc40885f90bee204c03bc13d091609745128a2d144e2f34a30407187de320a012c5e5002a0ddc40a858f04d600662868130802f005c7c1801904020094954881113fe01b62f585e90cee014e245802b83b60522012c01704a2006410080c701be27fc00891d928c63e0c40885eb0bd2004433b848b029229fc0c38997128628140ec8a00802f094400c8201002e00ac95488111026045c0128203091619dc0a48183273900965128025145900ae00b801901aa00aa00bc1ef04a2080400887cf138a014c8ec80171401014e2be80150266006406a8053024e021c0d28cbb006211dc2758fb680a701440cd810880574aa401589fe80a3317406e8abd143500e65148a25145a0a04513402da55228b45138bcd081d00964e58333144d0066a648ff51cde0062010c35500710066008801904a23f3a00cc20104a228044e28017941200e44ff401182a6005c00c8011004200b40128051140a204436c92d6804b00b401080110032005c8298f6c8043004400b80d901da3e12008c05300da00b400c8021004a005c00a808501b216e452a859f0a4211640cb80ed033643a433e839d072e28a4686896724ea0504aa9800900222a7a036c39300a700b41ff8018806f003c4af402d805a005c0bd873d006e014c39489ff01c6050a029c03702f61cf43948019005a00843158025015227fc4cb814f248a27144b08997268a0adc1e98512806f005401680710e52005c0c781a104f2050a019c7b5003743942904019802e006c1be8f83141200540108025002e006c0298a5500da20442be8813010205ec3158077072a045c0198019077229fc4b0906b056e1e2c01b8bfe80330ddc4ad813d04ae398401880191bd90206079808102e2047a03bc1171386257c7d083b91c8d01b60bd80210afa005c012801b00a6295400a8f83005a18ac05487290e861d144f4806d13aa258c9879093056e0af4437812101f222b41cc8161181101b6394817b002e00940108053005a18ac00a89c50286265c1e99345057a04847b240339f0605eca64803280a7034c0d78015005a01c47c18017022600ce504803302f6006c01289ff138a47744b08bdb056e17dc2fc8fdd20d630749a2878b295a00de599953c806705ec00d80210afa18ac01289c312be27bc40888131fba3e84757401b805a005c06682c500661ad457e801b02521b6a019c033019a0b141008f83036205ec0298a09005a1a4401289ff138a265c19e83d3102242742fb8db510263f7441588b9035621fc01b831880a715f44f4403788c229e2019c02d002a03341628201004215f47c18025002e036c03b8123017e0f1420081131026204408b80530312055c415402d806627a401b806d005a414a01bc0251f0600dc0bd81b9141100de00a8f83006e068400c8093028f28042958a08813b27c44fc828113e5024e0108015006e068400c8025002e3e0c2b7806d147e024c9bd88290b7a15b46c34037806601b401683ff006d00ce07680210b720214019806d005a009400b839314aa167c22c8197033619f45148a251a1a) (ReplayFast.packedGroup 6 0x148201ac9ff002a000c002800700363fd4408803d1f0500ce00a80050006001c00d8ff51f06087c37a401b9f0600cc290868518da5364007c4070011001e0028f830006004400a80c708be436c7fa80591022177c06e8a1d0272195c1b9820100d900160088007001e001401a942b0036179401b401b8022000c00780352856001c00280150096000400a8035001e001c20a801b13f227bc4f983b313e9006e003803528564bac08b801506ee006a025c0150022005c2b786db03e6013406791150baa4afc625804b0c9a397429d89b0809b28242f689c512c227fc70985e2809715bc1304035800a001c008800f28061bfc01a804f006f03244fc89ef006e27d201ac0050022003c00a803500960dcc36d9401024d012e00a82c9000500d600a8003004f1b6c1278d3b18da175c83c9432802f0054008810b298100160078201009a50ac00280350bca12b2002c0110006003ca018007009a4baca158027009641b47fa8201000a18ac0348a0928563fd403784ab0bee4bac08b801123b2005c068861b00a501360138011000e003ca0186ff00b6013450289c5009e204c7ea83b9017227e202dc01500061b6c0728d48809707b400a801101aa049409184012336092a013c011001e021200dc5f7027a098c00b8a2728ee486451440179bd6122a007c007002a0ddc2c480271fea15f400b801b082a012c007881125d628b451d85eb0bd2195c245813c8037005c2be80271fea001c00a837710224bac2f585e900360ee450480b91409012e0088015021605e41f68b0921d2536a01ecdeb00d9009e2c480030afa005c012800f1411009600a82830a41003e00380030d2228144ff80111a5a003c0d68956802f15f4003801704a220442f58813140a27141dc80b91411005e7dc8007802e00947fa804b102650ac08b80070bd218ec2f283b913f227cc0838b6e800f00947fa80110096500c409942b022e005c3e7801506ee00f4013862b00d217dc00d83b914fe2dbc48288b711f6018c0c489ff0022016c02e8cff1e8213fc0034063804a3fd4008804b2856204c013862b00d217dc08b801506ee005c01e801b087e28247fa8813285617dc08b800313fe204c1dc8b6f11f6004400e80151406195c67f808f08b211844cb8ff7045a12841a5405d802200541bb946d00b6195c3898aab030a2d9202dc94d12d62e4c4f04027804a012c013403d804a3fd4008804b2806204ca158201000a18ac034803d00f2035402d403d804a0044001804b280650ac7fa88130402001431580690bee045c00b84ab0446476401e83b90c36014c5168a3b0cae018a029cff5102650ac08b85f707722dbc008899707a62bc40298949144e0a6c3694053811e280a002c1171fea17b4335929720b2195c133820316de052447d8005030a08b200dc95b1396006c4e7404b804a3fd400b857d102650ac2f585e9138a0ee45b78a09020e280a01ec017002247640128ff513aa03444e54025802200f400a80030f4651ec00b80110afa009400e804b00ba019c1b9805300220dcc00a90e5038a0422033c52123c22e9a02ec7a30b6e148423e8ee6809715f400a8549009627f42ef80a6809700443738381065e0dcc0294025802e15f400186ff0f9e1a4400882011fc21e948ec89ff052227144cb89d91fba0f4c057909d118a22d440482e305ca2e5407e8206802f004400a8377082a005ca0180671fea50ac409811700ba012c01285e913de27cc00d895e8097004400b806700ba00740018ff5102650ac08b8415002a0ddc025862b0f8201a42fb813d04c6099c1e8946d1292259c69489dc8097005c033805d0022000c7fa88132856105400a8377009617b4335929706de34b404b405d8022000c7fa88132856045c00a841506ee035c4f4805d0bee04f412b92890112049a033c011002e00f6a0180150dfe02c439b4039873211f4a194017882a005c2be8ff5102600541bb942b022e17a409e8267140641644ff402d81f21b9c8e29121090e127c43d401b8aba04f200bc01500061e8ca3d80170e521d4c65d814b010e06342be8c6d1dce31742148d1b13f9005ea3d8f2f21ca50cc0c680870e1d000e0018f83002e005400d80391fea4aa402c88110bca0844016812b0336428a016c039082a00b201cc01b00063e0c00b80110dfe00e401e843f009a20444098c5d0bd217ac2f2863b13ea25044f789f112be0ee486f8c1b183a308453f887f22da12cc52f88950b6a054403a404d80221fa4027842f0e7a026201ec01500222b641f98089196e31b40c64039803600540018f83002e162401c803d1022204c2f485eb00a2066c4ff8011002a0ddc02683b910fe23b455e8c5909562ca2028c0ff025501364ad89cd1c8204f201ec9ff003630a201cc017003600540018f8306ee105456c83f300e231b465b818d05a6290c043816b09fa002c60c8a052992204440980510bd6099c09e401b80063e0c00b8015018e016400d8066805b3fd400b8011002a000c02c8d2d10263e0c40885eb0bd20ddc059813d12ce28944ce81d521d5006e00180c71fea005c00a80591f0620442f585e92552006c045812a8037031c7fa8813002a0ddc20a813d091627fa001c017002a0ddc00d8ff52552000c01c92eb1022045c2458675040629fc09e8b6f11f600b49bd93b528ce027427f83d707aa))) (q (q (ReplayFast.packedGroup 6 0x448ec8387138a3f54741804d16de000c4cb89fd00ba177c0ae8551259d0086001828d0042009402580830006009400a828d000e0fcc1cb802119a601c4013884d2675009e0038f83082a00840378387002a00441bb928b03161d1409889e8804b000c00a828d000e008410c80590105008600a800707e60e5c56c80030022031c42580210112060407d812f188a065441f803f058e4adc8a5864306ea1d947634021800e212c063801507e60e5c56c8f830006004400d8119026e318c3b2800900160fec14f825302d604ba00dc439256e0b340ca80fb010e348a003c00702a5005e0088080800f005c003800300220084008828d009634b200bc0070662000c0088015002e15f400d82c51a5a10fc01280468037001c00180110042001c00b800300220a34696801b00d1008621f816523b1005e00380030022016c69682ed087d001e0108017012a001c0138a3b13f2415451f402780f2009a003c095007a005c01080110006001c0a686690f9e00cc7ea807513f21794408858f0e521ac203ac08b00ea27ca019c033138501e67ea8079146e022e08382c11ce23f6a01ec0170042105404a803d00de009c51d905513f1009e0378387002a0ddc0138c9316ae1dfc08b808e80df01bc4fa4027802200541bb8a37129a27cc1c3802680c70054008810b0222041408e87c7161100f604a80070006105400b8011029a1f3c01e89e8808f0a3408583ed022204140bc80671612508c07592051d2e094c219839b026e002a00bca09002e001c010857d00c6418c00b80070042000c2be80630ade005400886db01d607cc0cc82490f921b8c2e18047019619243268535257e1762023c003000e008400b857d00c6005436d81f301d6066412487c90dc60594023406380060054008814d005a018c042c62b138a280c6df80111286265c02e83d31ec9018e4e28a0313fa36fc0088003002a42ec05d8dd114be000437080e9029e2ae439481030bc2204a016c6e10db603ac0f9815b174a00b43568c470731005e50480170042025403180850c56022c502408fa10204f2045c1431406265c5d78ce1210604d4a97408580424a1a031c095000e000c008806301030ff40704063800e025420a802113fa280c6e880110006053400a837713d20c545b487290e762fac22c813a808f276450289fd0286280c6d089608043008450440279f1a414c00281148043000c00380150042009c0318081140a084c37081910f4601fc1cf8917008e19443574081938a01e67ea807880ff059437087a31b86245c32886aa80c7000c0038021004e27147ea8063140a01e674180b880c71b840b6808700fd009e0088015004e02b41b981ae804f1b6c0f981448043000c0038015002205341bb8415002e004c0108a05070e025403c89e88043009c00a4013851a084c370874f0f460e7c48b8dfb0e3e1abc6628a5d1809001e00380691412004c0038a0503720054001801300ee001c0088a05070e0ddc20a828d0042018ca0180799f1a414c135813080ef1b6c0a2824f03f6078c146841080eb17947c690530746163a037c011085e00f2031c9f513e226547268ea9159a420c1f2888b12be26540088941286e447463a86a10cbe21a404886968027001c0348a090006004c0318313000e28044e2909320f628141ca80e70f0a07745664063800e018c034c1471409018e50489e91402001c0018013138a41ec50280e70afa3f5405b4013851a006a003c0690026001c50489c5140628046df90930cba2b0c3cc83d700c501a60348a0880db013c7c54069802600449a480692126007c2f28f8d20a628043fd90b90b1e09ac83d8da680d3001c4e24063910e297c7388811102617dc2f0405d80220cec027c05f034500ce2c4801102b200f2009c9e90006016c00980071412018c019848100ba3f545008a030f1e013a019c011138a421c01981551c2d018e001805b0026001c031862b0902026c02e4063938a2804026856100c627f2033c0f5021101963a689f880c741ec879815d2176223a02ec01506ee0cfc4e6405b81d206a43b28053810e03ea027d07b038d00ce4a5894d18e2251a009c003002a06444f480a500061d3c0c886ff000e1f3c3348015162206744e287371faa2804019862b14121fec85c907b1102225c026896113b2004c0de8075009e20ac20c8813102a02a4126404f809e41ec34c882719860ac420e82f10bd22052027c829105a1a6420d8cc2809b00444a140338a9231243bd90871411001e001828d0066001c2c4804b01862822025c015002254b408240078066005420a87cf0006001c39b803d802a0ddc01bc5e51f1a5254408858f19a200d628681148067000c14684150066282400a83770e5d00ce4f480030043005414680a500370054038801102f2042c1f688d303264454193400f802200541bb89531296057c4a640078022500c1468020800b16b45b5400382a6004400a8003000a3e0c007800700363fd402c818b0c56087c4098811022e17942f4863b128227bc4fa89f3132a0ee41608033056e1b0c277403380363fd4001800f000a00547c1818b043e204c02c88110c760ee42f289ef015e22d44ca88fd00c9006e008800f280600147c186ff0161003e00a80050006001c00d80591f060044019803504020dcc095812721d210240438397001e) (ReplayFast.packedGroup 6 0x4b4001400f802a002c00390db082a025400186b50002056c00c86da8003004c0078015001a025400480110001004e00186b5001612543b180310206105400980950022001c005814d002a0ddc4f485e50b1e009c7c6401980221f3c04a800700160534348818b013e1ca446481e88027000c35a800b000e12543b18031012a0044004801d002a005c07985c10071003e006800b0012001c00a801300650036001800b000e1f3c04a8011029a002400a806300fe00b402c800d01de003c408872917d61164112400f8022001c005814d012a19a42f580750c7500360058007002a000c35a84950ec62bb401884011525002e00491e50005002600380030d6a002c074810f012a00242288ab68013002c04a801501d2001c0a7810f01f600440048475001a180412d400d802a03a400380fb058a000c35a81b302e9002e00494ff000500260048007029e1ca407480fb00b627a4829802a801300540048f8308be031c7fa818b000e069c004c009001600340078ff52856204c2f2863b0bd60ee44fc807b13e5003e00487cf0022500c00289e8801b003400f8ff500160044003800928061f3c1008691000612ac11191d92856204c08b93d10c5627a42fb89c5077200a430d8919123a1b7c0078a3b134e195c5f48f9902923c1433d400f8022265c1e98b2b15e2250c14d860e801700244f4800b09221794a1585e5000e000c00a838300864642005c007001227a420a801128060b6c00585e528561f3c3d280070d22174c4fe400b802a001c16d8009021a05a2004c00d00160024a15400b8afa002c006c07d0005002e2ef8251000e000c35a8011002a088c004800b0b6e15cc29083eb121a03940f387ad09f608840b387e105d6014c018400b938a028451140098522001e0018015000e00247c1800b09be1afc36384e10896016c27b800f0bb6117c26e400b802a00240018011001a04fc06380590032000400680030032004400a8009027e031c02c80070d6a002c0d140198012000c09f80c70d92005400386b500222b641f9884b072e006404480fb030204bc0ca8c45058e159458b914a8033004400a848118c6006a006c0091f06001c00180e9001a0064529802f0069006600194bf0b02001a006c0091f0600342f28007002a0a3400880c700b2016ca018024801f001c008805b280603a400c400d802a0024063800700b6004414680e900061ad401180fb01122d141cc840725aa46543d88569001a20443948c3110020b2c944400d9f06027c2cc95608013001c001800909be132c35f86c709c2112c146819102ca174432d882a8013001c0018009001e04fc52980e9005e003401ac5e500332a5407d400d8012003c0038003027e003400c8035002a03a400186b5002203ec0b28089168a0e640658e650bb2308c3454035800e00540b28076805f000c09f80070022280435f80608033001c001800f027e03a40048a53297e00446c7928b0bde2da439480fb22060be2007c00d0012001c33480030f9e006436480451e8a00bc2f28033001e00d440a83bb00e900d60018045002228042d681c2801f003c001403380061ad40088015018a1d3c3b1808d1e3a1a24168803101d601cc078817f00820e642008372805f006400480150006011436480070e6e00ac07d8181081203cc43d8765011900ae008801528061cdc00186b500be02242048ba90d15009602785908047000c01189f08033001c0b2819101d2000c35a80fb0d16017c22c800d00120044a01859300c9003ea858a34801b00440048003000e0054146813f00320094a0180450bca012c006841506ee1644007806b0b1e2054013c0351021009600a8011072200941bd86da804b05cc15d4019800e0024025800d0006005414680450d9204fc20a801106ee012494585ef102a20441358729011a009400c858e804b0054012818101f621ec07a9288804b00540088089004a1024084402580061ad402f80f70b2e1164345400d8006001c00a828d0d9204fc35a8071018a07ec3a78763028a0234018817f005603c40208399084e01ca004c00700060024a5f8581027d002600480070006004402d86c91e8a1204024857d0bbe40cc5e989428017021c3b281628013001c0018415051a04fc36484810092158408d857c800b000c00a86ff0e6e1794a4a858f1f1a414c002850d0ce209ac80c4007a9ce000e0a980070006005400480111f06025400680590016161c0d1800101123be40a740218182117c0c5400d812a001c001801500123e0c00885870016003420192d50c52015c0d1400d818e320c353400b8012001c04a821f004d00260a980090042001c7c180030022002c0d1805f28060bea005c009000e3e0c0018011002a161c0b290a527963ba2004c025002a001c0198059004200447c18003034600ec04380e90b0200f4203840525aa46542cc800b001a00242538243073a00c424185630202193c55193768017021c017816b00163be201ec033004200f400a8397046e28145008a0302864aaa012c015000e00cc02c8021004a00f6001805b00770054001800700b200441b980671f06068c095808701d600ec204903d00a900ee7c183970732094c02a803b001500ce01080070006004400a80ff0346021c16a816d1e0200c407a824700ce09ec1148050804b28140038f830ac2)) (q (ReplayFast.packedGroup 2 0xa000c0950016001c00a800100423e0a000c00f0002004c008800d000e002c0a6806d0002000c00480ef0022003400980070016053400787cf002e001404240178012002c007800100061ad424a809501461ca40b4400f8002004c00887cf012a001c005814d002a0ddc20a800f006e005a009c0950012) (ReplayFast.packedGroup 0 0x54c000800906fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437587 : (runProg 6 (evenMask 217) (s2437587,get4 s2437587 0) p2437587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h43 h58 h59 h60 h61 h64 h89 h94 h105 h107 h110 h122 h125 h188
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u124 := (R u60 Z3052 60)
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
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2437587 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2908,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z951,(R (R Z4126 u43 43) u107 107),Z951,Z951⟩,Z1572,Z2384⟩,⟨⟨Z459,Z3376,Z459,Z459⟩,(R u7 Z1116 7),Z1733,Z2580⟩,⟨⟨(R Z632 u69 69),Z3670,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1914 6),Z2703⟩,⟨⟨Z792,Z4055,Z792,Z792⟩,Z1434,(R u121 (R u105 Z2100 105) 121),Z2809⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z3208 u94 94) u110 110) u125 125),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z987,Z4145,Z987,Z987⟩,(R (R Z1610 u64 64) u160 160),(R Z2429 u107 107)⟩,⟨⟨Z512,Z3441,Z512,Z512⟩,(R u71 Z1153 71),Z1778,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z686,Z3811,Z686,Z686⟩,Z1353,(R u7 Z1962 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z854,Z4072,Z854,Z854⟩,Z1482,Z2223,Z2832⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z3263 u123 123) u125 125),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1027 u5 5),Z4167,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1644 1),Z2468⟩,⟨⟨Z559,Z3519,Z559,Z559⟩,Z1193,Z1828,Z2653⟩,⟨⟨(R u71 Z726 71),Z4021,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u60 Z1384 60),(R u71 Z2000 71),Z2766⟩,⟨⟨Z889,Z4090,Z889,Z889⟩,Z1502,(R (R Z2272 u107 107) u124 124),Z2850⟩⟩,⟨⟨⟨Z424,Z3317,Z424,Z424⟩,(R u6 Z1069 6),Z1701,(R u57 Z2503 57)⟩,⟨⟨Z590,Z3608,Z590,Z590⟩,(R u57 Z1229 57),Z1869,Z2674⟩,⟨⟨(R Z761 u8 8),(R (R Z4038 u43 43) u107 107),(R Z761 u8 8),(R Z761 u8 8)⟩,Z1406,Z2038,Z2790⟩,⟨⟨(R Z924 u3 3),Z4108,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1550,Z2333,Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2927 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z972 u148 148),(R (R Z4131 u43 43) u107 107),(R Z972 u148 148),(R Z972 u148 148)⟩,Z1578,Z2392⟩,⟨⟨(R Z469 u66 66),Z3384,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u7 Z1124 7),(R Z1744 u66 66),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z641 6),Z3696,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R (R Z1317 u89 89) u94 94) u122 122),(R u6 Z1921 6),Z2713⟩,⟨⟨(R u1 Z802 1),Z4059,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1449 u157 157),Z2117,Z2813⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z995,Z4149,Z995,Z995⟩,Z1620,(R Z2434 u107 107)⟩,⟨⟨Z527,Z3469,Z527,Z527⟩,Z1163,(R (R Z1798 u67 67) u107 107),Z2639⟩,⟨⟨(R u7 Z695 7),Z3823,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1971 7),Z2753⟩,⟨⟨Z863,Z4077,Z863,Z863⟩,Z1486,(R u60 Z2237 60),Z2836⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3298,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1041,(R u1 Z1656 1),(R Z2482 u110 110)⟩,⟨⟨Z565,Z3545,Z565,Z565⟩,Z1200,Z1839,Z2657⟩,⟨⟨(R u71 Z732 71),Z4025,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u60 Z1388 60),Z2005,Z2771⟩,⟨⟨(R Z897 u66 66),Z4094,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1536,Z2280,Z2856⟩⟩,⟨⟨⟨Z433,Z3321,Z433,Z433⟩,(R u6 Z1076 6),Z1710,Z2541⟩,⟨⟨(R Z602 u5 5),Z3632,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u57 Z1235 57),Z1881,Z2680⟩,⟨⟨Z771,Z4042,Z771,Z771⟩,Z1413,Z2043,Z2794⟩,⟨⟨Z929,(R (R Z4113 u43 43) u107 107),Z929,Z929⟩,Z1558,Z2337,Z2892⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z141,Z141⟩,⟨(R Z977 u148 148),Z4135,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1585,(R Z2408 u43 43)⟩,⟨⟨Z477,Z3390,Z477,Z477⟩,(R u7 Z1130 7),Z1752,Z2594⟩,⟨⟨(R u6 Z648 6),Z3750,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1321 u94 94) u122 122),(R u70 Z1935 70),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u1 Z811 1),Z4064,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1453 u61 61) u157 157),(R (R (R Z2140 u41 41) u58 58) u170 170),Z2818⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R (R Z3237 u59 59) u61 61) u191 191),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1001,Z4154,Z1001,Z1001⟩,Z1630,Z2440⟩,⟨⟨(R Z548 u140 140),Z3489,(R Z548 u140 140),(R Z548 u140 140)⟩,Z1174,Z1806,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z703 7),Z3866,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1375,(R u7 Z1977 7),Z2757⟩,⟨⟨Z873,Z4081,Z873,Z873⟩,Z1491,Z2241,Z2840⟩⟩,⟨⟨⟨(R (R Z391 u41 41) u137 137),Z3305,(R (R Z391 u41 41) u137 137),(R (R Z391 u41 41) u137 137)⟩,(R Z1051 u69 69),(R u105 (R u65 Z1675 65) 105),Z2486⟩,⟨⟨Z572,Z3555,Z572,Z572⟩,(R Z1210 u72 72),Z1847,(R u60 Z2661 60)⟩,⟨⟨Z745,Z4030,Z745,Z745⟩,Z1392,Z2019,Z2781⟩,⟨⟨Z903,Z4098,Z903,Z903⟩,Z1540,(R (R (R Z2301 u41 41) u61 61) u173 173),Z2862⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3328,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u70 Z1089 70),Z1720,Z2553⟩,⟨⟨Z612,Z3641,Z612,Z612⟩,Z1274,Z1890,Z2689⟩,⟨⟨Z778,Z4047,Z778,Z778⟩,(R Z1425 u124 124),Z2051,Z2801⟩,⟨⟨Z937,Z4117,Z937,Z937⟩,Z1563,Z2342,Z2898⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z981,Z4140,Z981,Z981⟩,Z1590,Z2416⟩,⟨⟨(R (R Z500 u3 3) u43 43),Z3422,(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,(R u71 Z1146 71),(R (R Z1771 u3 3) u43 43),Z2613⟩,⟨⟨(R u70 Z661 70),Z3757,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1947 70),Z2730⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4068,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),(R u105 Z2145 105),Z2823⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z3258 u123 123) u125 125),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1013,Z4160,Z1013,Z1013⟩,(R Z1637 u94 94),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R Z553 u140 140),Z3500,(R Z553 u140 140),(R Z553 u140 140)⟩,(R Z1184 u8 8),(R Z1824 u164 164),(R u60 Z2649 60)⟩,⟨⟨(R u71 Z717 71),Z4017,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1380,(R u71 Z1993 71),Z2761⟩,⟨⟨Z880,Z4085,Z880,Z880⟩,Z1496,Z2262,Z2845⟩⟩,⟨⟨⟨(R u65 Z405 65),(R Z3312 u124 124),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u6 Z1060 6),Z1693,(R u57 Z2496 57)⟩,⟨⟨Z577,Z3598,Z577,Z577⟩,(R u57 Z1220 57),Z1851,(R u60 Z2665 60)⟩,⟨⟨Z752,Z4034,Z752,Z752⟩,Z1396,Z2028,Z2785⟩,⟨⟨Z913,(R (R Z4103 u43 43) u107 107),Z913,Z913⟩,Z1545,(R (R Z2326 u110 110) u125 125),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨Z450,Z3357,Z450,Z450⟩,(R u70 Z1102 70),Z1725,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z622,Z3651,Z622,Z622⟩,Z1281,(R Z1901 u69 69),(R Z2697 u124 124)⟩,⟨⟨(R Z787 u72 72),Z4051,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1429,(R Z2061 u72 72),Z2805⟩,⟨⟨(R Z947 u67 67),Z4122,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1567,Z2348,Z2902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2909,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z952,(R (R Z4127 u43 43) u107 107),Z952,Z952⟩,Z1573,Z2385⟩,⟨⟨Z460,Z3378,Z460,Z460⟩,(R u7 Z1118 7),Z1736,Z2583⟩,⟨⟨Z633,Z3689,Z633,Z633⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1915 6),Z2704⟩,⟨⟨(R u1 Z795 1),Z4056,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1436,(R u121 (R u105 Z2107 105) 121),Z2810⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R (R Z3209 u94 94) u110 110) u122 122) u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z990,Z4146,Z990,Z990⟩,(R (R Z1612 u64 64) u160 160),(R Z2430 u107 107)⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3443,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R u71 Z1155 71),Z1784,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z688 7),Z3816,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1356,(R u7 Z1965 7),(R Z2750 u125 125)⟩,⟨⟨Z856,Z4073,Z856,Z856⟩,Z1483,Z2234,Z2833⟩⟩,⟨⟨⟨Z368,Z3292,Z368,Z368⟩,Z1035,(R u1 Z1647 1),Z2470⟩,⟨⟨Z560,Z3521,Z560,Z560⟩,Z1194,Z1833,Z2654⟩,⟨⟨(R u71 Z727 71),(R (R Z4022 u43 43) u107 107),(R u71 Z727 71),(R u71 Z727 71)⟩,(R u60 Z1385 60),(R u71 Z2002 71),Z2767⟩,⟨⟨(R Z892 u66 66),Z4091,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1505,(R (R Z2273 u107 107) u124 124),Z2853⟩⟩,⟨⟨⟨Z425,Z3318,Z425,Z425⟩,(R u6 Z1071 6),Z1704,(R u57 Z2505 57)⟩,⟨⟨Z596,Z3610,Z596,Z596⟩,(R u57 Z1231 57),(R Z1874 u5 5),Z2676⟩,⟨⟨(R Z763 u8 8),Z4039,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1407,Z2039,Z2791⟩,⟨⟨Z925,Z4109,Z925,Z925⟩,Z1552,Z2334,Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z973 u148 148),Z4132,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1579,Z2396⟩,⟨⟨(R Z471 u66 66),Z3385,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u7 Z1126 7),(R Z1745 u66 66),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z642 6),Z3743,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R (R Z1318 u89 89) u94 94) u122 122),(R u6 Z1923 6),Z2719⟩,⟨⟨(R u1 Z804 1),Z4061,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1450 u61 61) u157 157),Z2128,Z2814⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z4151,Z998,Z998⟩,Z1621,Z2435⟩,⟨⟨Z532,Z3470,Z532,Z532⟩,Z1168,Z1799,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z697 7),Z3824,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1973 7),Z2754⟩,⟨⟨(R Z866 u2 2),Z4078,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1487,Z2238,Z2837⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3299,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1043,(R (R Z1661 u41 41) u161 161),(R Z2483 u110 110)⟩,⟨⟨Z566,Z3546,Z566,Z566⟩,Z1202,Z1841,(R u60 Z2658 60)⟩,⟨⟨Z735,Z4026,Z735,Z735⟩,Z1389,Z2011,Z2776⟩,⟨⟨Z898,Z4095,Z898,Z898⟩,Z1537,(R (R (R Z2297 u41 41) u61 61) u173 173),Z2857⟩⟩,⟨⟨⟨Z434,Z3323,Z434,Z434⟩,(R u6 Z1077 6),(R Z1715 u2 2),Z2547⟩,⟨⟨Z607,Z3633,Z607,Z607⟩,Z1237,Z1884,Z2683⟩,⟨⟨Z772,Z4043,Z772,Z772⟩,Z1415,Z2045,Z2796⟩,⟨⟨Z931,Z4114,Z931,Z931⟩,Z1560,Z2339,Z2895⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z161,Z161⟩,⟨Z978,Z4136,Z978,Z978⟩,Z1586,Z2410⟩,⟨⟨Z480,Z3412,Z480,Z480⟩,(R u71 Z1139 71),Z1758,Z2601⟩,⟨⟨(R u6 Z650 6),Z3752,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1322,(R u70 Z1938 70),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u65 Z821 65),Z4065,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1454 u61 61) u157 157),(R (R (R Z2141 u41 41) u58 58) u170 170),Z2819⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3245,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1002,Z4156,Z1002,Z1002⟩,(R Z1634 u94 94),Z2444⟩,⟨⟨(R Z550 u140 140),Z3491,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1176,Z1812,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z704 7),Z3868,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1376,(R u7 Z1978 7),Z2758⟩,⟨⟨Z875,Z4082,Z875,Z875⟩,Z1492,(R u60 Z2242 60),Z2841⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3306,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1053 u69 69),(R u65 Z1679 65),(R Z2487 u110 110)⟩,⟨⟨Z574,Z3557,Z574,Z574⟩,(R Z1212 u72 72),Z1848,(R u60 Z2662 60)⟩,⟨⟨Z746,Z4031,Z746,Z746⟩,(R u60 Z1393 60),Z2022,Z2782⟩,⟨⟨Z905,Z4100,Z905,Z905⟩,Z1541,(R (R (R Z2302 u41 41) u61 61) u173 173),Z2863⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3351,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u70 Z1093 70),Z1721,Z2560⟩,⟨⟨Z616,Z3642,Z616,Z616⟩,Z1275,Z1892,Z2692⟩,⟨⟨Z781,Z4048,Z781,Z781⟩,(R Z1426 u124 124),Z2054,Z2802⟩,⟨⟨Z939,Z4118,Z939,Z939⟩,Z1564,Z2343,Z2899⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R (R Z3205 u110 110) u122 122) u125 125),Z187,Z187⟩,⟨Z982,Z4141,Z982,Z982⟩,Z1595,Z2418⟩,⟨⟨Z501,Z3424,Z501,Z501⟩,(R u71 Z1148 71),(R (R Z1772 u3 3) u43 43),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u70 Z664 70),Z3773,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1950 70),Z2736⟩,⟨⟨Z845,Z4069,Z845,Z845⟩,(R (R Z1478 u94 94) u125 125),(R u105 Z2147 105),Z2824⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z3259 u123 123) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1019,Z4161,Z1019,Z1019⟩,Z1638,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z554,Z3501,Z554,Z554⟩,(R Z1186 u8 8),(R Z1825 u164 164),Z2650⟩,⟨⟨(R u71 Z720 71),Z4018,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1381,(R u71 Z1994 71),Z2762⟩,⟨⟨Z882,Z4086,Z882,Z882⟩,Z1497,Z2264,Z2846⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),(R Z3313 u124 124),(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u6 Z1063 6),Z1695,(R u57 Z2497 57)⟩,⟨⟨Z578,Z3599,Z578,Z578⟩,(R u57 Z1223 57),Z1852,Z2666⟩,⟨⟨Z755,Z4035,Z755,Z755⟩,Z1402,(R Z2033 u8 8),Z2786⟩,⟨⟨Z916,Z4105,Z916,Z916⟩,Z1546,Z2330,(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨Z451,Z3372,Z451,Z451⟩,(R Z1105 u94 94),Z1727,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z625,Z3661,Z625,Z625⟩,Z1286,(R Z1904 u69 69),(R Z2698 u124 124)⟩,⟨⟨(R Z789 u72 72),Z4052,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1430,(R Z2063 u72 72),Z2806⟩,⟨⟨(R Z948 u67 67),(R (R Z4123 u43 43) u107 107),(R Z948 u67 67),(R Z948 u67 67)⟩,Z1569,Z2351,Z2904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2910,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z957,(R (R Z4128 u43 43) u107 107),Z957,Z957⟩,Z1575,Z2386⟩,⟨⟨Z463,Z3380,Z463,Z463⟩,(R u7 Z1120 7),(R Z1741 u66 66),Z2586⟩,⟨⟨(R u6 Z635 6),Z3690,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1918 6),Z2706⟩,⟨⟨(R u1 Z798 1),Z4057,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1439,(R u121 (R u105 Z2109 105) 121),Z2811⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3211,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z992,Z4147,Z992,Z992⟩,(R (R Z1613 u64 64) u160 160),(R Z2431 u107 107)⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z3445,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R u71 Z1156 71),(R (R Z1794 u67 67) u107 107),Z2627⟩,⟨⟨(R u7 Z691 7),Z3817,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1365,(R u7 Z1967 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z858,Z4075,Z858,Z858⟩,Z1484,(R u60 Z2235 60),Z2834⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3293,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1037,(R u1 Z1650 1),Z2480⟩,⟨⟨Z561,Z3522,Z561,Z561⟩,Z1196,Z1836,(R u60 Z2655 60)⟩,⟨⟨(R u71 Z729 71),Z4023,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1386,(R u71 Z2003 71),Z2768⟩,⟨⟨(R Z894 u66 66),(R (R Z4092 u43 43) u107 107),(R Z894 u66 66),(R Z894 u66 66)⟩,Z1534,Z2276,Z2854⟩⟩,⟨⟨⟨Z428,Z3319,Z428,Z428⟩,(R u6 Z1073 6),Z1705,(R u57 Z2506 57)⟩,⟨⟨Z599,Z3611,Z599,Z599⟩,(R u57 Z1232 57),(R Z1875 u5 5),Z2677⟩,⟨⟨Z768,Z4040,Z768,Z768⟩,Z1409,Z2040,Z2792⟩,⟨⟨Z926,Z4111,Z926,Z926⟩,Z1553,Z2335,Z2890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3158,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z975 u148 148),Z4133,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1581,Z2398⟩,⟨⟨(R Z472 u66 66),Z3386,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u7 Z1127 7),Z1746,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z644 6),Z3746,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1319 u89 89) u122 122),(R u6 Z1924 6),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u1 Z806 1),Z4062,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1451 u61 61) u157 157),Z2135,Z2815⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z4152,Z999,Z999⟩,Z1622,Z2437⟩,⟨⟨Z538,Z3472,Z538,Z538⟩,Z1170,Z1800,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z700 7),Z3825,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1974 7),Z2755⟩,⟨⟨(R Z868 u2 2),Z4079,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1488,(R u60 Z2239 60),Z2838⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3300,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1045,(R u65 Z1670 65),(R Z2484 u110 110)⟩,⟨⟨Z567,Z3550,Z567,Z567⟩,Z1204,Z1842,Z2659⟩,⟨⟨Z739,Z4027,Z739,Z739⟩,(R u60 Z1390 60),Z2016,Z2777⟩,⟨⟨Z900,Z4096,Z900,Z900⟩,Z1538,(R (R (R Z2299 u41 41) u61 61) u173 173),Z2858⟩⟩,⟨⟨⟨Z437,Z3325,Z437,Z437⟩,(R Z1079 u150 150),(R Z1716 u2 2),Z2548⟩,⟨⟨Z609,Z3635,Z609,Z609⟩,Z1269,Z1886,Z2685⟩,⟨⟨Z775,Z4044,Z775,Z775⟩,Z1418,Z2048,Z2797⟩,⟨⟨Z933,Z4115,Z933,Z933⟩,Z1561,Z2340,Z2896⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z979,Z4138,Z979,Z979⟩,Z1587,Z2411⟩,⟨⟨Z486,Z3415,Z486,Z486⟩,(R u71 Z1142 71),(R (R Z1768 u3 3) u43 43),Z2607⟩,⟨⟨(R u6 Z651 6),Z3754,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1333,(R u70 Z1941 70),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u65 Z824 65),Z4066,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1468,(R (R (R Z2142 u41 41) u58 58) u170 170),Z2820⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3246,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1003,Z4157,Z1003,Z1003⟩,(R Z1635 u94 94),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R Z551 u140 140),Z3495,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1178,(R Z1820 u164 164),Z2647⟩,⟨⟨(R u7 Z706 7),Z4015,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1378,(R u71 Z1988 71),Z2759⟩,⟨⟨Z876,Z4083,Z876,Z876⟩,Z1493,(R u60 Z2243 60),Z2843⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3310,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1054 u69 69),(R u105 (R u65 Z1681 65) 105),(R u57 Z2490 57)⟩,⟨⟨Z575,Z3581,Z575,Z575⟩,(R Z1213 u72 72),Z1849,Z2663⟩,⟨⟨Z749,Z4032,Z749,Z749⟩,(R u60 Z1394 60),Z2023,Z2783⟩,⟨⟨Z907,Z4101,Z907,Z907⟩,Z1543,(R u105 Z2315 105),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3352,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u70 Z1095 70),Z1722,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z618,Z3644,Z618,Z618⟩,Z1277,Z1895,(R Z2694 u124 124)⟩,⟨⟨Z784,Z4049,Z784,Z784⟩,(R Z1427 u124 124),(R Z2059 u72 72),Z2803⟩,⟨⟨Z942,Z4119,Z942,Z942⟩,Z1565,Z2345,Z2900⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z3206 u94 94) u122 122) u125 125),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z984,Z4142,Z984,Z984⟩,Z1601,Z2422⟩,⟨⟨Z503,Z3425,Z503,Z503⟩,(R u71 Z1150 71),Z1773,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u70 Z670 70),Z3800,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1346 u59 59) u155 155),(R Z1952 u110 110),Z2742⟩,⟨⟨Z847,Z4070,Z847,Z847⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),(R u105 Z2152 105),Z2829⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z3260 u123 123) u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1022,Z4163,Z1022,Z1022⟩,(R Z1639 u94 94),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z556,Z3505,Z556,Z556⟩,(R Z1187 u8 8),Z1826,Z2651⟩,⟨⟨(R u71 Z721 71),Z4019,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u60 Z1382 60),(R u71 Z1997 71),Z2764⟩,⟨⟨Z884,Z4088,Z884,Z884⟩,Z1499,Z2267,Z2847⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),(R Z3315 u124 124),(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u6 Z1065 6),Z1696,(R u57 Z2499 57)⟩,⟨⟨Z579,Z3602,Z579,Z579⟩,(R u57 Z1225 57),Z1860,(R u60 Z2667 60)⟩,⟨⟨Z758,Z4036,Z758,Z758⟩,Z1403,(R Z2034 u8 8),Z2787⟩,⟨⟨(R Z919 u3 3),Z4106,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1547,Z2331,(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨Z453,Z3373,Z453,Z453⟩,Z1110,Z1730,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R Z627 u69 69),Z3663,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1291 u58 58) u154 154),Z1905,(R Z2699 u124 124)⟩,⟨⟨(R Z790 u72 72),(R (R Z4053 u43 43) u107 107),(R Z790 u72 72),(R Z790 u72 72)⟩,Z1431,(R u121 (R u105 Z2096 105) 121),Z2807⟩,⟨⟨(R Z949 u67 67),(R (R Z4124 u43 43) u107 107),(R Z949 u67 67),(R Z949 u67 67)⟩,Z1570,Z2355,Z2906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2911,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z958,(R (R Z4130 u43 43) u107 107),Z958,Z958⟩,Z1576,Z2390⟩,⟨⟨Z466,Z3382,Z466,Z466⟩,(R u7 Z1122 7),(R Z1743 u66 66),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3691,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1309,(R u6 Z1920 6),Z2707⟩,⟨⟨(R u1 Z800 1),Z4058,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1445,(R (R u105 Z2112 105) u107 107),Z2812⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3231,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z993,Z4148,Z993,Z993⟩,Z1618,(R Z2433 u107 107)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z3446,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,Z1158,(R (R Z1796 u67 67) u107 107),Z2630⟩,⟨⟨(R u7 Z694 7),Z3818,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1369 u89 89),(R u7 Z1968 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z860,Z4076,Z860,Z860⟩,Z1485,Z2236,Z2835⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3294,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1039,(R u1 Z1653 1),Z2481⟩,⟨⟨Z563,Z3524,Z563,Z563⟩,Z1198,Z1837,(R u60 Z2656 60)⟩,⟨⟨(R u71 Z730 71),Z4024,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1387,(R u71 Z2004 71),Z2770⟩,⟨⟨(R Z896 u66 66),Z4093,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1535,Z2278,Z2855⟩⟩,⟨⟨⟨Z431,Z3320,Z431,Z431⟩,(R u6 Z1074 6),Z1707,Z2511⟩,⟨⟨(R Z601 u5 5),Z3613,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u57 Z1234 57),Z1880,Z2679⟩,⟨⟨Z769,Z4041,Z769,Z769⟩,Z1412,Z2042,Z2793⟩,⟨⟨Z928,Z4112,Z928,Z928⟩,Z1555,Z2336,Z2891⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3178,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z976 u148 148),Z4134,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1584,(R Z2404 u43 43)⟩,⟨⟨Z474,Z3388,Z474,Z474⟩,(R u7 Z1129 7),Z1749,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z647 6),Z3749,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R (R Z1320 u89 89) u94 94) u122 122),(R u6 Z1925 6),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u1 Z808 1),Z4063,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1452 u61 61) u157 157),(R (R (R Z2138 u41 41) u58 58) u170 170),Z2817⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,Z4153,Z1000,Z1000⟩,Z1623,Z2439⟩,⟨⟨Z540,Z3488,Z540,Z540⟩,Z1172,Z1804,(R Z2643 u113 113)⟩,⟨⟨(R u7 Z701 7),Z3854,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1976 7),Z2756⟩,⟨⟨Z872,(R (R Z4080 u43 43) u107 107),Z872,Z872⟩,Z1490,(R u60 Z2240 60),Z2839⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3304,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1048,(R u65 Z1673 65),(R Z2485 u110 110)⟩,⟨⟨Z569,Z3553,Z569,Z569⟩,Z1207,Z1846,Z2660⟩,⟨⟨Z742,Z4028,Z742,Z742⟩,(R u60 Z1391 60),Z2017,Z2780⟩,⟨⟨Z902,Z4097,Z902,Z902⟩,Z1539,(R (R Z2300 u61 61) u173 173),Z2859⟩⟩,⟨⟨⟨Z440,Z3327,Z440,Z440⟩,(R u70 Z1086 70),(R Z1718 u2 2),Z2551⟩,⟨⟨Z610,Z3639,Z610,Z610⟩,Z1272,Z1889,Z2686⟩,⟨⟨Z777,Z4046,Z777,Z777⟩,(R Z1423 u124 124),Z2049,Z2800⟩,⟨⟨Z935,Z4116,Z935,Z935⟩,Z1562,Z2341,Z2897⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z3183 u58 58) u61 61) u190 190),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z980,Z4139,Z980,Z980⟩,Z1589,Z2412⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z3417,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R u71 Z1144 71),(R Z1769 u3 3),Z2610⟩,⟨⟨(R u6 Z653 6),Z3756,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1339,(R u70 Z1944 70),Z2729⟩,⟨⟨(R u65 Z830 65),(R (R Z4067 u43 43) u107 107),(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),(R (R Z2143 u58 58) u170 170),Z2821⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3247,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1004,Z4158,Z1004,Z1004⟩,(R Z1636 u94 94),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R Z552 u140 140),Z3498,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1181,(R Z1823 u164 164),Z2648⟩,⟨⟨(R u71 Z714 71),Z4016,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u60 Z1379 60),(R u71 Z1991 71),Z2760⟩,⟨⟨Z878,Z4084,Z878,Z878⟩,Z1494,Z2260,Z2844⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),(R Z3311 u124 124),(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,Z1057,(R u105 (R u65 Z1684 65) 105),(R u57 Z2493 57)⟩,⟨⟨Z576,Z3586,Z576,Z576⟩,(R Z1214 u72 72),Z1850,(R u60 Z2664 60)⟩,⟨⟨Z751,Z4033,Z751,Z751⟩,(R u60 Z1395 60),Z2025,Z2784⟩,⟨⟨Z911,Z4102,Z911,Z911⟩,Z1544,(R u105 Z2320 105),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨Z448,Z3353,Z448,Z448⟩,(R u70 Z1099 70),Z1724,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z619,Z3645,Z619,Z619⟩,Z1280,(R Z1900 u69 69),(R Z2695 u124 124)⟩,⟨⟨(R Z786 u72 72),Z4050,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1428,(R Z2060 u72 72),Z2804⟩,⟨⟨(R Z945 u67 67),Z4121,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1566,Z2346,Z2901⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R (R Z3207 u94 94) u110 110) u122 122) u125 125),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z986,Z4143,Z986,Z986⟩,(R (R Z1609 u64 64) u160 160),Z2424⟩,⟨⟨Z506,Z3427,Z506,Z506⟩,(R u71 Z1152 71),Z1775,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R (R Z682 u94 94) u110 110),Z3810,(R (R Z682 u94 94) u110 110),(R (R Z682 u94 94) u110 110)⟩,(R (R Z1347 u59 59) u155 155),Z1958,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z849,Z4071,Z849,Z849⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2169 u110 110) u122 122),Z2830⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3261 u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1025 u5 5),Z4164,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1640,Z2467⟩,⟨⟨Z557,Z3517,Z557,Z557⟩,(R Z1189 u8 8),Z1827,(R u60 Z2652 60)⟩,⟨⟨(R u71 Z723 71),Z4020,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1383,(R u71 Z1999 71),Z2765⟩,⟨⟨Z886,Z4089,Z886,Z886⟩,Z1500,(R (R Z2270 u107 107) u124 124),Z2849⟩⟩,⟨⟨⟨Z421,(R Z3316 u124 124),Z421,Z421⟩,(R u6 Z1067 6),Z1698,(R u57 Z2502 57)⟩,⟨⟨Z580,Z3603,Z580,Z580⟩,(R u57 Z1226 57),Z1866,Z2670⟩,⟨⟨(R Z760 u8 8),Z4037,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1404,(R Z2035 u8 8),Z2788⟩,⟨⟨(R Z921 u3 3),Z4107,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1549,Z2332,Z2886⟩⟩,⟨⟨⟨Z457,Z3375,Z457,Z457⟩,(R u7 Z1113 7),Z1731,Z2579⟩,⟨⟨(R Z628 u69 69),Z3665,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1912 6),Z2700⟩,⟨⟨(R Z791 u72 72),Z4054,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1433,(R u121 (R u105 Z2098 105) 121),Z2808⟩,⟨⟨(R Z950 u67 67),(R (R Z4125 u43 43) u107 107),(R Z950 u67 67),(R Z950 u67 67)⟩,Z1571,Z2382,Z2907⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437587 ok2437587)
