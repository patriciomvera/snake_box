import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2474026 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3424567) (lf 548869) (lf 548869)) (node (lf 127005338443943) (lf 128657491050586) (lf 127005338443943) (lf 127005338443943)) (lf 5570601027) (lf 7181475939)) (node (node (lf 1695889) (lf 3359079) (lf 1695889) (lf 1695889)) (lf 15906349229) (lf 1053955576194228418) (lf 61030211084331)) (node (node (lf 1253401) (lf 15435874309) (lf 1253401) (lf 1253401)) (lf 4228276263) (lf 48933972254741) (lf 13577299093589848621104)) (node (node (lf 14966595743) (lf 98966247473176) (lf 14966595743) (lf 14966595743)) (lf 68723839311901) (lf 52232909905947) (lf 3178761))) (node (node (node (lf 1089541) (lf 3473729) (lf 1089541) (lf 1089541)) (lf 89464347826477860678582280) (lf 14295802051) (lf 13134568224772871192612)) (node (node (lf 1712273) (lf 3359091) (lf 1712273) (lf 1712273)) (lf 12819226795) (lf 15906480331) (lf 7315742765)) (node (node (lf 7969714099905612644488) (lf 12080701492) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8120705081) (lf 52232775720983) (lf 141303956054201)) (node (node (lf 10805813401) (lf 119858042454056) (lf 10805813401) (lf 10805813401)) (lf 139101174472861) (lf 12839352759550854397980) (lf 3522835))) (node (node (node (lf 1368199) (lf 3342667) (lf 1368199) (lf 1368199)) (lf 8560118009301034107016) (lf 14430101703) (lf 13208364209366475784230)) (node (node (lf 29139004497941) (lf 3391869) (lf 29139004497941) (lf 29139004497941)) (lf 797232803100295312) (lf 7449862223) (lf 139104127590605)) (node (node (lf 1286173) (lf 15704580202) (lf 1286173) (lf 1286173)) (lf 136902151184565) (lf 1777753) (lf 208915598770236)) (node (node (lf 93469629776035) (lf 105565599039546) (lf 93469629776035) (lf 93469629776035)) (lf 516127) (lf 9298154428528259072156) (lf 3457315))) (node (node (node (lf 1417361) (lf 3195229) (lf 1417361) (lf 1417361)) (lf 1417261) (lf 15638143113) (lf 8121032805)) (node (node (lf 7822230220957683957892) (lf 11274616837) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464596172608782372) (lf 5839167571) (lf 61030076833839)) (node (node (lf 14832345237) (lf 14228267092) (lf 14832345237) (lf 14832345237)) (lf 11584825526706189451290) (lf 16711885013) (lf 17249050817)) (node (node (lf 125905692598437) (lf 138551351017536) (lf 125905692598437) (lf 125905692598437)) (lf 106115557171361) (lf 14967054545) (lf 3244331)))) (node (node (node (node (lf 548899) (lf 3359035) (lf 548899) (lf 548899)) (node (lf 1035923583015338118) (lf 128658162139236) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6644359235) (lf 6913024067)) (node (node (lf 1433759) (lf 3539303) (lf 1433759) (lf 1433759)) (lf 4228259887) (lf 5167996997) (lf 13355938164705535475786)) (node (node (lf 18143619768329) (lf 16643981317) (lf 18143619768329) (lf 18143619768329)) (lf 1396149973103820838) (lf 12544182333624451366932) (lf 811091)) (node (node (lf 14966841503) (lf 117657945423896) (lf 14966841503) (lf 14966841503)) (lf 95509714830349899919622172) (lf 12765570287405265141786) (lf 3195149))) (node (node (node (lf 565253) (lf 3195205) (lf 565253) (lf 565253)) (lf 128104447402149) (lf 14295867589) (lf 129757943210180)) (node (node (lf 1812127763) (lf 3539315) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 15906480325) (lf 8389501029)) (node (node (lf 7969822190145161560200) (lf 12886007872) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953542185) (lf 12617996333166656897094) (lf 136904768684216)) (node (node (lf 2617548835) (lf 136350717116456) (lf 2617548835) (lf 2617548835)) (lf 1564735) (lf 14832853197) (lf 3277079))) (node (node (node (lf 9740061023700435124228) (lf 3375445) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 58827831861283) (lf 127008023109831) (lf 130857454854310)) (node (node (lf 83418980732527781374738436) (lf 3506557) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959857203) (lf 13893198023) (lf 1067481769849749676)) (node (node (lf 6241361947) (lf 16912539772) (lf 6241361947) (lf 6241361947)) (lf 106115288604825) (lf 66526426865689) (lf 16980484317)) (node (node (lf 55528894275619) (lf 125356808634426) (lf 55528894275619) (lf 55528894275619)) (lf 105565935583390) (lf 6376087583) (lf 3309861))) (node (node (node (lf 1679533) (lf 3211615) (lf 1679533) (lf 1679533)) (lf 3288703013) (lf 1044953874094915720) (lf 136904835916005)) (node (node (lf 47830836387863) (lf 12482723845) (lf 47830836387863) (lf 47830836387863)) (lf 11363464596172608667668) (lf 6107619411) (lf 7449927727)) (node (node (lf 2214846487) (lf 14630920282) (lf 2214846487) (lf 2214846487)) (lf 35738222026805) (lf 136903762026649) (lf 3187075)) (node (node (lf 8412526040113556504708) (lf 126458065109076) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197728417) (lf 17248788697) (lf 3178801)))) (node (node (node (node (lf 1597573) (lf 3178813) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 136354877866086) (lf 22542605918217) (lf 22542605918217)) (lf 111063963566275) (lf 106993846205060452603936802)) (node (node (lf 1187857) (lf 3457387) (lf 1187857) (lf 1187857)) (lf 4228243495) (lf 6241787981) (lf 16040960235)) (node (node (lf 84628054252200188107210772) (lf 1187847) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1396149972701069334) (lf 120960776315076) (lf 2039929)) (node (node (lf 35736342732825) (lf 128653061865496) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472891) (lf 1810525) (lf 3326221))) (node (node (node (lf 1613957) (lf 3162439) (lf 1613957) (lf 1613957)) (lf 101716168335497) (lf 8412670172895966150788) (lf 1062977070777794724)) (node (node (lf 10134659219) (lf 3424633) (lf 10134659219) (lf 10134659219)) (lf 3288719401) (lf 5436465227) (lf 8389500973)) (node (node (lf 10404224882845128286226) (lf 14362402902) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279119913) (lf 12617996332616565440534) (lf 2072763)) (node (node (lf 2886000675) (lf 116560312827956) (lf 2886000675) (lf 2886000675)) (lf 4362592287) (lf 139103053766869) (lf 3490073))) (node (node (node (lf 368657) (lf 3359063) (lf 368657) (lf 368657)) (lf 96218878664867) (lf 15637995717) (lf 130857387475110)) (node (node (lf 117108525670547) (lf 1105925) (lf 117108525670547) (lf 117108525670547)) (lf 417827) (lf 16040845519) (lf 7449960551)) (node (node (lf 6241361941) (lf 11275477032) (lf 6241361941) (lf 6241361941)) (lf 864792845361676440) (lf 119311441764505) (lf 901214)) (node (node (lf 55528894341157) (lf 138550948364346) (lf 55528894341157) (lf 55528894341157)) (lf 11806208975238779568176) (lf 14967070935) (lf 3309863))) (node (node (node (lf 647185) (lf 3514795) (lf 647185) (lf 647185)) (lf 7315234853) (lf 58829979623499) (lf 136904835915945)) (node (node (lf 84023517438318590189256710) (lf 14227767301) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103366442524836) (lf 6107586579) (lf 131407344877742)) (node (node (lf 4228112411) (lf 15436226662) (lf 4228112411) (lf 4228112411)) (lf 33539064504349) (lf 16711884953) (lf 3260675)) (node (node (lf 3154452519) (lf 119861129461846) (lf 3154452519) (lf 3154452519)) (lf 9445602264933595545776) (lf 17248755873) (lf 3375413)))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 57727649128487) (lf 138555109113976) (lf 57727649128487) (lf 57727649128487)) (lf 55531042086981) (lf 55531981545509)) (node (node (lf 663569) (lf 3441009) (lf 663569) (lf 663569)) (lf 11879702699) (lf 7315628109) (lf 1941613)) (node (node (lf 88520954929301) (lf 10201653272) (lf 88520954929301) (lf 88520954929301)) (lf 3825639449) (lf 120960574849172) (lf 206716306915384)) (node (node (lf 106113677910169) (lf 102265856147496) (lf 106113677910169) (lf 106113677910169)) (lf 106115557138605) (lf 68725718605901) (lf 3260687))) (node (node (node (lf 319495) (lf 3162443) (lf 319495) (lf 319495)) (lf 8560118009301034123428) (lf 12027664488512300269574) (lf 13208364209916567371846)) (node (node (lf 1220629) (lf 3539321) (lf 1220629) (lf 1220629)) (lf 4362477609) (lf 6375989323) (lf 130307900350669)) (node (node (lf 102814874558611) (lf 15301927012) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023577) (lf 122060287959190) (lf 138554170359994)) (node (node (lf 87650737709102135901454371) (lf 126455917625396) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 516155) (lf 16980353229) (lf 3277083))) (node (node (node (lf 630813) (lf 3359067) (lf 630813) (lf 630813)) (lf 129205167022243) (lf 15638143173) (lf 57731273498665)) (node (node (lf 117110136316053) (lf 1089553) (lf 117110136316053) (lf 117110136316053)) (lf 1482805) (lf 14027448525) (lf 909391)) (node (node (lf 12684861595) (lf 12483436602) (lf 12684861595) (lf 12684861595)) (lf 34638710399019) (lf 16711885015) (lf 7382745150)) (node (node (lf 125905424130211) (lf 125357211287616) (lf 125905424130211) (lf 125905424130211)) (lf 106115691389089) (lf 14967038111) (lf 3457321))) (node (node (node (lf 647215) (lf 3424613) (lf 647215) (lf 647215)) (lf 11879686309) (lf 12175328513094859710530) (lf 15638241449)) (node (node (lf 711652314142883974) (lf 14630469637) (lf 711652314142883974) (lf 711652314142883974)) (lf 846777897163456660) (lf 51132995624981) (lf 7449976881)) (node (node (lf 6375858207) (lf 16644186232) (lf 6375858207) (lf 6375858207)) (lf 35738221977645) (lf 52233044189211) (lf 3482023)) (node (node (lf 6912598055) (lf 136353804124246) (lf 6912598055) (lf 6912598055)) (lf 9445602263833815416992) (lf 1153043565163184288) (lf 3506485))))) (node (node (node (node (node (lf 286727) (lf 3473719) (lf 286727) (lf 286727)) (node (lf 127005338427555) (lf 136354072559706) (lf 127005338427555) (lf 127005338427555)) (lf 6644342851) (lf 6778806339)) (node (node (lf 1302663) (lf 3408231) (lf 1302663) (lf 1302663)) (lf 8707709976289488486564) (lf 1053962173398221003) (lf 59930565173291)) (node (node (lf 18143619768341) (lf 15436128358) (lf 18143619768341) (lf 18143619768341)) (lf 4228276247) (lf 51132995510293) (lf 1657385143260282928)) (node (node (lf 10671579287) (lf 102264782405656) (lf 10671579287) (lf 10671579287)) (lf 68723570810925) (lf 12765570287955625001034) (lf 3211529))) (node (node (node (lf 73733) (lf 3522881) (lf 73733) (lf 73733)) (lf 89464347826477860678565896) (lf 15369543875) (lf 13134568226422339960868)) (node (node (lf 1543675923) (lf 3391859) (lf 1543675923) (lf 1543675923)) (lf 16040452267) (lf 14027432133) (lf 68726792478821)) (node (node (lf 7969822190145161576596) (lf 12482723847) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3825541145) (lf 52232641470535) (lf 140754200363224)) (node (node (lf 12953329821) (lf 125355600674856) (lf 12953329821) (lf 12953329821)) (lf 139100905971885) (lf 12839492372788973043740) (lf 3227925))) (node (node (node (lf 1630343) (lf 3178833) (lf 1630343) (lf 1630343)) (lf 1400875) (lf 15503843527) (lf 131407277777063)) (node (node (lf 46731190542357) (lf 3416479) (lf 46731190542357) (lf 46731190542357)) (lf 864788446912544912) (lf 14027448523) (lf 139104127590573)) (node (node (lf 2214830107) (lf 16643981319) (lf 2214830107) (lf 2214830107)) (lf 101716973658265) (lf 66526426882133) (lf 208915598639164)) (node (node (lf 1351717) (lf 116560715481146) (lf 1351717) (lf 1351717)) (lf 106115691405487) (lf 1826911) (lf 3178789))) (node (node (node (lf 1679505) (lf 3277149) (lf 1679505) (lf 1679505)) (lf 3020251173) (lf 1044953874766020804) (lf 7047258153)) (node (node (lf 1237015) (lf 11275378728) (lf 1237015) (lf 1237015)) (lf 11363464596172608782356) (lf 6107603027) (lf 7449960527)) (node (node (lf 14832607389) (lf 14362001425) (lf 14832607389) (lf 14832607389)) (lf 11584834533905444192282) (lf 14564368537) (lf 17249018049)) (node (node (lf 125906229469349) (lf 117661971955796) (lf 125906229469349) (lf 125906229469349)) (lf 141300197728441) (lf 17248805073) (lf 3260715)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391803) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1384489) (lf 136354743648356) (lf 1384489) (lf 1384489)) (lf 13356277955) (lf 6913024035)) (node (node (lf 1695903) (lf 3359083) (lf 1695903) (lf 1695903)) (lf 7449485359) (lf 6241755211) (lf 13355938164705535475754)) (node (node (lf 48930482233367) (lf 16644087928) (lf 48930482233367) (lf 48930482233367)) (lf 1396149973103820822) (lf 12544200348022960848916) (lf 811059)) (node (node (lf 8191210140627843104918) (lf 119856968712216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187765) (lf 14967087323) (lf 3244301))) (node (node (node (lf 1122437) (lf 3227973) (lf 1122437) (lf 1122437)) (lf 101716705222823) (lf 15369609413) (lf 129757943210148)) (node (node (lf 5570224147) (lf 3252619) (lf 5570224147) (lf 5570224147)) (lf 8781505959783715651750) (lf 15906611405) (lf 7315693645)) (node (node (lf 1269787) (lf 14227767303) (lf 1269787) (lf 1269787)) (lf 35737953542169) (lf 12617996333166656897046) (lf 1153058409375531192)) (node (node (lf 2885984291) (lf 138549740404776) (lf 2885984291) (lf 2885984291)) (lf 4362592315) (lf 16980353243) (lf 3375385))) (node (node (node (lf 11342651529) (lf 3391829) (lf 11342651529) (lf 11342651529)) (lf 10994520702001000833058) (lf 8486466157489704943750) (lf 1071984270166769830)) (node (node (lf 99516071190675) (lf 3539325) (lf 99516071190675) (lf 99516071190675)) (lf 3557187619) (lf 16040714443) (lf 1135037413930401964)) (node (node (lf 2214830101) (lf 10200743953) (lf 2214830101) (lf 2214830101)) (lf 136902151184553) (lf 14564384981) (lf 16980484285)) (node (node (lf 29140078370853) (lf 126456320278586) (lf 29140078370853) (lf 29140078370853)) (lf 105015844126878) (lf 6376054863) (lf 3162407))) (node (node (node (lf 918828892453732484) (lf 3277151) (lf 918828892453732484) (lf 918828892453732484)) (lf 4094042157) (lf 1044953874766020744) (lf 15638257893)) (node (node (lf 5838675991) (lf 12483338298) (lf 5838675991) (lf 5838675991)) (lf 103916265447589) (lf 5839151171) (lf 131407411994831)) (node (node (lf 4228128799) (lf 15301640209) (lf 4228128799) (lf 4228128799)) (lf 35738222026797) (lf 2040025) (lf 3195139)) (node (node (lf 1368103) (lf 128657088397396) (lf 1368103) (lf 1368103)) (lf 141300197695649) (lf 14832836769) (lf 3211569)))) (node (node (node (node (lf 1204359) (lf 3195197) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 138553901154406) (lf 57727112241189) (lf 57727112241189)) (lf 1613893) (lf 1876069)) (node (node (lf 139273) (lf 3285391) (lf 139273) (lf 139273)) (lf 7449468967) (lf 7315529805) (lf 131407546245291)) (node (node (lf 84628054252196339615170568) (lf 1105937) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1515577) (lf 990910679573102740) (lf 66527500640313)) (node (node (lf 10625473221738958618640) (lf 136349643374616) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 103916399665325) (lf 51133398294605) (lf 3162383))) (node (node (node (lf 1105927) (lf 3211591) (lf 1105927) (lf 1105927)) (lf 128105521160359) (lf 1630279) (lf 1892455)) (node (node (lf 10403094675) (lf 3449251) (lf 10403094675) (lf 10403094675)) (lf 4362477615) (lf 5436465223) (lf 68726792429645)) (node (node (lf 10404368998033204142098) (lf 14630469639) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279119897) (lf 122609976533143) (lf 1925339)) (node (node (lf 3422871587) (lf 117659824472116) (lf 3422871587) (lf 3422871587)) (lf 532543) (lf 14832804045) (lf 3162395))) (node (node (node (lf 630801) (lf 3408215) (lf 630801) (lf 630801)) (lf 129204361732267) (lf 15638077639) (lf 1908841)) (node (node (lf 117110136283283) (lf 1089543) (lf 117110136283283) (lf 117110136283283)) (lf 417811) (lf 8781650092566125297862) (lf 909419)) (node (node (lf 6241624093) (lf 12080021521) (lf 6241624093) (lf 6241624093)) (lf 1116994424494424216) (lf 1777879) (lf 901182)) (node (node (lf 88253503491431971867082756) (lf 116561118134336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 11806208975238779568160) (lf 14967070927) (lf 3375401))) (node (node (node (lf 647175) (lf 3228003) (lf 647175) (lf 647175)) (lf 7315365933) (lf 58829979639883) (lf 15638257833)) (node (node (lf 87421443301523) (lf 14228168788) (lf 87421443301523) (lf 87421443301523)) (lf 103366442524820) (lf 1744981) (lf 131407344681134)) (node (node (lf 6375596059) (lf 15704342545) (lf 6375596059) (lf 6375596059)) (lf 68723570860085) (lf 1794139) (lf 3350935)) (node (node (lf 56628003282983) (lf 125358687682646) (lf 56628003282983) (lf 56628003282983)) (lf 9445602264933595545760) (lf 1153043565163249872) (lf 3391797)))) (node (node (node (node (lf 1597587) (lf 3375425) (lf 1597587) (lf 1597587)) (lf 89462576903014139050622984) (lf 11953868503918561476612) (lf 13134568226422340206660)) (node (node (lf 1187977) (lf 3457393) (lf 1187977) (lf 1187977)) (lf 11879702695) (lf 14027432139) (lf 7315742821)) (node (node (lf 101715094462613) (lf 11274616839) (lf 101715094462613) (lf 101715094462613)) (lf 8120639541) (lf 990910679573102740) (lf 1693419987324829752)) (node (node (lf 10805829785) (lf 105564391079976) (lf 10805829785) (lf 10805829785)) (lf 106115557138589) (lf 68725718605853) (lf 3293455))) (node (node (node (lf 581639) (lf 3195211) (lf 581639) (lf 581639)) (lf 8560081976655523119240) (lf 12027736546106338197510) (lf 13208364209916567371814)) (node (node (lf 29138736029715) (lf 3187075) (lf 29138736029715) (lf 29138736029715)) (lf 91880723694654925561987088) (lf 7449731147) (lf 130307900350637)) (node (node (lf 120407060603027) (lf 15435874311) (lf 120407060603027) (lf 120407060603027)) (lf 66524279021593) (lf 118761685827734) (lf 2072701)) (node (node (lf 11208532131) (lf 128654940913716) (lf 11208532131) (lf 11208532131)) (lf 4228341807) (lf 16980353181) (lf 3178785))) (node (node (node (lf 630829) (lf 3391835) (lf 630829) (lf 630829)) (lf 837765199746654370) (lf 14564237449) (lf 8121032807)) (node (node (lf 117110136348821) (lf 1187973) (lf 117110136348821) (lf 117110136348821)) (lf 33538661834789) (lf 14027448525) (lf 909359)) (node (node (lf 10805813397) (lf 12885426193) (lf 10805813397) (lf 10805813397)) (lf 34638576115739) (lf 14564384921) (lf 7382745150)) (node (node (lf 99517413499043) (lf 126456722931776) (lf 99517413499043) (lf 99517413499043)) (lf 141300197744825) (lf 1004422578034032798) (lf 3522857))) (node (node (node (lf 9961593105864873607174) (lf 3457381) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906250925) (lf 129206375243971) (lf 16712016041)) (node (node (lf 963853893275631750) (lf 14630821978) (lf 963853893275631750) (lf 963853893275631750)) (lf 4228325427) (lf 46734814781461) (lf 7449944113)) (node (node (lf 10805829787) (lf 16912449553) (lf 10805829787) (lf 10805829787)) (lf 35738221977629) (lf 51133398278219) (lf 3514795)) (node (node (lf 88859811084653856798556166) (lf 138552827412566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1597507) (lf 1153043564894748832) (lf 3522869))))) (node (node (node (node (node (lf 286739) (lf 3506487) (lf 286739) (lf 286739)) (node (lf 783718705347707014) (lf 138553095848026) (lf 783718705347707014) (lf 783718705347707014)) (lf 5033746499) (lf 6778806307)) (node (node (lf 1433735) (lf 3424615) (lf 1433735) (lf 1433735)) (lf 1433647) (lf 1679437) (lf 61030076801099)) (node (node (lf 13745439023113) (lf 15704342533) (lf 13745439023113) (lf 13745439023113)) (lf 3422871575) (lf 12544200349672429731908) (lf 1657385142991847472)) (node (node (lf 12819095703) (lf 105563317338136) (lf 12819095703) (lf 12819095703)) (lf 68723570810909) (lf 12765570287955625000986) (lf 3227913))) (node (node (node (lf 172037) (lf 3547567) (lf 172037) (lf 172037)) (lf 97318121824421) (lf 117111747289283) (lf 130307766132901)) (node (node (lf 1812111379) (lf 3424627) (lf 1812111379) (lf 1812111379)) (lf 12819226791) (lf 15906513101) (lf 59930565189677)) (node (node (lf 7969822186296669536392) (lf 12483354682) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8120639529) (lf 52232641470487) (lf 140754200363192)) (node (node (lf 12953329817) (lf 126455112319016) (lf 12953329817) (lf 12953329817)) (lf 139100905971869) (lf 12839492372788972978204) (lf 3277077))) (node (node (node (lf 1122313) (lf 3211601) (lf 1122313) (lf 1122313)) (lf 58827831877675) (lf 15503909063) (lf 131407143297191)) (node (node (lf 46732801155093) (lf 3441021) (lf 46732801155093) (lf 46732801155093)) (lf 864788446778294416) (lf 14966989007) (lf 1135037413930598604)) (node (node (lf 1946378261) (lf 16644104312) (lf 1946378261) (lf 1946378261)) (lf 136901614280873) (lf 48934106603545) (lf 1711436585126035516)) (node (node (lf 29139809902627) (lf 117660227125306) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405471) (lf 6376087639) (lf 3195173))) (node (node (node (lf 1417373) (lf 3342685) (lf 1417373) (lf 1417373)) (lf 4094009387) (lf 972891882010476680) (lf 66527500738601)) (node (node (lf 1677910035) (lf 12080021509) (lf 1677910035) (lf 1677910035)) (lf 11363446580124630417428) (lf 5704933443) (lf 7449960495)) (node (node (lf 1302559) (lf 14362484822) (lf 1302559) (lf 1302559)) (lf 855787295844155546) (lf 16711885013) (lf 141304157634752)) (node (node (lf 125906229502117) (lf 119860995244116) (lf 125906229502117) (lf 125906229502117)) (lf 106115557105825) (lf 14966988961) (lf 3309867)))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 138553766936676) (lf 26940786663461) (lf 26940786663461)) (lf 13624713411) (lf 7181459523)) (node (node (lf 1695919) (lf 3391851) (lf 1695919) (lf 1695919)) (lf 4228243499) (lf 7315497035) (lf 13355938164705535279146)) (node (node (lf 48932092846103) (lf 16912449541) (lf 48932092846103) (lf 48932092846103)) (lf 1396146674166186006) (lf 12544200349672429617172) (lf 679987)) (node (node (lf 1318945) (lf 125354526933016) (lf 1318945) (lf 1318945)) (lf 106115557187757) (lf 14967070923) (lf 3260685))) (node (node (node (lf 1220741) (lf 3260741) (lf 1220741) (lf 1220741)) (lf 97318121824393) (lf 15369674949) (lf 127558718357668)) (node (node (lf 5570256915) (lf 3375481) (lf 5570256915) (lf 5570256915)) (lf 1450033) (lf 8707854109071898132676) (lf 7315693613)) (node (node (lf 50031738724379) (lf 14228185172) (lf 50031738724379) (lf 50031738724379)) (lf 66524816023605) (lf 12617969311018801217558) (lf 2072811)) (node (node (lf 3422855203) (lf 102266661453876) (lf 3422855203) (lf 3422855203)) (lf 4362592315) (lf 14832853149) (lf 3408153))) (node (node (node (lf 6198790635083801870468) (lf 3424597) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10994736874783114616866) (lf 14027382981) (lf 127558852591782)) (node (node (lf 117108257235091) (lf 3383707) (lf 117108257235091) (lf 117108257235091)) (lf 3557187603) (lf 14966972615) (lf 1135037413527748780)) (node (node (lf 6241394717) (lf 10201735192) (lf 6241394717) (lf 6241394717)) (lf 136902151184537) (lf 14564384981) (lf 1153060608667254972)) (node (node (lf 55528357437477) (lf 128655343566906) (lf 55528357437477) (lf 55528357437477)) (lf 1581121) (lf 6376054815) (lf 3211559))) (node (node (node (lf 253969) (lf 3318163) (lf 253969) (lf 253969)) (lf 7315267629) (lf 1044953874766004360) (lf 128108608659625)) (node (node (lf 5838659603) (lf 12885426181) (lf 5838659603) (lf 5838659603)) (lf 101716973625493) (lf 5839151123) (lf 131407411994799)) (node (node (lf 6375612447) (lf 15302008932) (lf 6375612447) (lf 6375612447)) (lf 68723839311931) (lf 1777817) (lf 3219847)) (node (node (lf 2751782947) (lf 136353669906516) (lf 2751782947) (lf 2751782947)) (lf 141300197630113) (lf 17248788689) (lf 3244337)))) (node (node (node (node (lf 1335431) (lf 3277117) (lf 1335431) (lf 1335431)) (node (lf 31339370061863) (lf 136355146301546) (lf 31339370061863) (lf 31339370061863)) (lf 55530505150531) (lf 57731139264549)) (node (node (lf 270353) (lf 3375473) (lf 270353) (lf 270353)) (lf 7449600047) (lf 6241755205) (lf 131407411765419)) (node (node (lf 84628054252200188107210760) (lf 1187975) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 4362543157) (lf 120960776315028) (lf 206716307046488)) (node (node (lf 10625612834976808796176) (lf 138548666662936) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 103916399665309) (lf 68725718605909) (lf 3211535))) (node (node (node (lf 73735) (lf 3227975) (lf 73735) (lf 73735)) (lf 128104984289417) (lf 56630687883331) (lf 61029808365607)) (node (node (lf 10403111059) (lf 3473785) (lf 10403111059) (lf 10403111059)) (lf 3288703017) (lf 6376005711) (lf 68726792429613)) (node (node (lf 10404369013426501156891) (lf 14630838362) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 35737953443865) (lf 122060287959238) (lf 1925307)) (node (node (lf 6644097059) (lf 119858847760436) (lf 6644097059) (lf 6644097059)) (lf 4362592303) (lf 16980353237) (lf 3195163))) (node (node (node (lf 237573) (lf 3424599) (lf 237573) (lf 237573)) (lf 129204227498147) (lf 14564253833) (lf 7047274597)) (node (node (lf 99516339658901) (lf 139269) (lf 99516339658901) (lf 99516339658901)) (lf 3959840803) (lf 1712209) (lf 909415)) (node (node (lf 10805813403) (lf 12080783412) (lf 10805813403) (lf 10805813403)) (lf 1116998273120665752) (lf 16711885015) (lf 770110)) (node (node (lf 88255274378863047984037892) (lf 117660629778496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 11806208975238511067168) (lf 14967070879) (lf 3408169))) (node (node (node (lf 385055) (lf 3375461) (lf 385055) (lf 385055)) (lf 97318390292645) (lf 58829979607107) (lf 16712016101)) (node (node (lf 118207768879251) (lf 14362001413) (lf 118207768879251) (lf 118207768879251)) (lf 101167217803412) (lf 48933972369477) (lf 7449976937)) (node (node (lf 4228112407) (lf 15704662122) (lf 4228112407) (lf 4228112407)) (lf 68723570860077) (lf 52233044189267) (lf 3416479)) (node (node (lf 6912548903) (lf 126458199326806) (lf 6912548903) (lf 6912548903)) (lf 9445602264933595480224) (lf 999920078052524192) (lf 3424565)))) (node (node (node (node (lf 1597603) (lf 3408193) (lf 1597603) (lf 1597603)) (lf 89464347826477860678582308) (lf 11953940561512599404548) (lf 13134568226422340206628)) (node (node (lf 1319057) (lf 3482023) (lf 1319057) (lf 1319057)) (lf 12819243183) (lf 13758980293) (lf 8389501035)) (node (node (lf 101715094462601) (lf 11275395112) (lf 101715094462601) (lf 101715094462601)) (lf 4362543145) (lf 1761367) (lf 1693419987324829752)) (node (node (lf 12953329823) (lf 116559507521576) (lf 12953329823) (lf 12953329823)) (lf 139101174472885) (lf 68725718556749) (lf 3326223))) (node (node (node (lf 1122439) (lf 3244363) (lf 1122439) (lf 1122439)) (lf 8560118005452542083208) (lf 14430036163) (lf 13208337187768711561254)) (node (node (lf 46731190509587) (lf 3219847) (lf 46731190509587) (lf 46731190509587)) (lf 106114751783081) (lf 6375989319) (lf 139104127639757)) (node (node (lf 120407194820755) (lf 15436144742) (lf 120407194820755) (lf 120407194820755)) (lf 106115288703145) (lf 999917878962077846) (lf 68726792364093)) (node (node (lf 11476967587) (lf 136351522422836) (lf 11476967587) (lf 11476967587)) (lf 4228341791) (lf 139103053717709) (lf 3211553))) (node (node (node (lf 9887797121271134814212) (lf 3440987) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1053937981860438178) (lf 15637979273) (lf 7047274537)) (node (node (lf 6641530511650192507012) (lf 10200743941) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 29140480991253) (lf 1712335) (lf 7449960551)) (node (node (lf 12684894365) (lf 12886089792) (lf 12684894365) (lf 12684894365)) (lf 11584834534455804051498) (lf 136903762043033) (lf 17249050873)) (node (node (lf 125906229436579) (lf 128655746220096) (lf 125906229436579) (lf 125906229436579)) (lf 141300197744801) (lf 14967087313) (lf 3162411))) (node (node (node (lf 1302673) (lf 3506533) (lf 1302673) (lf 1302673)) (lf 12684992677) (lf 129207314784459) (lf 1117020816129425576)) (node (node (lf 963857191877664902) (lf 15301640197) (lf 963857191877664902) (lf 963857191877664902)) (lf 4228325415) (lf 51133264076869) (lf 1657385143260479568)) (node (node (lf 10805829783) (lf 16912621692) (lf 10805829783) (lf 10805829783)) (lf 68723839311925) (lf 51133398278171) (lf 3547567)) (node (node (lf 96218610196643) (lf 125358956118106) (lf 96218610196643) (lf 96218610196643)) (lf 4765294659) (lf 1153042465383121056) (lf 3359031))))) (node (node (node (node (node (lf 548883) (lf 3522871) (lf 548883) (lf 548883)) (node (lf 1035920284480454790) (lf 126459138850916) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 5570617411) (lf 7181492323)) (node (node (lf 1695879) (lf 3457383) (lf 1695879) (lf 1695879)) (lf 3288719399) (lf 5436448843) (lf 61030076801067)) (node (node (lf 48929945346069) (lf 15704563818) (lf 48929945346069) (lf 48929945346069)) (lf 4228177943) (lf 12544200349672429731860) (lf 1657384043480219696)) (node (node (lf 14966579351) (lf 116558433779736) (lf 14966579351) (lf 14966579351)) (lf 95507501207548606221221916) (lf 12765561280206010400794) (lf 3178765))) (node (node (node (lf 303109) (lf 3178821) (lf 303109) (lf 303109)) (lf 101716168335525) (lf 125908377182403) (lf 128108474179749)) (node (node (lf 3422724115) (lf 3473779) (lf 3422724115) (lf 3422724115)) (lf 16040452263) (lf 14832738501) (lf 68726792478797)) (node (node (lf 7969822190145161576584) (lf 12885426183) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8120639513) (lf 52232641372183) (lf 140754200232120)) (node (node (lf 7084274890716363292816) (lf 128654135607336) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9298023808194401632412) (lf 14832853205) (lf 3227927))) (node (node (node (lf 9739988966106397196292) (lf 3342673) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 58827831894059) (lf 127008023044291) (lf 130857454854342)) (node (node (lf 46732801187861) (lf 3473789) (lf 46732801187861) (lf 46732801187861)) (lf 434227) (lf 16040730831) (lf 1135037413930598572)) (node (node (lf 4093878299) (lf 16912449543) (lf 4093878299) (lf 4093878299)) (lf 136901614280857) (lf 66526426882073) (lf 17249050845)) (node (node (lf 55528088969251) (lf 119859250413626) (lf 55528088969251) (lf 55528088969251)) (lf 105565935583406) (lf 6376087631) (lf 3227941))) (node (node (node (lf 1679517) (lf 3162463) (lf 1679517) (lf 1679517)) (lf 7315234859) (lf 1044949476048404616) (lf 8121032745)) (node (node (lf 2080579607) (lf 12080685108) (lf 2080579607) (lf 2080579607)) (lf 11363464594523139899412) (lf 5704933395) (lf 7449927759)) (node (node (lf 2214846491) (lf 14630469649) (lf 2214846491) (lf 2214846491)) (lf 1548349) (lf 14564368537) (lf 3162371)) (node (node (lf 8412490009117514285188) (lf 125358553464916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 141300197728433) (lf 17248805025) (lf 3522863)))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 1335429) (lf 1335429)) (node (lf 31338833174565) (lf 128658296356966) (lf 31338833174565) (lf 31338833174565)) (lf 13624729795) (lf 7181459491)) (node (node (lf 927837191354318982) (lf 3441003) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449468971) (lf 5436448837) (lf 13355929156955920744490)) (node (node (lf 84626873552489231146975240) (lf 16912523388) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1396149973103722518) (lf 121510330671253) (lf 203416228479026)) (node (node (lf 35736342749209) (lf 126454038577176) (lf 35736342749209) (lf 35736342749209)) (lf 106115557187741) (lf 999920078253801626) (lf 3293453))) (node (node (node (lf 1351813) (lf 3342661) (lf 1351813) (lf 1351813)) (lf 128104984289447) (lf 125908377247941) (lf 129757741613220)) (node (node (lf 82814444134824463330082835) (lf 3408249) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416622121) (lf 1695823) (lf 8389501005)) (node (node (lf 50031738707987) (lf 14362001415) (lf 50031738707987) (lf 50031738707987)) (lf 31339638497305) (lf 12617996333166656798742) (lf 2072795)) (node (node (lf 6644080675) (lf 105565196386356) (lf 6644080675) (lf 6644080675)) (lf 4362592303) (lf 121510733455565) (lf 3424537))) (node (node (node (lf 237585) (lf 3490133) (lf 237585) (lf 237585)) (lf 10994736881380184383522) (lf 14564253893) (lf 1071984270166769830)) (node (node (lf 99516339626131) (lf 57349) (lf 99516339626131) (lf 99516339626131)) (lf 483379) (lf 16040714439) (lf 1957999)) (node (node (lf 4093878293) (lf 11274616849) (lf 4093878293) (lf 4093878293)) (lf 136901614182553) (lf 136903762043093) (lf 7449862207)) (node (node (lf 55528894308389) (lf 136351925076026) (lf 55528894308389) (lf 55528894308389)) (lf 35738356260913) (lf 12913148743045081579550) (lf 3227943))) (node (node (node (lf 385041) (lf 3342687) (lf 385041) (lf 385041)) (lf 4094009381) (lf 1663051) (lf 16712016103)) (node (node (lf 5838725143) (lf 12885991488) (lf 5838725143) (lf 5838725143)) (lf 103915996881045) (lf 6107586627) (lf 131407344877774)) (node (node (lf 2080595991) (lf 15435874321) (lf 2080595991) (lf 2080595991)) (lf 33539064504365) (lf 16711884953) (lf 3227907)) (node (node (lf 56627600613411) (lf 138552693194836) (lf 56627600613411) (lf 56627600613411)) (lf 7121298999747529801888) (lf 14832771233) (lf 3309873)))) (node (node (node (node (lf 1597575) (lf 3309885) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 138554169589866) (lf 26940786663433) (lf 26940786663433)) (lf 55531042021443) (lf 59930162520101)) (node (node (lf 401425) (lf 3408241) (lf 401425) (lf 401425)) (lf 91277957943850287122169894) (lf 7315497029) (lf 1071986469458493610)) (node (node (lf 84628054252200188107194376) (lf 10200743943) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 3825639465) (lf 118761551593620) (lf 206716307046456)) (node (node (lf 10805829789) (lf 98967321215016) (lf 10805829789) (lf 10805829789)) (lf 139100906021045) (lf 51133398294557) (lf 3244303))) (node (node (node (lf 188423) (lf 3342663) (lf 188423) (lf 188423)) (lf 6789194545579406164104) (lf 56630687948871) (lf 56631493189671)) (node (node (lf 84672462880915) (lf 3506553) (lf 84672462880915) (lf 84672462880915)) (lf 4362477613) (lf 7449747535) (lf 139104127639781)) (node (node (lf 87421711769747) (lf 15301640199) (lf 87421711769747) (lf 87421711769747)) (lf 66524816023593) (lf 999917878962077846) (lf 1794235)) (node (node (lf 6644129827) (lf 125356405981236) (lf 6644129827) (lf 6644129827)) (lf 4362592287) (lf 14832803997) (lf 3244315))) (node (node (node (lf 630789) (lf 3490135) (lf 630789) (lf 630789)) (lf 129204361715875) (lf 15638077637) (lf 66527500755045)) (node (node (lf 117108525703317) (lf 1187845) (lf 117108525703317) (lf 117108525703317)) (lf 3959840787) (lf 1513254010252525584) (lf 7449927759)) (node (node (lf 10537361557) (lf 12482723857) (lf 10537361557) (lf 10537361557)) (lf 1531963) (lf 14564384921) (lf 7382745150)) (node (node (lf 99517145063587) (lf 119859653066816) (lf 99517145063587) (lf 99517145063587)) (lf 11806208974138999439392) (lf 14967038159) (lf 3424553))) (node (node (node (lf 647199) (lf 3391845) (lf 647199) (lf 647199)) (lf 11611234469) (lf 12175256455500821782594) (lf 136904835899561)) (node (node (lf 118208171548823) (lf 14362386518) (lf 118208171548823) (lf 118208171548823)) (lf 103366241058964) (lf 51132995625029) (lf 7449976913)) (node (node (lf 6375596055) (lf 16643981329) (lf 6375596055) (lf 6375596055)) (lf 68723570860061) (lf 52233044189259) (lf 3449251)) (node (node (lf 6912532515) (lf 128657222615126) (lf 6912532515) (lf 6912532515)) (lf 9445602264933327044768) (lf 1153043565163249824) (lf 3473717)))) (node (node (node (node (lf 873787397950718084) (lf 3440961) (lf 873787397950718084) (lf 873787397950718084)) (lf 89464347826474012186542088) (lf 13758931139) (lf 13134550210374361710628)) (node (node (lf 1450129) (lf 3539313) (lf 1450129) (lf 1450129)) (lf 11745452199) (lf 14832738507) (lf 7315742797)) (node (node (lf 119307280490633) (lf 12080021511) (lf 119307280490633) (lf 119307280490633)) (lf 4362543129) (lf 52232775721031) (lf 141303956185273)) (node (node (lf 106113677893785) (lf 117659019165736) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472877) (lf 68725718556701) (lf 3490067))) (node (node (node (lf 1237127) (lf 3293515) (lf 1237127) (lf 1237127)) (lf 8560118009301034123400) (lf 15503777987) (lf 13208364209916567142438)) (node (node (lf 46732801122323) (lf 3375485) (lf 46732801122323) (lf 46732801122323)) (lf 106114751766697) (lf 7449731143) (lf 139104127639725)) (node (node (lf 837756402579759250) (lf 15704342535) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288703129) (lf 122060220711062) (lf 208915598770268)) (node (node (lf 11476983971) (lf 138550545711156) (lf 11476983971) (lf 11476983971)) (lf 516143) (lf 139103053717661) (lf 3277089))) (node (node (node (lf 1286289) (lf 3178845) (lf 1286289) (lf 1286289)) (lf 1053944578930204834) (lf 15638077577) (lf 66527500754985)) (node (node (lf 7822122132367603810436) (lf 10201636888) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 33538661720085) (lf 1712333) (lf 61030076833871)) (node (node (lf 12684861589) (lf 14227767313) (lf 12684861589) (lf 12684861589)) (lf 11584834534455804051482) (lf 1777877) (lf 141304224751809)) (node (node (lf 99517413531813) (lf 136352327729216) (lf 99517413531813) (lf 99517413531813)) (lf 106115557171377) (lf 17248805085) (lf 3195179))) (node (node (node (lf 1433745) (lf 3539301) (lf 1433745) (lf 1433745)) (lf 15906218149) (lf 981897982156300482) (lf 1925227)) (node (node (lf 963857191810515078) (lf 15301910628) (lf 963857191810515078) (lf 963857191810515078)) (lf 4228325399) (lf 51133264076821) (lf 1657385143260479536)) (node (node (lf 12819112095) (lf 92369177608216) (lf 12819112095) (lf 12819112095)) (lf 68723839311917) (lf 52232909905995) (lf 3383707)) (node (node (lf 127004935774371) (lf 126458467762266) (lf 127004935774371) (lf 127004935774371)) (lf 5033730115) (lf 6913040483) (lf 3408183))))))
set_option maxRecDepth 524288 in
private def p2474026 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd3c47688e1058e0b943f987750faa2c9c3914b1592122b7447287630eba23b448683b316292d461d983d0969b170c46a4adf9166215256ecadd11da2b7c5a980550ae223725a5ca550a512c7e466885095bf2da456ecadd07662ab256ec05511ba0d1c564c56f0e512a2e1a3872691ab0ecc3aa486794f221d242fc85f12010156075805490bf2a7447e4813917a204a086c55f0a29015602a8a8b12120ccc086821b804e00941638ac880af12d45ac405591ca015c011802515162424193810d11ea038c073885f11da2d4408b818d00aa235438c88af116a1dd43bc884b0fb2086c3a98755098206543dd876910ce173c57a8adc8437009c01183a9060e0ee4474838b07ea0fcc156833d04352b6e1d98aaa90bf0c9c38c88af0eea212c456877f0ffa23d41d98adf15b61c344788af5163d015e47a805710bd2cfe1c582f090bf008c0128a8b12120c9c0868719116e1dec3d8811701ce038c02a88d5032a1eec3b4879310be2bce3a8855315c1217e46a88cf16b9015e545890901ce23d408680e315e60c9c02b805511aa00a401288cf0e3222bc3ba884b07661d543a984c10db601ec3c98adb0ed223c442f850d15ea169258fc8d5119e0ecc3a98755061213042e782930f3b21bc3b9c07b0ee61e72579c73b079a1d92545c0eb15152b661b9835e951723d4545855906261ca433d832311c12a2e47a855915b223d408680e3004e009459f88ed16a623941638a8b060e0b943f987750faa2c7a545cb5311ca0b1c5798a8b11e21fe43bd884f16952cfe56c83b3167d2b665b483b315b12cee16382e495b323d42ac88f501c62cea086c0eb0a820434484854911e2038c47a8a7f169a111436a89008fb71df43ed410d91ea04342a08b7711da1d8c5a988e5058e2b641838b550faa1dd43f98a8a95b3038c56c47d791661f5a5bdc67b0e512dde47a80e307662dda5bccb730e852dde2a08b3a953b00a40138a9c96eb10b43144b73945e1fd25b8c6d516df17fc31c4b6d962e23c25b5c5ff0daa195431d4b698ec623b25b3cb470fa92d96374875296c711143234b618daa1d425afc2a5011d2d7636c86db00f52d6e5a7881c96b312dc3a84b578dce1d425aac541163f1c8c01380230ca619ec58f4b5386821c9a5a8c7b10ef622dc38c4b4f91861fca5a6cb010a712d2e57a88f91693174429c4a8b804e0094545872695b3150456c4b47918621da5a2c117168722dc5a0c8710f612cfe3918aad8cde2ab259ec42d0c592cee55587551202170c59cc4450a792cde36e8640966b10a42884b338ffa233440d4b318eee22c23d9c8bb0f652cbe45888b3103d2cb63aa84c10ea52cae03d81330f2a2ca645e87b4964f194c01380230572088a592c6a90caa29da591c3a90ea92c8636c87508437086c47042ef85de18ba58fc21f11c12c762e28754962b009c012837d05d21fcc58a87f496371e5403d8b198db61d4a58bc029004a2c4258ac7750eee2074462875307a21be43a04b13916a298c31d4b1189c21422587c36d0e852c363bc87d896171c3c3f888cd11412c262128510960f1b0c0354b058ce20a661a5872484eb0d041c583ef06ca0bc439a827505322c0e0de825c9603170c3a84aff8e862bf64578afb9186230257cc55515ef1d8c3914af5805200945404af395ae29ca578c3410e492bbe37a873e95db290c3f84aeb86962ba633d8ab495cf1b5443b863b15cb1dd44414ae38cf62aca570c5c30a712a6e54d87d895bf00a401288af0eea212c2848add91e22b6e2a58ad98a722b5e2e1875495ab1b3c3244ad38c922b463678752959f19ec3924acd8efa1fea562cac510952b2e2e1875a95930b94563c7f3158b1dd4561c8af0e312b061cf806a957f22bc46187f305c92af63bd884e95771d7c3934ab990e21fe255bc8c310952ad62ac872895670d1439447f790f61fda558c607155f1b7431c4aad92022aae36a87529553108c00f4aa78d5223f2552c639154729e44564aa18e0a2a7e45888b311312a762ff861e9537227445a4a9985221d4a3e7c8ab0f9d2a5e1498752952b0d74404c77f101112be03d84af011d2a4e29484bf0ea12a461648a8f804e00941724a8d888a29fa545c34105ca2392544c6690e452a1e2b28722950b11143264835915620d2541c6070e1d2a06271850894ff153429d4a6994d21fca53ec4450cde19323f1c8930fc529ee164837305c129e6466888094ef17fc30e4a758d5e1ac402e4a738a9e14e2538c8391176209a536c4cf14d929be300869b0d15222e466888a94db0aa40474a6b90ee29a646188ae94cf0c2431d8a659006298e44e888694c307dc0fc8a35946a002a52fc0b90a0d297605c82e490f71de443d4a5b81d60c2a52cc1f50611295652a885094af1dd43f982e294ab1dfc4244a49801607445244a538f2a294602e876d8eda1e22527c6d10c7529363b480bf0ecf1d9c0054a4b8016292602e876711761e1a523c309148b22b4521c8cd0ff92906330861c947f1e4c45d88428d7b1afc35e806a947b0ee43a94a3b8d5228e61be8740946f111429a4a3580f61dac45e879494671e5403d4a318e7e28be3bb88c4945b196c38b4a2b8cc21c5a514c3210e31289e32d8714944b078c3164a238cb626e2510c65b13d1287e2168510943b0c6c19089ae9437286c50586551421286e330865b140d) (ReplayFast.packedGroup 6 0x313e2d3805e989b181c36e8bca9897231461bcbff0615201e4128806983b0ee41854c15818a1432458c553182e22c451b8970916322c4298897d1812017c60b85910a6a305445788c3118230d460dc73312e9305636a8433013e026c46d89150e2e0c4c1928327063625444a6895501ea10f400f81d7046e09040f586790c7e25b444186a9180b230c62548b1982e14e23a3c313064e2fba298c5ab00bd0d6e623897080bf305c050809d00be018c1ad85310b821d1c2fd45318b6a14c2442c1cf05c9215633787288a6330544b6835b12d2305c050809d0b2225f42fd8c3706261aa439f88c51166221429889790ec6313c602895d12ca14d4394843316e225c43388951066a0ca44a68c1b12a914c661b8531183a2592298cc1512da0d6c050809d186e19844be859112d21aa439f88c5116622c442a8313013613a438a8547129a049c09480e30a1e119421985c50a6130de60b80a106b602742fd8c1512d231346028c3712f130164b68c4f12ca19546024c4d982e02841ad809d0bf625a44be8c1512da16446268965189e30a44bc4c4f8ec625742e28755179e0eb44ba873512b1313660b835b12fa30544b68591186e25e429a86a908661cfc46288b3110a2dc46024c4983fe1922623c6d50c7130de60a896d12fa16446144c1586b6311c02f80630b8225f46268c170b22313c4bc8c49186e255460e8717115e230c4608c2b182a256261bcc170a7210b461b8516989f028404e85fb0ec629cc4ae8c4f12b2314c60acc351829314e07183b318a61d4c18986d50e5219a44b84c53918a22cc40083b3061e1d4c0f586cf0daa25c4628c6690c91313e07183ad161e231445988010ea61b3c36a89710cd2192439481eb06260c3a626c35b188e018c02f85c112d225942e28751188219ac36a89709897230439f4c498ca63102623c747188d3026050809b0ca6196c604846a988f0d6c622cc17014202742fd4c43913a226a620c42d0142026c2364c3f8b8a2f3a61ec75d0e4530ee094894c97b31c545e4cadd0a092ae6335862886b70d6c5de4aa583c6213e336862c9097213c55c82e286b70d6c5e447b58d361a123cbcbf106150d6e4b485c506b51a16300861c897f1e5c03d4405954a1c521adc96909d21504488809111ae16445ec8719115e22b446188cd1096230442d88a310a2160c2c287510eaa14a42958295097e05d420280a900f61e5445e87b50f1220ec1ad89610b6a25f439f8743028e29d21adcbd70a0a0514244813108f20d6c342870e97b30c9c5ec4c3987721d5261bc07d122a036406980f8986b1a7439f4c33903a0f4a60dc09d01360d1c2b48c1a986313a45f14c2f8d3218aa616c09d013615042a3894d01b20cfc0944c2b86e61d0a60bc5c3182d30a65158a318d5228c260bc7550772305c4ac4c2794f222fa612c743039e308e4658c21959a0b8260fc8cd1129307604e809b06260c6c1938955129a154460dc0d9025130665188716982f2f3c60ac73512e9304e3038638981f02e46074c11859a13c43874c0f8826145a606c1cf14ed302e2098464951715745454c09888a25c2603cb61180b25c4050809b18071114337855908d5300606282e495cb07d4387863b15ca228a5ffc8b310012ff6459888497f719bc3914bf996460fd2280c2e50a02187a5fbc549018a2b165628506973f15240628b9f0e352fd61d6875497e7152419c871897e3215c438880494ab14a452a850497df049c4a64b4b96962f5a5f6c3b3061d2fae0fa8be9857208825f3c43308c92f9658f88ac97c703ac2954be190921dfe075877f10a214aa5edcbdb05c52f7e15c86fe97bb13842824aed95da0c2a5edcb1f0fe12f662b6894c97af13842834b7d96fa18725eaca6b0c392f4e3698bd1875a1d4a5e7c6d30ea12f3646a895c90470c9c38c477d8efa208a5e5c1f50c752f262b58978978f28bc5dc4bc587660c22517ca2f10f12f0e332871497830eac1854bbf87660f4a5dec55312c92eee2ac896497731a8c3a04bb787660c2a5dac6010d36198430d476b917a1daa529ca5300f52ece219852c976303ac29647698ed21a3a5d7c2c706152eb636e8aac975703041714b11818a2c425d4c36907a52e9e33986468f0f1e1c02e4ba587521d4a3bbc7770e8528c651888b097471384062850697430ccc38c4769851e092a3b3c7690ecd2e7e45b8abd0a0d1dde4628777173b22c438c4b9b86fa1d0a5ccc0c505c52e5e30d8a3110f104b612282490b0a160c096812f08ea11c45254757875a1d5a41cc8bb10712e56206849d08612b061d08ac09727129425186289723068c2dd85f6971f19742228a10971b129c2184b8b8c5a23fa5c4c349034a049a5c3c39d05e52e1622186469703035c2db851a8fb3170c5c047798fb21de45c1c8b50e2d2e06367875096ff03642b181229677009c0128b3a96fb29ac38a4b778a862c5a5b6c3210e2d2da60fe823c96bb0fa41784b598d3218a25aac04b024d2c9e0f58650962b114428b4add956e22ba556c3b30ea51dee3bf88510a511dd6484877506261dec17f8aac8ef7015456488dc8eeb242458a805511ba2b744728b5511ea1dd42b887268eeb009c012834d069e23b447082c705ca1fcc3fc87750ef61f544278b270e4615042b48b6c96ab015446e855d0e4e015446e855d15ba23940138025069a)) (q (ReplayFast.packedGroup 6 0x3ec02589e703f2038c52ecac913da15b452e451f86ca1cd45818b3e84eb006405a836504bb1cd412e422f93ce07e4203851d045e27b449684070a3a1cc44f788f30d5209d44c380fd0a8e05f438a83ef115e0d9c230c8c311821d0213ac04b0ada069409483ef046b02c4652422f93ce038c49688f30ebe27bc3548ac9130e03ec07e8019016a05f413a83ef13620d9c1c682c706321d040f488c5047222cc0f58801061907e620386730cf627a40fc822f046a117e4f6851d0daa147c38a876119721aa44f741f98cf627b433989e9080e147449686d50ec227bc0fc86a9130e03f42a38327030e05f438a8c291972164422f84610be907e633d89ed0ce627a41e6895f11e2012c0d2856d192e07e438b440793c6101c4f484450ce62bcc6618ab50c9a191c4d889ed03d61b3c163831b0e2e22b446687fd061a038c580853e95e7278c20389e9088a2bcc2a9853a95e7278c6648acf13da2584496840713d219cc4f3844511e62bcc15e8ccd130e1cc419389ef0e2e22bc45a88c3113a230444d8ccb19692bce222867307e20fdc579838b071a05f407c80190aa607a429a82390bae08040474cc993c6101c4f484450ce6332429f8b0119971b3c3234cc999960af44f389e3080e27a43398445199227b46668987064e1c5c45a889d11361cc41568673088a27bc35485530dfe1c1c36784d50c9e08b42354ccd925a25842ad804b01ee11ac04784c50a69332e4f38961125a278c20389e915e6261c2228cc913da0c9c3988717115e230c46089ef0d52154c3a0836707de179c29a4cc98ce62ad2579c673088a156c025823f08d6080429d853501ee1314047440793c6101c579478986361c5c45a889d110e1b54663889b115e230c3f982c70ea60f041df8788998f07dc305863a998b2584479836707220e3c1c682e113de01ac0e1842b0e8232ee34c8630993f257c49587510ea6015c26b8179077e2202579c6d515e5304626f85f494eb32d465d4a3f8dba1d42440ca3f00f51e56252846483f31b542ff820b115e22d465c88c3113a1aac35688771136221c6498b7103d607e421982370386187c20983fd0836119441584d511561c143f682ba880f278c105892d12be23c4495896111e6038c44086130cf2330c4d882c7156a27b4203831b0e2e22bc45a88ad1186227446687f311361ff4185830d07820efc0f581f71822261c39889ef193e0ab43c4c6d50dfe1c14358805700f61e5445e87890f8a29d40ea80c105c9327e1f8823906ce070c1704c118cf203dc2ad804b01ea08fc11e82bd03b2023c00f8441193d101e33c8ab513da330c4d882c701c633144c383190e2e22bc45a88ad1186227446688a3110e1ff4185830d07820b1c4af88f112561b5439b873513ca27ac303863915062f3c60884bd080e2982662ccc3136219e42ad804b0e5227b452ec31b0e2e0b1c45788ad118623343f987fd061a07ac11f823d07da070c52e812899830d9c1f38cc09987078c59f4cbf930e0c9c38b88af116a230c44e88c111361cc44f786d5196b1aa437f8741055a0d9c1f8488193ce32d44f18881197d330617081c3047132fe4f68987064e1c5c45a889d110e1b545b88433197b1d442a985c30a6922064f3888119771cc44f7488193c6156c496896111e61aa44404cb98bfe22bc45a88c3113a21dc44d88870c3a1bfc31d81c3055a32de0f58236996b2ba44f148818daa17fc07b804b01ea1d442e185350866110421e8b71011e007c0fe88809967012c0d2856d024d32c64f689e30a82151c4c38caf80962e22650c59118692aa60ec8aa8912b328431c451f8bfe1b544f689e30a8e1d844c389ef00961aa44408b710a3e1d42440c8831102230c4668877112a187437f81c3055a08da656c6770e4932ae1b3839113de32a63548740994f1aa464e4c1f983e2202652c38b071e0382651c4e913c93286384852c993f108c2344c9d8dfe326e3a08afb112d32662158628992f0c4c18d89b107160fba363c6990e0d1b1636280690d8d325630e86230c06106a649c5ff0daa18ea648c66317bd323e16783b906bd323603380650d910f26221864c878f0f2404483c699170f04644c5cd0ea9321e1b2873505460972642ca6905c1320e2df85bd00d532062dc85bb00d531fe32b8717154618f263ec2f505e2057c06f4c7b939a0db44ee4c79859e0eac1844c7791461c3a533c1f50c0e299a63ac1d90c552d7e0208b5e98e700b4018851698e3153c28a4c6f8bfe18045074c6d91761e4a635c40d090131a62b28a0290cf18e4433861a98cf00b4018851898cb14c44be85e912f225b4458805f0b22169c4b0854314631984518871498c71aa439f4c6185920b822f4c5310bd1317e351873e98bb0ae43834be78142026c5f348798caa186a2f4c97d182e028404e85e90ad617ea2f4c8b118ba25c428e80a10136245404085910bd2317c4b685ff0d52195462b873f0866231423288b3082621e430d4c5f8cea11b423584230895317662e873300bd2136459884c980b1bf4602889698bb19bc2b5872312ea1d8c4ae8c1b8da62ab25ddc8b310f11ebe45987ae9163306c4588bbb12f1316e1d98c589837305c458897900be028404e85fb0ec625741d987530da6306a62cc2c717360c546254c578d522dc4613873e916322c44b24c558a9a28da629c5a712c1) (ReplayFast.packedGroup 6 0xc4c39a87888bcf258407d8653184604e458289ed160624b447983f107e60af415f866113ce20ac66189b1046a068c0ce806b011e10ac26f844308c6154c3d8413982720e3c4b088f3071a01ac07d8b031002308c1b383e307ce0e444f7876313da0fa464b85e713ce10ac1c589b1058e194c26f8cab104a1fec6608cc50c8a231423188b30a822e72655c8cb11721d0c38c87510b221504643c5c30be9179e33089ec82731d8c4f68c2310022c0c07d8653125a2584479866113ce20ac39a87310f12179c15e82bf0de6137422183c903fe08b46438467085604e23c4c349067a26c42f886f30116110c26887890f6117c619e89b1069202241538a850f61179e3b189ed01f619844f3882b18462c0c66183ef1362179c2f8819d034a28dc3d8c987125a03f43c9c9ed079a082c4af88f11256278c65880eb0e3222dc3a888710b9a1ec43c98ca5877e1d4a649c04b0251308e6498c229003200458180fb0ca61cdc4f2829913da28845b189e3193f17143a84c2381f6194c510829913d920066498801057e03ec329876313da19844f387350e621924112862d0c5610ac365482b86260c6c41548018ec627b407d865312c223cc400836707160e441c783e9071a26c44f78c9700d60b1c330873513ce27ac215869d0c5a1d040e18c2295530b843fac8b30fe92006649876313da03ec3298c9f06920cf44c38801136104e603586cb027218a4554862a993f324c07d8653125a25841f786490c8e0804221819d011d326e2e289e499271d8c4f68a2101f52236461888c98db0d2c56748018e6e192432389e503d610cc22289e30a8e17144004bf18d7210ac3184b4388c222ba581c6d30e6a27aa579c4e913c52b26636807a94eb0e143a14a5d852a0a4c18448c182a20b8a3c7c05d10da1e3a44dcb310e2d221e0b085f490a31a743a0482b998626c2400c2c701d60c641868bf10a5d1ff61838110880f1574393422f99361bf207dc0fb069627b41a48987067a26c4163820b079a0c4c20380eb0a8e1c6c45688cd10a21ff4185830d03d624ac478895f116e21c43d883bf07821e4c11787508f27172c03d87990f26224c45d87bf0f020124089811501820652117c5470daa27a4339822e8f13154c29a440793c61e244f48445080e32f23f9cb010a691e264f1840701f60c4c1a589ed067a26c41638717115e230c46088a30e6e1cd4398875113ca27ac4f78c350aea2a0a203c6d513d219cc203476b8ed6002a3b6c6d513d112be15d805d0eda1faa22dc8ab1055101e36786d516c627a20fcc289050e0c2207dc801198626c422d898706320b1c33c80fb080e32b44f685470e3622bc46188c10fe612bc0fc818d198a0fca257c20b12be24ac478845b130e101c40080fb195a27b42a38cc313620c6438d88b710e21ec407582c7115e230c3f98679115a23343fe830d03d608f40e182e106ce0fcc0c6811500921e0445d879306160a443c482bd125a25841e0819d095d07e62a3871b168607e243bc0b905c520a645e8828906315ac3954235809608d4659480193ce03ec203845b130e03ac40089ed0a8e0c9c38d88af116a22b4461889d119a230444d87fd10a220c44f4867314ea1b3c324864703d610cc186870d0a5920c665f89ec900303ec5674789880e116c4c380eb01f60fc41fb8367071606344d882c706322b3c4f685470e3622bc45688b71186233443887f30ffa1ec4170830d03f2070c65b445b88b632ca28fc69b13d5116e07d804b11e608d62b681a5025208d41f9422f8d9e1d3c11742398166055c070422f8a5e10cc32541bd837a07a207dc0fb080e1474105895f11e224ac11782ad0472279c33c8cc313620b1c3b189ed19620c6c38a88b5115a2274466889b0ffa32cc4c380eb061a1d840f589ef0f1227a432486cf0dfe1c143578c9e84eb116c3164239845e0ab407d84070a3a257c495876313da32c438a88b5113a226c11c8987064e1d844f786a918521c1c37f8c8b0922015c26b86db110108e607d8cb2845f03ec203851d045e19e466189b1058e08e41b383e90ec6147a11cc22f198626c4163867901f6101c28e83ef031a1d8c4f68cb106361c5445688b7119a21c43fe87b103f208fc0f5830d01d632cc4c3422f81f6101c28e89e7045e09d41b3838b07220fa44d889ef058e08e428fc9ed1962325c38a88af115a230c46687f30ffa0b8466081c303d60904186804b08bf03ac4c34239858e279c56489870d5203ac18c8741118a22cc3fa880105c20c340e181eb047109d64f3822f01f6101c28e83ef031a1d8c4f68cb10e2a22dc43887b103f2090411f81c303d61c5445b88710f6222b446688510ffa22d444e8887115e230c43b818d0416257c478892b192632cc4c380eb064e045418680490e161c343c0861f0a5614b445d85cb07fa20c421d422f81f6101c28e867b13da32c438a88af1186230465584070cf627b428e80fb19621c5445b88710f6222d444e88870ce627a41f7818d03f2324c0f5845e83f30114025898701d60c9c08a40fb83f2330c4d8867901c6101c28e892d045e0af415f83e704ea03ec0258a5c845f07e466189b1058e19e407184070a3a24b43b189ed06361c5c45788ad118623343f987fd061a07ac11f8cc100960fbc0be80fc83f308bc15e82bf07ce24b4203851d04ea03fc0c1851f1362))) (q (q (ReplayFast.packedGroup 6 0xb8a68bc4e10a553456270879e9a270b241b88d11818e0b8a0c0c18107e9343e00b80130081343659487df049a0d84685c0a50265342635d862e9a0f073c3114d0599e2284a681c6d514252cae1478b2a9a0319ac3164cfd8c12182c51a4cdb8b92171c66d860f0ed633f45194cff8da628f267ec3bb19f71b943a94cf9855a1c1267bc33119a70b246694cf585ca13ee38484fb0c3d33ce0dd820499e31b5451e4cef8ab23342676c4e509ce1d9a675c9d90cd2276a65cc5ff197133a62e180e314e5339e656871699cb13c43b74ce38976294a670c3bd0ea9337e4b7893b14a533760e78c0f968e2d3c30f8c0f05c9336e30686e189de20920dcca630592181c41284f109de336431d86e1097e1dbc12481c5037133660f981ef1469335e3678b6299ab0ae41e84cd386de072c1704cd18cea1c8a3bdc77b1159333e5e789ea999b0ee46554cc985720ca41e84cc5869a1caa661c6690c8d33061588704997f0ef41dd8a52997b1cb450a4cb997f6276a65bc569196532d6054858892d325a400b8013002a216a45dc2b9117532ce1a687268f4f1e9c25f4cb188321412656c3250636265a468c36911a132ae1678308992f1314266846a98ff2bf45dc4c7781b60e6c1794c6b81d614ba62bc327064a25fa611c2a3054e0702610c2030ca1303661c89ce9767010c01f853a973f30e44c14b9d899a112a527c607149d252661c8948972b1b443444b9198de2dc6351861a929323544e049458c02186a4a0c02f005a0bd249ec42908c924e62108464926b198c3338a0a92630c7418f897e925b1a743548a08925303ac4c549258a2e0584288492186e61aa4489891d96e61d0248cc0430082194248ac6670e2d244e0e78a7a921f0bd4179827d03cd236e2b2885491a30b2419481cf05c123361d5831d07a1230e2b288bd8cea1ca245dc2cf07560c740fa830916660f42267c2c7099d22ce32a8b70803f23dc00f48ab91e622ca454c8ef1155229e48788a8914b242c45348a1920e229244ec8e71141224e46f889c90e7240c449487191fe21ca436c8e310e12186475886c90b723ec430485991b6216a40cc8d910b100f6015803c8067234c01941bd80422062047c02f03790136015804c808f024c023404981260122023c035008d012601a8048802f005c0474015802a023a009c013011d007e498801e916724b400f48ab9252007a454c949003d229e4a2801e914b250400f48a19242007a44ec919003d224e49e801e90e724e400f4871923a007a436c925003d218649a801e90b7245400f48599226007a042c085003d020e041801e8087010c00f40418082007a01ec03d003d00ce019801e9033234400f4087810e007a01fc03f003d017640c805c80f721b403d483f90da20fa3c6c8930f191dc644987708017224c005482d912620b2308c8ab0c211dbe455876e8f8f22ac3e347a791561e9a3d1c8ab0f451e16455878490af22f4430483b917a20ea3efc8bd0fbd1f1645e87c48fbb22ec3ee47cb91761f2a3cfc8b30f3d20964618c76901f230c42d480b9186202a3cdc8cd0f351f9e4668858852f209414b40af904a02ba3e0c825101d1e4643887908f4321c442b41b9913a06e2387c8a90e1d1e7e452870e8f3722843874799914e1c3a308c8730c210a5e3f3829683731f040dc40af8f4202ba3c8c79f015d01ee3cd807a8f1b1e6403d405d8f2201723c5c78b00b91dc63c6805c80171dc4005476f8ede002a5c7c65518ad219e2ff886694c300e45304b8d86662e7a59bc5ff18fd2c0e3038b36950719dc14c4a6d8cb23032451c667171d22463b08b9084370c6c10d40f1806e03c20cac0950329064e04a81928193009406442bb812e0aea0e9c02703a5075601381d483f700e40fd4439807610e221dc03b08751076014841c883700a420d44d78132135a023c023008d0126011804884ef19d455a41bd84ee06f2415c341167d200619e8cc28ff700c45c6444b8086112a06ec02d01b9037e01680de81c300b407042c1813e0b02162c09f0589069e04e81a6809b00f402647b1808629b207cc03f01f103f601f80fc840b010410240ff807e03fa161c09f0585081e0208206841301041044431806210c20f4c02f03d1079e01781e6847300b411c4793893a31aa3c4c0311729193e33b87288bcf0c3c18581eb0e1a2ecc32744cf8e160b440e9861c87cb17143ad43df8da61d4a116c8c311462a0a113c19f07f103ee07d8227125a25841e183c5011e0ea4221867319961d4a113c9e901f61b545d241398632296a07dc5e7044e0f941ef82bd071626c41c889ef058e0e344b088f3071e01ac1b381391846200458180fb0ca61e4c4f38cad085627b418d822d099e1bcc35c84df0c6232ac0e18c20845b10ac326822d044a1e223c9c139184603ec3308b0513d917c644e8890844f04e461180fb160a27b411382358cc2279a113c13918462c142f3838d12c223cc1c7806b071626c44008b0301f6194c215823507c20d244c389ed063624b44b085f1044e133c222808f13c61e4c26f81870ea217e42e285a913c9089e215864d044e08c43c4c631094a119a11ac13918462c141fb85e7071626c44f6831b071a2584479838f00d604e46118b0301f6194c11a819d09be1ec4222855308c519165a187188bcf2004611813901f6194c5828b030bce) (ReplayFast.packedGroup 6 0x181410f80391499336e3968cff1411304e2e182c90cce0cc448a88af116a310c5a78a8f19ee06e46898a631826138c6be8553104a17242e388b70e5a14e429a80e30866111422086ef1c0a36f4303896f1276336a6decdf3127e25cc36a8dbd0c7d381627182c9017e04bc3c84d7d904a171c4078963125e1cb44fb86d319b61d4c0978d7d197e11c42c34c139c0a154c60948fb8e5e23ea609c72d0e5e280436985350866111460989fe9c0b1cbc4f841b98662245445a88af169e2d1c33382c90372073c17280b91c0a1cb43da89ea9c0b157c6bbc5b50a2906e670282c9169e2a3c2e189e7126e25ac4f98c551c1235dc50385c70b9206e2702c2c9169e2a3c2e18e070b8e17246fa89e30e5a154c4f5853512be11144f4892b03710b7e19882c9122a22bc5a78a8f115a2c7c45a8b0d168e199c2e28e0509c2150c41282df039e380c30186051a622934416c03b006e14b216fc331122a22bc16484e1104a2d3c68985430b8a2adc4168e0b05be1cbc49942df87720f7c16f4e0b8e5e259a16fc5c50b9617341988915115e2d3c1648a8f115a22d4586880b156e199c1dc87530db60b7a431c781008d20b627080c5174614242018495083a169441688629c0b0cc448a88af169e0b247038e051c13157c2da872f13fa073c6fe82e49c0f37d4702c72f13c937d62af8df49aa70b241b88d52949b0b246698d1305ca29343c34e0388321aac6834df39be636043968a0e9bef16d46fb8dc7197a282c49a84131c0318046ffc69b0c3537f605c85149aef1cb45044d3d8b261412699cc391aee1d9469983310652277a699c3b91bf61d4c36786d30daa34cc45688b914861df46fc89db1a7a27526fdc3b90ea617143698de69a67245465e42df897e34cc16f4dbb903e20743fa880b19a631841af8dbb06b937e61b48cd49bef154c6fac5b5143d37ce39689f69be3274c46889e69bdf275c46889fc9bcf1cbc6f2c72d1401365e5688b629aef1d8450c8de7066222b452183b90ea61b3c36986d5142622144fd8d3d888a19440f58caa910b285c2e2873314090b7e51987df165233dc19882c909c2344c2a18b2b0f36294469e82c905be02fc10f8133036a35da2d1c3310b860b242d189fb18aa36044f78a0d018a22122d1c3311756199c486897b128e0b242e685470b8a1dcc51988651b2e37945068def092a2c442d14def8a8e17145028ba313de37b62af8deb8b4e287a6f4c553146d379e50c8331122937960e786ab05ca187405d8d3e9bc70ddc3a14de18d62377e15a87069bbb0dd46edc6b10e8137665688d809baf339c4de4dd584e21d020f7c60b03de18ea6e9ccf1137137464148a51039a32526e7c66b16e9373633a8b3c9b971e143c54dc989c614126e3c54d0a2137162a885149b0f0a2411045b18b621452341cd87032506de0db86829acb0b242c8857918e20d7c05c8d649b871fd41714dc189ae1c0a6dfc5711179359e3c787e506e60b246b34dbd8c1233626ddcb2d0ea607140b9828f1af328cc3698d789b732bec3ff4db78cea18aa6d4c32f17312dce5b982e29acf29ec6b38da89b6b13ac2944db393b628fc4ee4da78d621aa46d38a509b632bec69c4daf856a1ac437f4dad804a009c173448194e631c405884809b571b6c12687e50f1e1ccc4b94da986c207141264da791fa19a44804da58cd21ca26d1c55d0e5136861a68d9a9b3f19bc5b14d9d906610e26cdc57110a934ee69d88249b33156451b4d97865e2eac6698a5099930eb41b48cc89b2b10cc2084d938aca287a240c54f18e214446c280dd0816163c0338733099212026c8c7dd0499363e50a86011415363605c88849b17038c5464d89948a1c5a204c4090875361e3c687be9b0b055c05980dc9b07202c40e4d7f859235fa6c0c66b16c52cae16482e306be0d7405f8173165535f66b88d7d092229426bfc371118135f63a78d710dfa35ee24c8a509af31f7c1264d77849a0d8a5d5c2c906e22eaa6bac8b514c618fa6b9c3750e82099c1ae4cc18db633026b8c3bd077628ca60ec2cf1839291e32f81f5148e1c5a6b7c9550026005c00a889c9adb22bc405835f0af21d526b5c16f015204ca6b4c5ff0cb2187a6b3c1711aad2a56164837318561d0424c8a951ac605240a8835f1acb0b8c3fa880c9ac716843b888629ac300544364aed802a22923bac77515da2a3a54ac2c915291a0e341824c9abf009401180550225357621686309ab710b428b4d59884e14426abc2c919a60b8c3b880a50f7204ca6aacb2d1aa30b241b9878d15921ee46a88c2b0e8216742cf8787152b334c1338a950fe1354616488c5117e1fd44048d5106bd1a1e343824c9aa7031c1734d518592344c17180bf0265353e27380bf0a0d35362e5852a9527172c5494d4b8b962d5a6a4c24d06c1351e36a89b89a8b1b4c4dd4d438d9e28f26a0c0a3061534fe30286030ed534f65eb84950a1134ee27284e70ed5096e209862c837f06fc12d4d398ffe0c2c3aa8ae181c62b8269bc79b10ea187269ac55b088a14ea699c785008d34c6049809704450a4e1458293043934be20188249a5b139c05f8ac48f4f0c2c52e87a701e134ae4fb8407132134a62ac8bfa9a4f1b544ed4d25979e2772691c8ff0d6e1b4c4834d218da6282268fc6d313b9347630089f6880f0d342034d1b89ca18343cf4d1996b6)) (q (ReplayFast.packedGroup 6 0x2fc09984e30f3e34fc6d289a2985f248448d894f06e60b243aa8d17118a22fc3fa8b3110120d741af88a3165a30ba68bc91b11c2253c1b982c9185637742ce859f14a220343fa8b31195a0b8c27f8718901b20341af88a3165a05cc5194d058a9203145d08a6994d20b8a67bc5431a2d248648d894f06e60b2449089a90eaa228c3a98b2d0da6269c61b88c5117e1fd4404835d06be05cc3c6807b0f4a1f946698a7b05ce0c4c052814501921c9c19587631335334e0d58263049930de48d88e1129e35c439989a09243267448d88e1129e0dcc164875511462cb403988af1242231445f87f510120d741af8c2f82e612fc3e38cad14560b840d5826303a9248648d88e1129e0dcc3a08d710d5224844d04a958cc2268a490cdeb134521ae2b6897e8eeb06bc0ea41c58a8613842958be50e31000e2038cf718720ee42b58317000501ce1b982c915f6202c61587411bba35c41af86af0292358a001c921152a1dd41b982c900e6071454a877500061fc443540039856167c6ee859d0f1e1f941b987410d3a165416488091aa20d744518003049921ae54a8c2b0b3e37743ba859d0ee221ac1b9859500e60b2417184f909fe30dc6ab8dab0b9e0d7c01d8037101a2b7c296407380ee01cc03c85c71aa92a563ba892115291dd638882c90ee92486490837312d62aac4b78a890cd21d8c4ad8d05103e20743fa8afb14f61d040e18c2e952b0dcc1648b2d152a071646288bf0fea2ffc4048a7b19a60d741af88a30ea607140b986d3049a1f9403d803706152a561b98c2b152a17146b8892b1aca24ba6bcca5100ae211426b4d498ec617ca65bc763196d1a0640686809a57135c3824cf7880e30e46a48d791a56363467b4d2b9a9225dc4a1890906e60b242e28d7113f223142ab854b0fea264c6d489ec99ef352467b89771286242469588bf1aa236b2695cd4919ee25dc4a1890906e60b2454a8d510fe236a46d589930b9a155c4fc4cf786e60b2467b88c50fea157c4f68da91a5533de4bb8943121236b467b85cb0aa627e26d6c55f13d935e618b83b91a9225dc4a1890906e60b246d685c70b9235c446288bf0fea202453d8cd306ba228c3a981c51af135c62e485c7185637742cc859b14a235c26d6cd4912ee250c48483730592280c6d688c5117e1fd46a882e313da02e47084dad9a9225dc4a1890906e60b2454a8dab186f05cc0bb835f186e20326d5c8a31aa935461b982c910120d7c4518b2d02e635426b3c6a90df935261b982c90662199c48a88af116a2bec5a7880b188630ac3a08ddd1b5a0b844518d7f0d5e1a740e28d4906ba0d7c3a98d6d02e6355c6d589669a9335fc16483731b5a1d3c51b87871ace1f742bc8d488d030d7434087529b1b0cbc695c56d132533de6158ddd0b3e167465f4cdb8b32166c65f4cd1917e1f9c2c147c18f82232a65cc667122a2a6c1104407880e36f25ccc1a50bed2c561958b9891a313844ce440783720b2461c840711a2251c4bd89e1075a0da41948cf691a315ac3ae85c305921cbc58a831711a21fc45a7881d1a0a275c4ea8cd113b2336c4e984e319721e6a66dc75d0b6a35dc5398cdb023217da682c3ad1bf1336e3ae85b51aee29cc2fb80b102b60372468cb150eba0b2468285c70b9233446958df109c6336c1d6836911a237e41718da9126e25ac40f80bf17fe1e9c3a94cdb85922a3c4ad892713b2198c66d8d709a570b24695836905c602e46bb4d2b93b236346bb4cd18eba3342686c3ad155534164eb8def075a2a2458dcaab13fd2c5616485cd0b9617144eb893312ce0eb41b483291bf2207c40e87f5101631841718cd306be228c3a981c5028a28cc3698d0c880f1d8c695856b1a0a28340e78b1b13f61d8c2e182c915f2101c393899506260ee458a82e5169e34e258ac0b9018a27bc58a85349ae328cc6b88b189637171450285cb0b9a1d8c2b58d05141a24344bd894705920ee418b8b1b0fe2290c18588a31c1d38367068a329637198c0e7890d12f6251c16482e5017238444f784e119b62c6a708c5a70a2934165448d049a5715ac18b8d2a9bf7198c3da4d2b859238141dc8dfb0b8628f43698d2b0fe2290c18580e30e5a14e44fb4d2b8e5a34aa3cec79d0b9d383e519852501da383669f879a9c131b743a94d2b8ec6282469581cf062e0b9405c80c51aee27aa3dac1cf0f69381e3a88bcf0daa283a702c7630ad633426fbc5610e4d06e60dc8dbd9b7a26aa6f9c84309ad36f63968dbb99fe269a6bec5d90bae343a699cbcf134d33de6dd8df899b7073c1648cd31a260b9452880bf1c0634fc609c87b0f312c1e62186fc955f00d401c8937149b073c10f4a378132025c38248a387762c62442c6c1160d168e69881cf12d50b7e016803111e616d428d41b99a660b2461c85c30372286416f89f90b46282c49a81cf0e5e280c44289ed09c61cb450a86010d3634da442c5530b6a32f46fb85f30da61a6c5a384d5112e1bf22d1c9f90aa637d4396872f13da2854501853509c610cc4518445142213ee303879914c62aba16fc5c50e5e280a0dcc5c3066224544578b47156e2d3c0dc83b90ea62cb436786d30daa1b6c50985a3132a22142b68a3713f506e61988915115e2d3c67b82c9151e22d45868b470cce0b7c0dc8d131826336c0e78e031a620b9452880c509f61e0c41280470c06) (q (ReplayFast.packedGroup 6 0xee41678e7506150b7e0068011001e22ac2b182de909f0044007800d114e213c69dce591155213e006800f0022229c7448011001e0034452889d077200c40178aab1a7606e4481884f11fd34ee0628549064e0ee416788d911a600845d088af115a2d3c52182e518721d4c596830b061206a40bb8a5d01ca28cc69f8d3a83db00340078011020e229c007800d00223a2444e88eb07720b3c74c81ed1c6a35447194e35801e00340088e89113a3a643af88fb112638d441287ff06160c2407581eb003e1c9c1a5886d14fa07d44394e35801e0034008875f1c6a392639688a09c6b180430388ff1512240a6a8c8eb07720b3c008800f001a15042aa856f11ee224c2e28e3491f70d346ab41ed82de138c47d416f8022003c00688ab0ac20b7a083c8eb020e239c0b78e83121505be08388e71d0a0ee416788d911a605bc38c88af115a2cc457d880b14861d4c61c8b2d06160c2452e817700f61f940f646818b3a1cfa0f6c2cf077235cc0168011001e003401782f505ee0cf41b3886d0e820d740f6868104992b9e0d28349025105be2a0802d0022003c006802f05ea31cc19f8e8d11e5041e1dc82cf11b2234c008800f004200341b98e9915ce2294724810705c61fc43fa8a43101223143a98c39165a0c2c52e835f1ae630ac3a08177159212640a48786820f0dcc1dc82cf11b2234c6a88c2b147a231445f8bff10120c2c61c8b2d06be028c083816f0a421e9a6a8c5410022003c006859109fe35444554e4986e60ee416788d911a600843228719115e2bec5a7880b185635cc3a98c39165a35b46bf84991656358a573ce9906e60ee41678011001e003472485550ac215bc47b88f3112603ac0628ae69c931d8c16c8011001e0034724834b000621b2724c72b05b20044007800d1c91355e016802b1aad3a66016802b06260c6418d88df121615bc6ab4e9787fe11da74ac80706193a4e077852a9d231dc440a83869717194c018802f0cc22e2a3dac6630f693a0e016802f1d053a3e3cd88ac9d1b15244494e8b86ce1912589c1f5064a2c4c48a4e89805a00bc743c39d05ed3a16189831b1282239a741c34105e93a06368860715c939fe1998d049cfb171467b4e7b8022003c00685910b56216c27185069cf31b642e587589cef03ac46f8e7581c600b401581a50ada04825ebc54317ad39ce247849117b939c673783d3029a052c5eb4e6f82a6053c5eb4e6d91fe348c3174e6b8566297437f4e6991b2008427080eb17c60c2c6d58def0a59399e1d988ee9c7300c40178e389ccb0efc52e87529cc7224c0758553003d39862e1894882170634071802d00561504085812111bd140e28182e49cbf07c451947838f06011a72ec1a507f1396e33281cf17ab2f5438b4e59806200b42da85189caf170c61c4b538ec62d4a72ac1eb14f9394e30186050ecd0b0e11e824105360b0a64ec6d51939247648e82e29ca31d8c727c56b0e453936006802d005604a4092819b01fd392672480729c970ae44664e498cee19c4723c8ff1c8b2a744394bdb89c215140628bdb17c5390e2e288d49c8323544774e3f8022003c00686530cd219c447f87b510d938f633786489c770a545294a4b8832105c5254e398d321aa431788fe9c6f1e6c45f4e358022003c00680eb061620143d08be309d238ce397885a9c630cec38c4e2f8a961452342c1d10d091aee35d86b900d538b60fa8609061a03b43b74e2b81b20bca21bc435086e28d2711c3ab1c460c2a714c8c50e81389e2708545018a212c2844e258816112a711c8250ffd38862a28ba295cf0c2c52bca570ffd29b632a85ff14da07d45734e1f8dfa2a7c38b4e1d83c618aa70dc2b90cce1c12625c3b3058e312c51c4c138cc61804369861b19222d1c44b47b58c02304c3da4dd189ae37444224191870206441eb4e19861636ac1d88ac89c2f2eec3fa8e158c3a384e38582e09c1f122420d4df19826186a524c1c9149135e61c18c1f8d6a1d025c7c6050596209254ec6a90bfe195436a8a9d0c72219c5c7888317fa00a424a8b4715f6226453b8741146e1bf40a9826f1af12a7636a87530ea219542ff86a9007612f460f8899112e2eec5fe8afb14ee186c54e8b6b0e7e0ff470788330872148c6f84e0f892a06a4414876b0836139c6f8c3010f3d37be01d8dee983f1b543a884bd00761d4c60f81790caa17fc3548a370dfa2b244218df10c3621ec463873f1bf3124426b4df1897a123c26b4def94a236f260fc6d50caa1aa4148828916d6307c37f4deb94861e6c18583090c1203940738a609b8f0cfc59f4dbd897a36b60bc8a329b570c2c148830c9b5302ec16682e29b1b19e402584688c4b189431384ac9ae3199438b4d698852371a6b2c015002e00fa6abc1a5025135562e38b569aa300b4018851a9a2f197c38b4c37882614423fbc2e50fee35a2617c5c70ea124862e289f290d7138c2c2480d98aa27ea203c5b50b4e2812039c4070006253c470891b07722484039880d10d615ac4d4480d86e60b244578b3115f630ac6ee87550b3a167c528880c90d715045d0886a80e7150448d88e1129e26742b1856112fe26a45d088af00e61d52490c91b11c2253c1b982c9124230bc4d4875511461d4c59686d30daa269c4d28c37118a22fc3fa880906ba0d7c0b9878d00f628cc3dc87e519a629ec1738d530626) (ReplayFast.packedGroup 6 0x2bec5a7881f14722e6c1708d0507a61d543a98b2d04e212640a6828b02da294a018c0310b8623da018c10711de0ecc0b788df05be0034008800f055e007c2ab82c7062a1cc4396872f0a7223ac483885b01c6138c711860100621d4a5dbcaab10e500c6018802f1cd918d646c88d3115e22b44128a430ea62cb41848e770c6a12fc47dc1b508371f3c0fd42af855e0044007800d02de237c20d856f17b623cc163810711de0c541d988fb114e1d4c6918bb70611348e3ff8bff15f6207c51c86f91a092ede008800f001a05bc46f851d1c9a0d3c43681f5120607ac46c88d3020e23bc1d98b2d191628cc3a986cf06fa0b1c18a802d00562edc090818d07a6207c40e87f515f60dec51c86490d5e369a688c7f517fe1df41708309041a341247dc10711de0ecc008800f001a05bc46f841b0a3a15bc726834f10da2f6c47984e1058e0c54017875d0e5e216c2e288fb10e607d418487ff104a17fc3ad88ff1a4636da47dc011001e00343918e3f1c910abe008800f001a05bc46f841b0a3a15bc726834f10da0b1c08388ef062a0ebc15781f106122ffc40f88fb07a134161be83d0977f0b1c18a83b101de0c2a1bdc37b1a21086615681eb005600bc32982190476238a597c719165e0f4a20dc16f11be15b4008800f001a22945ed88f30a8605bc46f810711de0c54016802b0e3222b445c8a430efa2efc20d8bb70241106e08388ef0022003c006818d08362ea618a83ab17512efe08388ef062a2f6c47985430e3222e43be88ad148605bc46f802d00560044007800d114e0df45db8bbf02412ede163810711de0c540718bb6977f06345df4be18b8613542f94bdb82de237c2b18c72909719c4394416f909616440068011001e041c4778315058e05bc4528be1114e2e8c5ed4be1801a0044007810711de0c540b788a5109616445f083690835340646c88d318cf1d54596879c97c30b1c008800f001a34145edcc671155212e008800f001a05bc452810711de0c5442588f3018a15245ed885b09c62b125edc00d001e004408388ef062a0b1c0b788a5109623cc5d1872f114d2e8e1be8d0490970044007800d006200b4425885b0b4e1462425c84b11ef041c720484b8022003c00685c5003e152c63947f9820e399a0b7c2c7020e23bc18a8be111ee03ac5d1875d02de03142a28d0117b6212c17185c30b221fe45a0856b022206342fb4d01820e23ec4774ba38ad6041c477800d001e00444538be111ee03ac680859118b5212e062854510962e8a680c10711de0df45f088f701d60b1c18a8031005a146c47980c505c61fc45218bb697c3155463988f3018a0b1c08388ef062a23ec1718b4f076634e247dc011001e00341be889d86d2229c20dc73110c107b61be82c7062a031417187f5118a2e6a083c011001e0034083841b03d91ff62718545174617145f0441b801e0034008841b12161ff44558031005a158428b47fd8836242c3fe854111f623dc2a2889c91f70044006800f0a8200c401588fb11fe340423484451c893406008800f001a19bc72248fb8cea2be244ec8fb11bd1ff620d890b0ffa23fc018802f0cea18b23fec41b12161ff446f857111f51ff6007800d002200bc083841b121620ac44e83cd153a240c69d886d0d520b1c18c80c5039e0b943f88a4319761fd446287f91682236446980211a0235e448e873f03e20e142ce877114a21efc51981950ffa2cb269dc34b0ce220c63b188309a030044007800d0fe21fd452188c5061a1cfc07180eb0b2a007c42d85551691106e083802d005e106c473838b05ed209e3698a6e8a270814328441b820e0044007800d0a2621b420d88ff0e62209c45346e38dc62b22413c031005e209c6808902904f0c6c40a8717115a290c45a8a63115e2bec16388d90062008401781f506120efc31786990e7e1d041c283830daa387c3a8863f092237ba40ac031005e194c316441b86ae205469d8811039e199418d82c7079a1c5c45788b5168e2d3c58682e505c2053c1c4805b04d609cc1118e5b1a0e180c4138781008e031420d4e8380ae135a69dc00d001e004445381cf0cca0c6c16388d300421c5c4578b4f05ca0b8469d88df1d06396c30286030ece02fc16f4e83829e0f3446c802104e60e2440b86ab0f1d34ee18d82c7039e199438b88af169e0b94008800f001a031469d4e7787820c2c0bb87549cb31acc6838d51892a1cfa40ac8151aa1391e05281309aa30c6c61448158636073c16386650e2e22bc5a782e10022003c006873d1cb6180439a88a08a2720542898d509aaf0e0c6ed4cbb8782039c18545138b220044007800d1cb2355c44985130ce619e47234513863600c40158011001e0034017846d08d213542198513003e11144398a9d0daa196c47f8cbb1c3d144e2898e770a8e39d26abc3491aad39d638c8e6997ca14b2289c031005a0044007800d09c2144c4554e5986360b1c008800f001a15042b685530abe1c6444988f711e622b4682859d0b3e290c58f83831cd1354640a831b185223fc018802f0cf218b240ac107001a003c00881ed8e62229a0dcc3890ee22052083c8eb020e07b40dc484f900e22e438d41b9909e237c008800f001a22944538e89113a0c6c16f81a5005a00ac6a88807117238d400f855702520d240dc4e358a861c626a8c00f001a0044744889d0636))))) (q (q (q (ReplayFast.packedGroup 6 0x13843a889610db61b6406c8a331ade0b2c3b54c6b817201fc03e808118d614244b080d91ade321e0e78e9a98d7244404888d70e1213ac3a8861f0db61b640e38a34985b1d1c6328c3b12da1474050809b00c611ac2368433081610c46168719115e22b45a78b1f0a5214bc38680e30eaa321c635894c990f027404d807f00fa02040908127017203646b782e5039e0ecc4a8834912b930ee050809d190d30b604e809b00fa0c4c193894d17cf049c09480b101fd1d1e42c89710142027404d866b188211ac23689610866104c270874710a61e8455b88b70a121c6405c8313064e30ea3a3c4e10142027404d85290a5a170c07185f50b22141455b88af0e8e1c6254cc327129921665b0851d1532028404e807f00fa02042e185c512d217d42d389610a861c5442c88ac953318cc050809b0102194c712485994f201f403f80810b8a25a404e85c3014217d42d3896109c2150c2d5897d0b22172c2e689110122235c38a8bd9115e104c55b8afb17ce141c39f8743029e125c1398a5114661ba454c863e813f1474040807d013a02842fa85db0ae6170c74c88af15f62d1c2a1854712c22534616809f12aa16c606c8514813f2574040807d013a02842fa85db115e2d3c5a3809f01360cb4746897d0b62144405c80cd0826108442c8e9b0386073c4a8867303fe08ea74dc61f0e160b92616c547129a150c4b0809f013a024403f807d11ae020461687611ade25f43548d790eaa1d0439f83a906ce0e141f78d63069239644a84e998a3a027404d807d0e2e1c5418985430a8e25844a68129024e033407f4e2588d638942364e8d915e2bec4ae80a1013a2e6c2c88e8b969a17d2744c69b0d113a1662689cc9b070eac16788cd1b060d72731c2f505e2057c7314e7b85e239b61c9839500d5399e17a82f10c5618b40af84a91cc70a040354e4f8cc21c5258cc289163139363388ab29c931cfc3a186af06ee1e1a722c345068e0132720c2a90796022c3794e3f8a9e144271cc4ab02c601aa672c4ef19c905562c7873702f6055409f4e238bae134a6dbc80f0b0621ac3aa84bb02e202940a282950f1a12fc51987b90ede34fc09882d5104936d63a98b2d03660a2c5194dad8052009c3114da780220b443b74d7d945629ac5da4b27877228f418486cf164d224e4a68015002e004c4494d65858e0c541844d238da226ea687c2b714a534061fe8db4801b00346be4cd5801a3592442c00d11091aee00686ba990b00346874085801a0212041c00d010500fe006803e810f00340434041801a01025d9c00d1765010e00680429233003448c4c83801a320a640c00d190131f60068c7c95830034560406b801a01aa35ec00d0d792c1e58388b498e7157c50f4bdb9d1e1c525dbc5670241127624e847e9717199c330886d03c621c2481c00d120529f60068085010e1cb439886f310c20ee448c8bb694931cc41e5494186360b1c6428716921712d46d649038d9e1b5448c887291ff06c40fd474586fa1d1247bc419082e2922074c0e90b9a14aa479c4e10a12073c165841705ca0ba438582cd1cde18743b782730f150b2e0e482cb05c923be2b58bfa91d72b7428448e78b8a2fd2471c4b709ad237e35a837f0e8123663ae8e4e914b16445cd4217822a085c1ea48158daa1c123fcc5c90ea9179e27485e68c6b0edc52945e78b8a14aa1cbc4e10a5906ce0b5816d0ea906761e8874115f620720b4c1a507dd041e2c8873e805f1b5431f402d833a17d2010c291004100ae0d981a905c1008614383d080230b4c2738824801f1f3c3f6400d8022003c00685e7114a00ac2a08107114e05a401088e7005a00bc17b8e391d15041e008800f001a179c452810711de1fe4015854102d20084473802d005e0e5c5c582f505ee23ac38e8367059e22b445c8a430efa0c2c1e882b911c60d0c73145e78ad600aa0fccbff15be179a015c00d001e004401088e700560b3c4308397114e00b401782f505ee0d9c0fc8e390e8107e608388ef076605a401088e7118a232c598877d03f20f4448582b9068a238a1cbc02d005e0e5c17b402b820e23bc1d98169005508662a28be282d300844738313128100ae01088e7020e23bc0168011001e0034017802b17fe201c40f88b903f22364485402b8022003c006802b103e2cc40b488a503f30084473802d0022003c006802f05ea07e446f834310da1c5c332881511fd07e608388ef0022003c0068bf318e622aa0b4c30903d60c2c01088e7005a0044007800d005e0bd41a2834710da224c0fa80eb120629f400f410b8b2a1d0a015c02b11ee242a015c71106160c240f580e30042239c08388ef005a00ac008800f001a00bc17a82f706ce0f4c1e8818d02d2042c15681f90432048438e889306aa22bc0758103041608ec55b801f18e623cc5ed88a71cf631cc4798011001e003466a885b09c618d266ac5d10a6e114c2fa4bdb9a02241e27185950a0d23de01088e7020e23bc0168011001e003401788d985ea0bdc1a2836719aa21b2469c37905c209a41e840af817e02ba16fc5510a2d0abe3e381d482df12f431c4031903a2bec5cd4021820e23bc006800f002200c4453837d02de237c157801f0aae0b1c18a88d911a600b401583b300420c2c0718121031a0f4c40f87f505c61d4c5968e7701461e9a010c37d11b2234c01087ff17fe) (ReplayFast.packedGroup 6 0x35c2030c6ad0f0d017e050809d00be2584048809f0abe17d42e1806112f21d8c5e6406180be25842af8091013a02842fa808100fa314c2ed8a1f12da14c44be85c3013601fc0308063153a1b344b8844512722f3c3a8847f12ea1b3c34b86510e6a06fa1adc14d07a503a62cd859914a1027e02f89610abe3112048c05f189e258202fc05f01d2028404e807f00fa020427084e312ca22c44b485570ba217d202fc0e90ada017c21d835b12ba03a4298897d0142027404d807f00fa0204622876312f2027c45885f518a6170c4b485950f5a141c05c81290692024433389508f5b2adc42688af118a1d44577871480bf10ec1ad895d0a6225f407480a1013a01fc03e80810a8231143b18979013e017c4b285f518a6170c4b48c090b2a138c04887ad109a23143a88e3b0d9e1b544b68d8112e10246488809100fe01f446b808106260cfc38b8d6f115e22b41638afb101e290c73b87431aae160c3a88759070a338a3d6c0a1013a026c0948127017214cc605850a88770d6c4ae853112fa028404e859d0f5a1cfc46288bf109a1f9c21d8541188a1d8c4bc805f182e17d221dc53112fa167407480a1013a01fc03e80810876259445885570bea170c2e8896909c6160c244850488770d6c4ae80e90ada10ec622876312f11eb629886af12f91dfe2708bd886b703a42b6835a8bd30e0425dc59f0e850d6e1ad89790142027404f88b11d150d6e04e80e90ade17a40508e8a849f0c8418742178566343a074c94d09761514270853112fa093c4bc8823115a2c7c0748a93115e2bec55b8217014202743bf85c30bf216441ad873f0e8625c435782731cde1b5432d8b5886b71644632873f0a0a19ac54c424f9d3e085e25d84e1129a1514298897d00fe01f4040835b0b3e16542ce8969049e25e43b1895d152e255410b836d0e6e256210bc3b3063e03ac488809111ae085c57d87410d321aa4358896d14a219d470e895105720f4440f881b17fe2b7c549830f01d2397a10bc3b3063e03ac3d687ff103a214c18783d117c614b46a6875300420adc36a8216952f0c7c062837d058e295c75142978ad61ca2127c94d064e14c44be835b0b3a167c25d84e1129a1514488809111ae1c6445788b5115a22dc45c8c4314862c7c5a0877d01d62f8c2968d4d049e1cf414b837f0f0e1e2c70c870b1b4e10d410b83af152e0c3a10bc0911222235c3c38e1905a21e3c3e88a511bde28cc187818f042e07ea14bc0eb1a9a244404880e9052e09ac5a884bf0ee61e343c288470f7e135c0ca8707022a199c0244b518db6329214bc9110122235c02e8a51108e28cc26b86db16321c0a127c719115a2c7c075852d17c6290c45c853112fa024446b8645052e25741278dab14b61ac46f742978e3222e43be809111ae2d441368a51122202441d98db507a5093e1678959058e255416880eb1a9a14c44be89110122235c354869d0d6203a44b6878f14a220043f28a3312a2093c14b4c3b86fe1ac43224c0784d61c1a5f7c6b10e822d9613586fe96b322d462189110122235c02e8a51108e28cc7418b190e092a4e58f8a9294ab077417b482f876a2d921adc35b097625342a2882f0ca61c544bc86750cde2fbc4b6482f897613844a685450142026c41189790bd215ac61d846d08d6104c2198a5486b712ec270894d0a8a14c44be809111ae22bc45a8ab715f6298c28385050e861cfc0618413092e09cc34c86a900ba25b441786290ca625b420e866b08060ff41ad44bb814202744b288b1097625e42aa85f50b86301a54cc41316b112ee4a684bb12da0c9c54c4e3b8a6225f4458896500fe01f4040855318a625a46dbc6a918592a662a489650a6225f4488809100fe01f446b80811532170c2e889690b2a138c38c8ac5115e2adc2828751082e36da54cc8b112ca028404e8ea48977253454c8e9d0a9222c44b2853112fa2444050809d012201fc03e88d70102154c2fa85c30ba225a42ca84e30e322b1445780c3156e2bec407850502161cfc43585830ea21d54244827302e212ec71d4a9986ce25342a488b112ca14c44be80a1013a01fc03e808115321c644578afb021625a42e88ea58aa617d2750c36d0e813a764a6831306660cec4aa89511d33078c1784bbd896a130437e4531814202742988e9d1d32170c2fa8ea117793a8e1d98a5a9d433a7474c807d00fe02042e2872f12d13a7e2b58c449d3b1cbc6228531014202742fc807d0102154c2ed4c53814202742fa85d118a53a663b08bcc96fb1a6c5be4e8d84da0f42680c2c705c5314e04f896494d71c54535861e80bf017c458854318a531ae351861c9883166439f4b978d522e5a616c5950e7d2fbe4b8875d153a25f242cc5c3179d20ce41287ff14b5027e42c89710876150c4b08c45106625b46328661013d20ce3358c408eb30efc36d8758852f0efc36d82b103e20a5a3a3c4130c5110ee42c89711222028404d88d70e8e25b46328c3b185a194c3398e9912a222bc4568b47163e2fbc297852b0ea210cc38484ed09d61b64232843b082620cc30f81c70ed52fbe42c89710e8e30b43298e99115a2c7c4578b4f156e2d1c3398951013a026c0718c6b06260cec5f74c6b81c625c433989510ca6319461d896d1222028404e809b012201fc03e88d7010203ac4a68121017203bc0768c6b0826340423284330a52)) (q (ReplayFast.packedGroup 6 0x23ae39b88ea9e4f287418a89de827f02cc09f4d49859e138466c48eb875223ac1e38ad708ae11646a44dff941a37fc50b4f19925a1d02475c45708b223ac78c4f25953a2842475c3a915ae23aa78cc72f07522b5c78c4f2382aa17d2114c22913cd3c860338069074d3c7e4ec837d136d3c764968a0d0d36285a78dcec10e2d3c663b285f282af26a44e78003137904fe0ab813e890312047614ad985922b62475c5f307ba17d20adc8eb0e290496092812702b6038278bc6070c753c5650c8a1713562d645094f13811602341e54f11938a13844e14f0f88b2114429a4f0d867e38aa785ca151c122842784c7531e0f282436e8a0698df31bc5048607140d3c1650b80a114193c0e17882f70686037a780cdfb13393bfe4fc89f3176a27da6f5c4911ac5069e0d385f499fb37ac3cd83bf19f9060e54e8870816b060c05a80fe9dfb284c2ca89fe9547195c03f8aa30e2d3bee0f1833d05f13be625184a70bf92b1e28c85110172150456382e29def01ac3e18ec89deb075c71d4ef3894e1f0a778c55f1dcd0b5e16b879a9db307fc76c4eef8aa216c2776c1df05f10b7e06c82de9dd719b43244ee9854a0812773c66b12493b961b989611dc71f041af4ee186e62142655c54d19553b7e15e82369dbb111c0214edb86fa0f4a76cc66d0c9925464a888b69daf1bb43758cd49dab1f1c3c5401f802e004c00a801e9da7199c4d24ed180d610bc2884c7d98fa037c03281e69d9f09e41604ecd95fa2c3a312c2f505e6243c31287c29d97110429e46e38dca1b8a734c54309c239a47534ec981aa0bca114c7170e2a3a9c2a089f304520c944d14229862608a4763c32113b108a60258b89034a03dc64980d504520af415f8cd500d611042eb84dd08ca129c2fa422980962e2407a81a51926035476380e3046e07ac11483ef0716396c4e44ec783be075c035887109be10f420f84648453012c5c480f716be0a9422084dd079611ac1148dc69d8b15245d048d38b2a161a3e1c39b073201aa010c37d00420f4417088d3041a07ec3e181d49af70df440f88c51a0a0f4c51c8b9b04da36d40a68d7a96b70f445ad82e09d87153c29a4ec1864e0c844c24ebf8cce387a75ec0731365336e3b1872681d322bc57d88a301d2336c75dc6d9185d336e1de8ddd19b62b2472440e9914622bc57d8ddd0eaa2cb42e48ac9146603a472441b1875606c212bc25700293ae618d89b298d7181c6354eb7871e0e34035447188e2294a75ac3b313a93ace48a899e9d1b09cc7464e399c72268c32f8a069c73195c33289a480bf017c71c4e4580be3912731c05f1cc539ee02f8e7a9ccf017c733400d80be0032442c05f11091aee02f86ba802b017c00a401380be004a00bc05f002d320e02f8c829903017c6404ac180be2b02026c05f00991ec602f87b080d7017c03546bd80be1af2758c2731d213a3e2708e8f1c693abe27284e714c13ab658e8a049d5717fc32b861a9d530bd40eb803e8343017c2b683431162036428b81a105ea145425381df00d53a9e2a1871498d73a3c516427d8c0231aa0f4c27d03d13a9613f82f695db017c00b8aec9d47017c0f18e1d0c5a12a47314e9f8e160c320d8c32103621c5a736c05f1cd93a76140827f05f13a565148e8b875606c229fc5350a7e156c07c4d6180be005c6b04e89816203e2741c2a704093a0602f85b30b6e01aa5eac66117a9249602f842d143e18a43168925095609fc03544c98992103c23f4e5f8ce21922542c6731509069e0ad81a69b2319ac3244cab888214d23e5c04b17cd1f0e3e587c2856f0dfc15b83d0836322e43be88ad148622bc4058afb06da0b3c5878ea11bba32ac1af835d0932052434e8787004206c46c84e478b0e160c0b98e468f2f0ee416787969cb70ee416783109c972f444d64e3b83fe08f271bc5550a6938661dc875a96e318045b84e15859e26b25e0c3151781383e71b873e94db27244cc8a6d1395380e4e481cf1331374635489c899ab017c0098cd49b7b17fc6de48798bfe21e2691cd23137136f632a86389b4f03d4070812894af295c52d4d4d80be005400b8013114d112e2258d0f88d211ac251843099c7012c1204cdf854e2df602f8b7c964f0b3c5934a6d8d5229b266cc65d1d01000e105800298271a6c6094b91863e3a8a378c67f17211a1635286848ddf1bbc04686f0990b02646e84c658e16369a47bc02711ed2c4e32f8b12886f00ec21b407385b201ca629c03919b12e8e19c8ba298970c546254c4f8662396a622c90119bd307e3008e88982f198c701490b8132242a605c03b1b7930262a58d7684cf0ffc70741b784ce06da0dfc29f037d21ce02f80150026005c4394bcd80be0054009801711512e165c28b8380be004c00b801512312d7e02f8b5e96fb00546424b598daa2b56333860716252a6600c80dc92fb0c6c6b7497986e624724bac0c506320b8a4b8c36d1c9525b618c8c0092cb170c591496186e61d024aec1e3067a0bc24acc3b31ac925560f58ad492a302e45a08116929b0b1c74a88889273036417b491190f62e0a46bc01901c122c61a1856701b2324a3d6cb47169e3852298c2c7061910ee0738114827318140d4861c814319843008b7c813f1ba43a9829100fd02761ba8c1e81370b1c09c409180360372040c3b70ea901fe2ff863a80fb06ec0f34063866e) (q (ReplayFast.packedGroup 6 0x27445098d0d13c1117625385910c4e104c329842d0cf211747bb8f4d1efe3b347be87c31e6602e42868f491e85143638a88af156e143467889e89d9b3b347b94f7f93863cf44e24f738e2e0cdc7b94f7d93a63cf44ea4f4d9e9a3d127bdc7431e7626b45cd89c09ef33cec79189ac9eef27bc79e89fa9eeb1d0c39f869d18f53dce4cf8ea7133900b6397802c98a7314c31e4f7180e62f444d74f6581d63072742c5630b61097e0a683d6805b00b4399825f00f91d9634e86fe84bf097c22ec5d11e1d097e3358679085a3c2c215862704be35243e1845d1e9203f222ec42d0cd619e46a4845d08b21d940d28f648ecb38043298f5f0e2a22d45318a3d1d09097e335876504be0aaa7b7c9cd00e626ea7b5c9cb075a276a016c45908ae00b43b28f6a84af095c0e0402d8baa00b27b1c35d02e204ca7b0ccd912fd09b6382826d0df93d7e7a189f913da15144c94f439e86278c2a389869ea30d841af828d04993c8e1be89c09e43116422b85f480fb1cbc03e4d239daa074a667c5c316e129a65348716981b02c401f4b718eaa0ee45e789cc80fb1ccc03e45d393ce174c4f74b5d947a2722588c5c312331d4436a86439872272a0c1c0131a9a21cc00a818288df0c6c17143ed93f627bc4df8b1113290fae50980dd89a62aaa059c6a912c101f603e82a101661164339851504be19cc637842908ae117422c8f1d0826194c09f82ab0bea11bc3c9876503460fac1f483ed034a0234035862501ba38047858019041208dc0e18f51111e1a243a983b9139918960ef82f08997276c7aa8a9d13c102ce339825f0ce631bc22c84510f12115c78e84130ca60aac2fa85350b1e3c8c3b283eb07d204ac05981a505e6385478584cb141a27ec4f784e11be1132e2658f4313ce174e54e89e889971c547af8d2284bf170c703407d80fa115c22884590cfa104c329825f05423844265865107c2174c09f44cb8826194c26585d38b863d8a265c45708b204fc15585f50f261d940d1808d034a037400c820484bf01f4214845708b219f41508e1101b6034c035825f0c860f8409f85d30de60a8c04281db03810f86265879284bf115c228845912323c840ed858d055617d43b283eb16b901f63fd807d0d9e0f84580825e87c301f436787890ff62c0422b84590556163c2fa8f230eca0fac00c80b30c4901f63fd84130ca601f412f85c302ae32b47b0425f88ae114422c867d0826194c15585f51e1e1d940d281571e8a3d0c12f407d886201a433e84510ca201f43c487fb08ae1164209865307c23c8400c80b301963d9c2c785c3199e30347a18b709e4324646108f230baa174c00a43e185ea0bdc79083e307c217f2103c8c51776081a7b6c3b313813dae2ea82aa9ed30dcc1b04f678a7602c45d94e15858e38527b2c33f024d3d8e6068f611ec6158c62b4f639ec2315c2d88cac9ec31d5438b84d31ebf22bc5a3820696e31c544578755168e081c269c3b913a1081e1dc82068557116422b85f2840f081c4e4425f8e2a315c45788ad168e290c155825f164e2742155cb271391097e593820796e227320bdc4310f1201a42c7815509a605ec00c8013040e097c155413f8b1e17d40bd813e9eab3d544e44f5d9e0e28f27adc9d1075a27827acc9cd075a2772785c9cf07723c2a7abc1cf137d3d561d589d89c031b543698a0e8eff0d0417942a1894e169c218428385420a7414145138a261dfc4f389ed176a27aa3bfc5131dfe1dfc79e8e01142921f65058a150c0221f27a9c61b168e225c37f4f5197762cc430f87171e9f0c6c4db4d1d9a3a27ca04dc9fb137e026c4ca42a98e6e1ccc1544f4d9e7a3af2523cb0f13a525961928a468b5b16b403542a992ca0aa27a5c9ef09c227ea7a4c33f05e10f1e0b0816305ed0aa6154842d078d3bee18588eb938a03ac4c143d98f863bea1e3c2a90c4e23ac22c845108ae19ac33c84a7078e14d41ec8d491e8f1f0c17843d987b20f6c2fd4f45938601cc4d84f438a92150c4c44f41859e3362154c73305513cee1b9836d135d3cd64e48b0f13b12af622c853494f31f0c17942a991d6169c154487d94162e5c50c42a98e5e0aa23bfc9e70efe282a289c87d10f62af445a871513da2f744fc42a987522b5c20988eb0f12114422b87fb08b2164432982a90a2619ec33786ef1e82134c5068a171356005c609817f13c21d8c2fd45138a6a16443298f3f003a0ea43298f1d1e7219cc3a986cf0a250aa647584510826164432982a9054a19446378f3b0cf63d046ff887514f23cd27a0cf1d07523ce66378f389e7723ac22c84510a6a104c2c886531e763cfe4f789fb14323cf6270854317b13cee47582a908a20a943288c6f082616441d486531e3a3ce639f88c51776186c7844f379cda0bda792ca0b1e4a2862015c3271319008601580209dc3273c50a8a191dc226f2797c4e11e5d3cd650b8a13189a26aa6a4cf351a9226ca79ac2c700e6273478889cb19b226626a4c9ad137626c44cb8d4913713b961648ee49d0b272c74289989a47348c38a89cf142a26f4164869d1dc9348e45787531016348c56c86d513953cce3e182f69e63274403989be9d7b3af44e24f2f8d3a27da6afcd5f11b92a4654888e89e5b277470489da9c07380c4d6413f827e163a795c6d318f504fe09f85148dbb285c36e8a129e5327344e48d7d139d) (ReplayFast.packedGroup 6 0x195c04f400385b2000a7a8c0171f8925e61648978815f139c0574f4d857e3ea2793c2c91ed13a5e1e68ffa9c4312247a64ce385b23c9a24ec4891d2d1036206849c80bf0a0402f48318692338a401c095012e0f5a313c0a51ea10a6639782988b4b0b8c7d687f088bf117c4f1429981ba0a6457c8fe287db0dbc0f18241047a0af4104429981ba3f8c14c8371868220c21b7c1dd1ccd0a667f180dd0ae63854662829913a224344bd89ef13f626fc4ca8545063203ac2698c1d14ae1ffc1b78371156e38841f684950b490a6614c89f519e2271214cc0dd198a1d8c80284e1053223a44ab89cb135a260c36a8545063203ac2b5872b0696266432e81f50a621ffc4018805156e2bec53187a11c42355c25d889517c61d4c2ce8626a00b27a47e88aaa853303743b182990b19295e062831914ad3f8e7f1900393963ff656d89c09fc73ff43998fe2a0030d147514fff8ade3f9a7fecd2714793fb61d68fec9ff73fbc18f89809ff30d1c6df425b8386096a7fbc34f1b7d3fd61a3872897830b3c18a8bc0998b1d8c2b78cc49f673ecc5034fed86da0b247f64ff38d523eea7f8cbff1af53fbe18a831913092f066bd8bff17813fb619580c51b87370c6bd4feb859e20943ff8b909fd30c5469c4fe7869e1ca252fc70d14be0bca7f2c9b70d3626ea06ec72f01b93f8e7008bd096b70ae45ad40dd81ba272c3998aec9fc3335400981249fbf19dc0394fdd89561b327edc02d1fb3169c2b0851081bb219433a80dc9faf303448740dd81ba1ccc03e8a9d1eb93ef60098fbc91a323444cf4fd5838609f27e9c01b01f13f461dc89c29f9f0c5c4de4fb7818e3eda771c2cf06da3a841d58ee29a2b34544fc4fcd83ca18ba7e5c99917be27027e4c9d3135e30044c24a5b93ee296c4c84fc7864227727cec4951f391a5634a81c0972b181c5ca41b191fa25ac4e481b113b13cd60bf8185024d318e6318f349f8b004c00a86a910e129e619e8a789f870cf41794fc1857e0fba7dfc9ef0a8627ea7dec015002e21c2182c63d060a1e6a1fbc34907ed3eee79d87409f7303d401f4fb7817e23da7d8c30110492cae5968b2a9e1728f4779caad1381219639788649dbf0b7c7428ef31e1921964328f0b140e1b5439b8b5c90cb3ec44324c0789ae301a432c865147a1cdc4e548658e6638020fec1fd1dbd169602e88650b493ed618d8bae84b309640e04fb393b234344e44fb18e6e2a7406e4faf953a27ea16bcced05ae1d9a0c0c18903013eb6164879a99eb2d1c5a78cf510493eae00c80de9f530cf40ef82369f4f0b740ad4fa58a821442517c685145e35e21c9c3930c493e8e4dd8373139939761a48e5c948f291c4e14fa1918a35ec31ac3b50c693e7e02382229bc7025404b83d49ac3004c6b044b3896618e2149c59f1bc50a46149875305120a4410e4f9d8932186a7cdc1f504413e6634c861c9f2f16a4256435b91721df44578afb07020d6c3a14d5195f62d1c3598d511d553e5601d80390c793e4e3748ca49f1b125c39f44bb870a12ea31ac5e90c693dde21980e30a793d562cf8e6f0e853d4e20c86b30c353d3625c8e969e7f0ecc4cd4f0b8e6e1ccc78586790e6e1ccc55e4f3d866e0ce44bf4bad9c0228f45d64f39934e2f2c5074ef78b3e16743c34e2d8ba214de2a985369b0f035417c4abd9c022bb455e4d49977a12f444c8bfd15612bb67008a3c957b272c4cc8ad5139929b618d89b090fb0dcc164835c8be7182c71641f383e6361a2d6c5a71d0916ae19289988b171d543a886d5184d144e2e18f72899738043a9445997fe3592205c43d08210fa62f983e90be90a8619f8ef68453004c57642078b5216b20aac1e51e6d00b6103866f02aa16ac103858b02aa16443998737005a102c3358abd0842104c32986731e3a21f42898f3f1e7a1cfc7a68f5f118a2eec5ff8b31128a08a2103c1550b56162c7c68a6d040e3c3c33d84590826194c39b873305422d4c6a442a19e3a31bc70087531eb63d542658f591ea60f3c15042079f1a29b40aa858b0b22104c32987330e6e3c3c7928f1d1eee1cfc1038f389f23277c1be89bc975b27344e58bad138129b639b842314d93cf679e89f69f1f26ec5cd89dc9e7b285479e89ea9f1b169c0aa4f8b93c2284c5d68a169f13010c01f853c9e432bfc38a458b8b160552378c6f1128a26ea378c9451a0e269a0aac6f11f12006c20681551e413e2639b85c31f0f1ccc5b84f8593da13844fc4f83876626ba7c0c9b1039e26727bfc0eb0a613df620f806a9ee72f3c7844f578766277a7a4c321064a266a784c8d513b93b361d989dc9ba73d5c4d54ccf955a2782613c3b313b52f1e446868a96030df442846f18e6e00b2162c9d907663c22154c38b1e190a865e386f0805b1cbc01641a7810a021c041818282f7284c09fcadb13c101f654e89c8805b00b4337802d14da19ec03e817b005a15845a9802d02f615847088a6d054216c422b87331c02069c580813e82f705ec0168a6d0cde19ec03ec3eb0b1a01f20bdc02d14da19bc33d845908a2115c154817b08b22d4a0bdc43100d20b1439986ef199e1fec0bd85f494db19d401648bb984e30d2313c3bf1bdd16360398dd288bb26e44cb88bb135d069e3c9858d0116130c0d3407d94da26b2016c02d0b5601f4335845d14221b5451e89ce88bb00b422e807c8a1b)))) (q (q (ReplayFast.packedGroup 6 0x131410484651e9a3df207fc11901fe066407b80f50ada1fec1a4804b03fa0af415282371e9a075c035803f083e11ec20541fd8e6a0f2a07fc1190ada03fc07981990cf23b7c07b80f50692012c3628283007e114c0eb845708a21e240fe8cd50dde388a141c56d0ff6066407980ff0cf62194025801d087a112c232841f0f8601ac0ef8f4d050608223fdc34901aa120e0cf8c928897115c208849b0986120a08cc19901ee03d42b683490096112c229843d08ca137c08c44d99422293c50a41198ada0d2408c8c93033e3bb208cc34901aa04648574453807e075c0fe8cd50882119426c8f468897066407b80f501e60d24025844b0232067c2298cd51dda107c01f81d703f9114e0468ea9003a107c1048f4d00d5112e0cc8edf01fe19e422880f70ada0d240258c9301aa42bc20f8c0d03ae07f466a85d7089506662b6819901b2145c74284a714f106662b68349009606640d28be6833303fc33d86790ca603cc2b680e30692012c0c281991926035485780690ff610cc22988b11902174c7928e691f5d22c60c385f48ff7061485787fb181a107c26f84648ff7061485781870cf2007422544a389c613844f8444b89be11943fd85f487db075c1ce8f0281ff03cc2b68349009603fc04580f703320fb445884a3003a112a251c56d069203fc0cc8c9301aa03dc079804b0116389480681df09be01aa07fc56d069203fc0d28c9281ff03cc2b683490096036406580d502322da460684a308d210f407f4b69803a075c1b78b69002a03fc2208d0e8947303420f87c300d60afc81d40f38ada0d240258673215a03cc66a8443215611ac06584c716c603fa079c6730692012c77a856d01e606140cc8083192610fc06a846b08d2128c857c7c31f8201aa856c201057a08fa1ecc3d908562a9281dd03b16bf023404482bd047e2d7c1f750ab8692012c649846b08d2067c2518eed8f863bb40354bb986660b3405d82e4850f2d1c13e81c90d0a2bec3008c5f17723e7416d8385104a1e2c6728d62801f06a4143826903f6003c15d48f791ee1422018c37d057200c41e84d1186fa0ecc5cd8d7b1a22232a854c32b07663fc45c850a78a823b9a852c9d50a86274a851cd2116b9428618f89929def079431546838cda38720a1c16702861a0a724c98312ea26b2450c017002600544504ddd93360cec4c246818d5e1a020f8c2b903e21a0c1ea43f783320fda418cddd1dee39220ddc8310376082284fc6010cc22f6a84ec31b21390d860998360a13b0b1c7474397807600dc1cb892ea1371a8415a86fea13300ec01b8e69125d24d649a8a9513510dae025900e842f378c10b8a5106d60f427cfc2b91f3d425e71c8716a12b254c2d1894ea1271aa44d54ea580be3a92848ca0d16de284a7bfc9fb132a26fc1998f7ea107338c50e89bc973b0c6c193898096ab0d245aa4abf957e1c5a538d0831395099e1338a710939103e2078b9ca11f35f44db508d942e1804506508b887e1042844c661136d421e0f28d089d2b3a544e54b998ac62e6217cc0d905f142161a18ea29d2b24044b789db1d2a284a841c9b906e6284a840ca0d137e313c4d5507f9d821c6283ec66114192c1e34d8b070e2941ee1be8a68a0ef10fc2315047858e0df483b4b7386fa411a3a2c37d0e8a0b1c18a8b72a0f315a4810507796e61d125cbc663172d41d61b6846188c21ffa839c56515c541c61858b331db540be2b2902e950f19d45434c7d98fa243a837cd1f0ea5416682c89d29e3f0d1c6cd462187662782266c4cd09a2191a2f0c73f0e861aa478f42a38bc2178c391429f853e0a8c32442dd9776188416e879ea0db1d8c477505f93c20ecc82f4ca995f632a23d8ccdf16be1ec432440418082010c326506b9d9a1d4a834c2c7136d419e3268647054e1bca832c6d313d5337e3268cdf0c8d0496025834f0249418e4ba905c85331cdc14c505da09e2652819d03320b94186303868aa0bf0f7c50b5013a0261d5282eca9d13b5416e80984caa0b327544c2821989c2086282bc87315b62f3282aca571329414e4e489cb153a2742828d0490c5212840354faf9f5e27d24bac2c712e9413e4c78a9d1319404e61383b32025413680989daa09706cc1e950498c5a09fc3145047858e0c54815504580ce01943665043920a24fc4b98a52a08323f449b896b14a540fe25586caa07b26fc16389bf12da265281dc209047d40e60628116a06f0c2c60e8f6c9b470d3c6d150358cee0d1480750338766132a5d7c315175d40c62ac902f8cf61c8a816c34f0aba2dea815cb730e8536fe1a68dbea0530b4c3b75027955a274a5a5c4e11695409603380650d95400633b9000875f39b473d82f303ca035403542b3875e0acc1ea50238f021e1c02381cb044540861a788bca03f26e44db8a9d137d40762b88fe78cf63f9a80dc43308c540661638e0ea02f0fe414e83f29f5f3ebc4f950158ad622f2809ca9d13b1404633c8ea2a01f078c1b7900d848208f414d8208a0170bc40f282a0a0132c5c4cd5007869619ec3954ffb857e07844184fe38be21e620cdc56d033617da7e2c4c1096a1c0a7d4c0c70a0d39266ee8e4894af0b1c52b4b178cba3132469c4e311a502be16680ae91e72c5c4794c859b5a32125e0c3b3178136d604b8db4992b36b464a4e9586423a52267cdad099d060e00b81829ed3) (ReplayFast.packedGroup 6 0xc940fa8bcb03e6145c38586090ee60c343b7886f0146241c2e744eb83ea145a21ac04100fe08a401e8d610cbe1c5445a8a63002a005c0098043103200cc66a84350ea61d5459686e9097e17342e4801f1c5a216a21ac03d1ac201fc114865f002e00540098819006607d41df83c10a2e12fa155c04100fe08a401e8d610cbe1c544568a43116a298c00b8015002620640de8033064a07d428b82ab0e160b1c16782d305a22f2c6b788610dd20aa444984350ede12fc1e080e7061d10d600b8013002a0aac03f8229007a35840fa865f00821c5445a8a630e1618f40218cd5086a29fc00f42ab80fe08a401e8d610cbe010438a88b514c622b40fa8517064a0aac52188af002e00540098819037a00cc41289651cee182c30483bf09d612fc280876e8a2f2d5c37384bd0c7d140600f803d1ac201fc114865f00821c544568a4303ea0c9418680e51126154471144eb9cee17cc6a584be88d31c34384865f17961d3c4b242ab8e12010403f8229007a358432f8715116a298c00b8015002620640de82ab003e352c27684eb16c217342918c528557005400b80130086335453f423b8cbe31320f9c8ad148607d419288b514c6197c31d870b061a0c240ba86090c7e07bc58680eb01da10dc3b3886303e5082600a80170026240c3a941a7865a35ea01ec03d20ae19cc714403d807a007c00a80170026010c66a8b7d0aa614f42e18a850a2d00f600b8015002600f445381a710e62d842e28e32834f005400b8013007a229c396804316fa19cc379864a807b005400b801300862df439d803d034e19cc32586cf0ea217342e58017002a004c438807f045201044be88b51886206401986611ea228c437e86ff0922135c58c8880807b082433c807f045201044be88b5188622bc5a78015002e004c0218b7d114238942e2885b1bda22ac01e82ad0de61b4c32587650cb621ca104c20910e61ccc6e18968841319e4714403d802e0054009803d16fa08fc11d8313067a0d240e18d6f11260b1c60041838f4214aa03fc013002a005c481893d0ad61d8c3918183003e15ac3b180150026005c5a9890319b635bc189834b069a358444980eb0ca6005c00a801317f619d4439887103ea253403f41838ab2005c44e4125858e42a2090c3b3062a0b1c1044041824a04842a08015002e004c021803d0a020aac38f8469187a10b40208182855704840928541002e00540098a8717f6069c2a0812502421cbc00b801500261c8c66a804314fe176c155493d955a2f32155c5b505561442280c121024a150446d88c30a022f3455d81828a03048409288db15b621ca10ecbff103e0f52092c1210a82005400b8013007a3354455893d003e15144498125024e3f840d28f1f17122f32092c0150026005c09088ab127a007c2a28893024a0c4c1a68347069e2f346b78d61058e0ae45c586750cde21c443981cf03ea17fc10e87d5168e2d3c2804b8b8242005400b8013115624f400f854511260d3c1a68bcd007a010c2a08d0f195e2e2614c8e4312d124f600b8541113b004c00a8bb290db137c49e4121802a004c00b85410086335429d81208a2f2d844394121845221b400a8013002e04942a08043007a335400f85430a8e22ac44985171ade048438b8b89034a22bc45a8d61176e2d1c5a78a630172035c5c582c708d2119417284df0386073c0358fbd0cd634244398b171141145e00b801500263a1406c85910b6a145c6a6842d185221c2090cbcd0452007c2a38893002a005c0098543115621b40928541007a3354163871711721df444e8121031a35dc6a683b31db5227605c8a6920f622725c5c413085a321c438486d90da0c845e6486d802a005c009832510da0c9c18d8c109713150400b8015002600f466a801f0a8e2e244494125971621cc092865b045104965c588730ca6150400a80170026010c01e8cd50caa19747de886d08d211ac2169035115604944498545003e0a8c7c44e29802e004c00a80409717004c5be8015002e010c329864c92fb1c6438a86530626005c00a8013007a2df4192886d047a2e2c4be4e2596fa28fc3a888730d9e192a711c015002e004c0218cd50a76007a6e1c5c516c13046449803f1add2ce62a98b3882c7058c2e042a78b66304200ec4451a1e0074323864d1bd20036153800c8a6714cc0c38cde9b3f0d145744d19888a300c6cf84c720cd32be6618ca39d06193236fc4730dbe1a22636c76318d92bfe57f871687270cf41c94007800e0294469886b193312e423c4c7d9c2e38a25d4c5611c212da64a487351e11243e48780b118f9189631284a313c529e63678f0a91630ee47b647fb93fa28143518a008f1324a44f8445f88be0c3a377c3b313ad18962518ca28a7f27842ca89d2837706ec4fd440b858e102a23dc9791e462472229c73f0e8612340a38eb088a31d74817444b903e2ffc4a48ce9206d102e1b48d1917510fb60c38e888797189403540618d560182152c1cf0cc61aa470b428387fa10e211bc5d71d9508261be8dc283fb10a428d41bb938a3b8c4ea4199887e108c233411980d6221464c403f8ada00fa07fc349009606ec11f403f807e32ba079ca9d13f900fe2b681991dbe03d407b87fb01fe0fb401f843d0a7e15b407981991dbe1fec07f80f507da00fc21e839d01ee012c08c8cd5057a1d8472e4119811a)) (q (ReplayFast.packedGroup 6 0x392a618c299184717446f44b058ec62c1414c4c11853230062b58e4c97f31d744774be3888e191a5e6c99719b226ea5dbc2c717670ca468842a5865228ec1be82a511892e9e4dc807313952e2e82689e0971326447b0898e970f26744f58cd913d111ce74b8fef135d010e33b804288e311cc2384b838b722b025bec9ff09c627a25bac9d7075a271a05bc0b701052da672489c295c327d42e289fe924324844fe44d18ab219bc2228d9909a2126a41fc4b904961f9441f807b0b92388253fc56d0be929f60d2856d0bf92876651864692fb0d0c6c3496d873a25a63b0874c929b1b3c5e8479781d60c8c3cb8be285870d140f18683048209ec0f182c2927b3f441ef40cf819e020a487c6c31ded240e1a3856f1b4922ae33b900f04ea193a454c3f307f20a7416048a78ce2368a450c2430d2d1e4e28887930b1d22762b289248daf334439f44b38caa1b5c25986fc912717fc30281fa802b207c46282b70bd20052440c9b5135e390c4d948739252312c4eb44158ed6105452848718daa21be377875281a3158423285151ab2034404147b1853227a44ff87fd0e623bf23cac2c712d91ba65b08a128dc31ba41dd875289931ccc26486968bcb182437042038406308c3244533888e218a24dc53b0a6614d2232ce811da105f60be85f48863429c05843998c5618a40f2842f00d509e606d85b70a29079e3698990837f129436440b19ebe1ec42a0853b0a6a061c2e880f910de19cc7af85410f6214ec00d80b10f2a00640df853b009a14d40c3801b0162006440c85c31fae0bdc1aa81e700d209e421884650bc617945fc41bf809a14d429d81871032170c7eb835505d63ccc1c5839916e23b5c3288205037e023434b849b081a1192437c5410f623d7c431c5350a76061c43047959ebe15043d8853b0a6a061c3ca88198cd621823cac7951ebe15043d8853b0a6a061c40c867310c1206600c8355121d1e5600c8f5f0a821ec429d8535030e206402688610cd6218c43784a90f2921be0588f3290c709fc0f34861899a337a40cc33d01be2064362885b8cda3a8a40ccf5f0a821ec429d8535030e3b5c5d347b1888a3d7a379c66113f91af66d688fc8d27061c5f344558dd61bb400943c5878a004a112ca050b8a27ea06fc03f01bd05fe03582bf1cb9037e1ce833d0ec2037c5c382f1019e1af4398867308aa05fc1f882bd044a0f2632483c90de505fe0bf8f130f6111561fc83f3044a390432440df873a0cf4179808501be1cb422a866d191911561ce833d0e5a0bcc7518c8d01bd0f2e727802b0e31021619e8087095212842558819010a0e741e582f0810b021c25484ab10322a9419e808503fe075c0e086c50d261444339823d08aa192a40cc0d30a31021604384a9094202121e5c1d7010b422c041c0830109021e19e8c770f860f2a042c087010a004a3fbc92f12c623d44fd89c501d227c2395ca03139e27e4391c5c518711c7e75689fa8d4f41d4666463d834a15b45aa45f393da165450145ed83ea2cda2a8c76115820fca29bcafb0cca28cc52886b30e7e14ae2488c5c8a4f27f433189a08a3f283433189aa8a03151c61842fb859e271207ac5110a2a10a406d806a801b03d400689c10e6a1cc439b89dd13c2275c2808c3505f6164429f89d90abe30dc6be4501801a270439b89d70e6a277407a88c5166228b47b98c3f13b6170c6f489d485f7278461a859118e614fa006c0f50a0228ac51687190e2e24544ec89db0a82194c4cd82fb13aa2d8c2228a851db2003429a45018772256c49388ed07be2774396873313c203a44eb4449948630e42928c1c85f714742a08ee72149095e5708c1c81eb03d4128c7330e6e22c483740f593ae03d44f0873111621cc44e0872d163a275461c85c31bd23cb207aca1d1e923b0418289d913ae256c49388ed04ae09444ee8735138203d4074871481eb3b0450e8f49060a276412889dd0e6a1cec0d080f5214909467a4825105f60f7a128c73b13ae094435181a113a614fc1d3c4e31c1d095e7a48a1d1d82194c842866113b10946303860113b62764336908481eb3b042ab83131d8228747a4850104a21ce473085350a72111c22480f501ee22a40eb81ff04ad09465a485d101ea03dc29a8edd0892075c0ff81c100260bd4178825101aa0e9a280c8b1086b349c3a943058cf24212155c037007214c2114c67916e908260e785b51aee144405c84130fed07be1a087630e5506f62e28c3f16d106e633a88c3085a2a1c722846d0bda364a051c5470e3101fe37c83d68087155461e404186822aea01ec4a90a21007e28f89e6802f1674353873e802b1a045284013802a004c39a86f2802b007c5c188728027005c00a801310c20ee4104403385ca0b840a782730371007e03f8229007a35840198bcd066e197c020871d115a290c45a8a63002a005c009804319aa07d41d9830f178a1c2c46a863d0b86149c29b801e8067005c0098015006629f44534033886a005400b8013055622ac020807f045200f46b0865f0e2a22b452188b514c622bc55b8819037a00cc05187530eaa2cb4374832503ea259418784690e160b4c1688c65060a05dc1fe84370ee6141443785950b9d028e5b08435002a005c00982ab1156010403f8229007a358432f8715115a290c45a8a63115e2adc40c81bd00661d3c0bc81ef077e) (q (ReplayFast.packedGroup 6 0x15644cc8e031c2a198c26889830ab226b419789d10d5207bc03b88e912ae248c39f83e1118a0e0c1c28bbb0fea188c30e82e50176041472981eb0f0e123c60286cf1c79134603b8c37133215644d681ef1c2a0c5c6d089c11c5a27442688f7913920f846e6c1c31b9938b603b875d1c59156603b8f1f1c8215641a0872d11620f7c4e64e418ac215641a083451c8a0c4c4e881b91332270415c898309e607bc4e48dd10cc6318c46288c711962eec5ff8c430efa3f2c62e8191096e22c464284d503de01dc2478b9718061c2c77d45b18762063c1ea455991b601da0f7c1ef138616444748957124639043ae876313a222c44e085b1135a048405c8ba91c5e15644e345b180ee07bc4e185611c9216442d8856103720072724ce410ec622c44e283df139a06f439989c69c8323bc03b4e338ebe38b62b28bfa96430d2c46d41ef80ee2c843378f1f0ad630f44c18e4d03de274468888b10b2a271c55d89c511d61514714c9c100ee23a44ab89231912368c7858e7914661b3c0fc801496d300545194b2180ee19bc47bc07711ee41b44e048f78ad630f447b89d095a7172c5904abb888a174429a48f7879a26b403b88e912ae248c45886dd03d62b4a2accb1d138901de8018e0500ed082647489571246270445886dc80fb153c3944077939601f44e889cb0daa01dc779856113922d4c4d68e1515760c4c1a58209133101de03b89830532272c4e189c709c627242ff85590a8223dc4d68e150f361fc43ca8b691c0631b433d8f79187a274247bcb531ff915664e58299138e01dc4e489c3130623dc36a85591e1523de4e584e30bfe255c49189ad1c2a38a4062879b0e1e165c42487f10f2a23dc48c80e50af202ba2acc56b0ab138a64d68e15018a1e6c424850680ef272c801834d0ae201da712c5690e5118de3858637061933d60e48cf5171d388e2a189c4851713041458ac88ab30d0403b401d8ab22b8c0268d29180619bc222801d0bc63b0a03bcabb00fa2742003c4e30b0a160c003813100ee11e2707c5d901ee2ce2061c0c315892e1671a88af15f616747c68b84802f17a400b87870c6a1b8c3a94a539aa23da452943798d5a0de40e88e13148132261db8c889b471b6c1da87529b330cb45158afd1475350e16680bf05c933d6384870d19e9344e3e881fa882b34fc30e861b03921052210c4210a21314e35d83988f8325843e0887c96071534492472b888a154c43146479606314c3298b030e56350c323472b9606344c1ab8733088a1caa689cb0319fe2852581c9cf0e6a1cdc50a8a03160630fc4fc4b03939e1cd450a8bcf160615344e787310b8631545088f251a26194c4924d13939e1cd450a873114321a7439b8a030b8614d42198ab111062bec4468c87972a15dc39f4b03939e1cdc5018735142a1cc450c89ed0be630d427188c5117e2ff461f89f9179e0f7c2e18735142a37a42a98a110a6a181c219879b06022c0a0f8c31d03e12cae6898b2a8dbb0c5436e4b07858e41c2259c5ff09651b7e32d8c8680630ca4018440b862a102a09bc661160d03e630386de81a7195404f408381a6020a070c1370105033606680828197032c041401b8036038200cc01901f1365e4d085951339364e29f89d69b0f11042ad853c9b0b0c7c06290469aef138c2c9848f17b135be4fd8d619b86284a6accaad13ae327c4ea4d4d869609da461cf83118534de81e89ee913b16dc33b889c99ab26d403989c684b7096c2854b818172241a0c1cb1d155627d204dc625140a27bc04d899513f6201407585450b8a060a461cd470ea516de2b585b70cea2bda455c675113916de35b88ab0d761a6439988c30e6a16da461c42d118615945c083508b6f14344588f4519aa334477e40d18b6e0342688c931130a0c8c4cd48ab8e6a22aa684c5c51d691c862fa87210bf122ae4558cdf8ac206e2455c6b70e661a644558cdf202922ae1a281e3115504165ff87d70646087c082830c99bf0d04458850d19aa3374802859519e2271a66ecefd13d1335639f87531196349c3be86d5139625c44d2429d87f20a741f94cd18daa3c2a651c03f129d321e32e901113512b764788b7715ba3a9a629ccf1142104ee09d80828ef713842a1877b1c6930961d989d2979313842a18a92970b150c2708bc91c692de6211907694ff069453f4b0580261bac5c244f78e121cfc27b861a9553019444281e10cf218aa14ec29d1d9d293616385ff062e196466e479383ea0c5c32c8a4c89a30c7426846dd9fe23592325c2c7039e34da268c37d058e3092240c66f09a10f865bc82e0846335ec1be8aa8840319bc6cb413d8cf61cbc5828f1d027a0f8418983450696407c1638ba91fb2080405c84131f5e08c439b847a87c32c142b0872884633c746378a17141a1b745098655179e219c2918df08403169c2b085d11b462acc240413d960a159409e8b0510960d2c7268c3717523f642d38d8507c2144c2c7413d960a212c33882010462004c324864703fe10fc041813d0b4e17543c942318886192c11884dd08d508061008e5e986f15a41a7884a960b0a645828c11869e15bc42544d189a22d8a582cc110e6e1cbc5828c311e3a314c6438c3718c9321e84689d11e9627ec7f589e0986f385461b8f0b018a347c195847a98cb274c4e1906517a1314e0f3898317a2261261bc9af1a8a) (ReplayFast.packedGroup 6 0x1dc121850d116210d41b685b11a1a26922d8c2b91b0511767fc845d1b360c4c4bc834d0b6231440f5873500ee3cc40398c051e76265c15c88cd166631e22d8c979069a1b3c39a85b088bb25e41a6873508b925e633a88d8920728f403b48bb8d721aec3e1877f819e1dfa14dc29b07dd21be52688828df317144eb4569993e27ea266c07300ed0e6604680890bb50d361cc84f3069a13346df839909e60d340188ff70ad23c7c43787370b633dc403b456985323612266c571140a0a6439b8f1f1fce3cc21ccc675198a0e642b8867512490e660189026869b0e647fc84cd0b2a30fc1a685711fce36fc45d434d8ae615c433a8da11b4a3f9c1a68881133e258c47a892f176e2752266c0310cea33146674399806219d4662906a869b111468c9067023a13346c342a58dde2c6a0c8c3450c9d063e2b28ee680ff231416783b917fe0c22018ce011baa1b4c7198a1700fe00c48328e25186e15a41a689a70b62347c15283991a4100c66ea818f0e521b4c7198a17032201fc0c785b105b23dbc39b8e2d0b2a269c1a68d1f1d9a00c22d8cdd51fea35121ccc07f1baa331468f86d31c66285c4b98905127e3804367890318a235140f58ecd0db9064603f834f1c02212c0c7c57100ff1b4c700807f031e30044d3418f9baa1b4c03f83711a3e079c19a818f20ca38cc50b8973120a24fc36c86db1d9a00545ff8191103a2bec2f486811e120e646ed9042873317240738a01183a2e620c8cdd51c021b4c03f83711a3e38cc50b86cf12e201dc39b8e2d11aa17144fb8d810039005619a82b9103e00542d88a3280ff063c83286d303ce38cc50b86d90db6351406281910b2a280439b80771f4601fc68f83991e3a04f44bc832f134d0e663b18a831edd01fe16480c506562c544bc8b4f103a01fa0c8c18f20ca079c6a280c50da638cc50b8973120a24fc0c881211a3d06466a28191031e419436981e71c66285c70087630ad62a2478e8d210e7e073c46287f50f2906460c7906503ce1b4c7198a17134e06446368d1e832303144b98905127e04820c7c6d303ce38cc50b8973120a24fc6ea81050ac2347c3948313031e06446a28f8f11961df41d9812118b2040c76d41919baa380436981051a3e15843948345134e0ae4766818f0626079c7198a170d9e19240f58cdf1e3a348439f8663118a042646587d717fe1df45f4830f02120f520c7cdd50da615843948313020a347c27981e71c66285c36c86db031e0d1476689a70572064440e8afb0df20e645d48ddb86fe376a1ccc14107021d0478c869907312ea64b989051c06358a37cc6af0b321d04500873718f5064615b83d1032216c48218c7b0b321cdc500418f9baa1b4c2b087290626041468f81e71c66285c36c86db1a8a0df471e88cb0efa01fc37c8e2d0b32063c2cd904307660ada0c7c3b7031e3b6a37ccba9017225e45cc407f8df21abc358807f0322063c8214e3d8da638cc50b837d1c0228e478c86991b9d38ce5fc8e009c5b1b4c5004e298ac22d4a701c081208537563378e0099f70dcc4ba4c838da6307a520c3831baa384a317c39d053a0bc2313c3b519f516fe06480050c4d09464ea8251037a275a287cc830746320c0f282f7190607942df88850a1e18ba356c6ad148120662228de90bb220626ebcd350ab603dc40c85349b6322143a64a99915a2c7c280c5c50a010a5e1a888c30cde0a5a532cf830ea529665328a5884a7094c34b409181222a647b34827904e285a6c2ce0111762ab46c948bb8996309c1d98ecd11764022674c2c7076636c451c445d80ee3cc40398f3b08b920ce274883299cf1aa47504b0f8b2a2c3a655c98b018a27925fdd01f136e1aa46558fbb0aa62fec2a989b7203e265c3318953123e23944de8abb136a03a46734cab936e265c33188c5166232ac2a087150aaa26f2655c8c5166226dc4cb86631bae232c3be901f132e25c44d78bfb8ec62fea602c073135d2e6639b807696af175c6554b21876e412a53ac59b14e92c2e7408b9895e30b1c585897491ef175c62a48c18bae1764009453b8a7614d407b88608e8b173474946e78f0e01840e8862282df2d5c373816e8e4b06cc0ca45598e2a2bf425d450386360b1c73b44d1858e0c6c1c288c115fd069e1d981a68103172404043e18bfe2d1c57d8825164a0b6c3a0431f80ee273c19089c100ee273c18d83270b5626b401f898285bb186428141ef89ae1c1a05dc9c5187e273203bc0770cde02ec47b8af10ec602ea092c7631a5102ee0928077138223644e882dd116237644c180bb138607bc03b8dd11b0a00744d642dd8176270c0928983138a151447588d913a2270418f88b11c5108263ae8724824b01dc0928f1f1359049609289d10ae230f2092c2c705b202ec4e181ef00ee18cc4748957124604944e48dd109a227047bc831514760a943a283e1118a231c57d80bf1f6e07245ff8c430ab23c4416e86151a7e39ac3e681fb041115664e08315058e15744588d3889a3368403b412580ee368416382d90176270c0f789c11ef20c543a183e1118a070c426862d082604942a0855d17ba2712092c1ef138223a44ab892320422edc4cc40bb8176270426889830ab226b40f788e912ae248c71689d1024a252462d8ce913892bde2e18c54817701dc7198077017619a4082c56115ed02ee03b8b211392)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15f43e482c9104a000c2e04133815a13cc57d83730e86258424c8d57021a2d3c09981b7004e09c41988d7f1ac509c609981b715f6258435483730e86355c428880b04e104ce1ab82d915f6090c4b086990d5202b4505822902ad02b657d810d04860d8448489ed10621f743d984bb08de0dcc3a1896110162d3c1648003015a04cc173436188de2bec4b086a91aae0dcc4288743101606dc0018271815a0524793835f03560abc3f040ad804e2bec4b086a906e61d0c24c8d5710a2043440582c90ee21e3c13887b90f921f9441281d506be02b40d58f62836f2bec1b9874312c212646ab8851021a202c5a782c918c20b9c199802502a21dc43c787b90f4a1f942df813389f202fc412813307760ef40db8360826721f456c8133036d11be57d837304861d0c4b084991aae2144086880b169e0b242b9810b0b3617cc478892b0ee21e3c3c587a50fca000c2378c6105ce0ccc2df446f95f60dcc3a1859b12c21264086880b059211bc327435f86e60b241af8f27051a334a327c271104916de4a18909146915e62ca89e688df15f467281ab1e4d09c61388ed50b810ca61a5864e84870ca43b182430ac21c9c1a5807288171d8c5434329848615840648b4f15f62584354869913b20ca4189864f00e50ca616c8a7b038618ac33b8c04826701d409942438816090c194440b8652032457d80b3053218cc5a78afb06e6276467589610d3218ac0e18c6106264052194c0c915f61cec1948d9318550ca6836832919e227fa194c0c905b20d5c19489d318da3d12194cafb06e6042a128c7290a2a0c4c43b40c995f62e6c40583ad15b2052451c849910fa0b246b9810d169e0dcc1288025014a1e3c3c587870fca1e8c3d9832918c20cac0648b0f09f204cc03a81b710490ca65cd81491602334c03a86db026615e43ab425185c60b9c194802703561e3c51d8250821b102c4af810d12ee2d3c57d89610d321aa44b5846f14f6070c7ef862a88df0c5c18c894f20f2252a086cb4f06e60b2408680b908dd15be44d881e821b102c4af8afb06e61d0c2c8810c88172bec61584f3169e16544b385b712ee0a6420580c5129615bc34b896b204201ca34bcb4f15f60b6434b894f062e244a34bc671198a3fca205c4f3053201c4037806d00a60254027805106e60b2417182e7062633ec4a5856f1b4a41040e7894f0ce23314205895a8b6f2d3c1b982c90b6e13e423745b78b6e0b241b98595169e1a5c05f846e8d2f0b244128afb12c201bc036804f10161a5c3db87e1026606dc7934697859220940288b4f06e61f1c2e0831b18c1170630b87748b6f2bec2ca896100de01b4027880b169e0dcc164833107720b8c43e8ad9017e13e409988250f721f8c0db4401880234ba2d8c59b15fd163603480650b811236528848d092e391c285456986da2bfa00ccc55151a061c00c45198e2a143654f8706890f19ac432444f81722b12177c42d0a1e146406d888505de1d3216ac605053f0b543cd42518f9207520fcc6010f1e1e2c3f2876f07fe1da460f401d839e199c198801d0d5a09ac7299022803b1e3c3c588170f0a3e7c1c44015889e00c4399844f0db21b6c01886cf053e080c78f801d078e19bc12880150213188438f4015890e19240f58d1103f227cc47a8963125e267c4c489f10d520ae433183b3185a042400a41f99a22322428689330dde262c3c4854503f223e44b38b688a1b171439a8948890f274c4f18e4313c9113e14f82031e3e00741e38197832e3562221c9d50df2416210cc921131a08644f9429f878e162c10185d3078e2e2c14c8443089e3bf44d289ff120225bc49d8a070cc617242e386a905da231446388bf109a310c3f38bdf18ba1b6c5648a331086135c20c848711a62df414f444f84060f1c56d8b8a888705ec1e3c56b16a50d364908ae10b8a2a7450242ed953a1aa477e873e82e31614354873f118a21343a887550eb21b640b88a3310760a7c244841708f10a7e5cb850b014a34fa14bc3b900ed080e33a815d06e20574121815d20da05743b1897904060d340188cef052e26d464f89b2852f01cc03b862500620b1c5c48297133e27d466c89f6852f0b1c3d88c9f134233645004243a0da0a62101c15d040619d41a0836f048616dc315862903ca10ac21187c30efe01aa121c67506820dbc6d28caf087e113c45d8ab88407080c836815c84071cd40ddc58d00ed057603f845d052e01cc03b87370e6a25e403f845d06a215ac6d281ba80ff01fc018815d032f1cdc481415d80fe25e422e804d02ba065c0ddcd851f15065e33a8d1882c715a4502415d80fe00c40ae87531a121bba0aec07f1ee50386500859513d501fe33a82430e6a01fc0ee862b04061aec58283c7032e038453c8cc281c319d40ee862d00ee40542268e570e4101fe33a89790e6a22c403b845d009a15ac2368243202a1ccc657843f088a110c0ae820505ee058c0f2812b00d6038400986ed053e314426481eb0d3206ec03f8a0505d7390c4f0407f9a2201fc3538d9280ff344403f873e840b0bb406786bb0c55058e05b80fd0112081453c8d9082bb0bac0b1862d0c56113435d815d15ae1c82236c4df085611b2206cc9b13c5090e39a845d12f216dc33a8629081a10ac0268077048622c421a894d0d2e1324261856b08d5103614c840d0e6a090c53c86968487) (ReplayFast.packedGroup 6 0x1a6c70f464f8082253c2b8896f0ce61922316c0e3167117ce1d186f88b830e8c020894f012e026432d8a2d115e22d40568c4312a61c1c34c86a912d619e470e43f780960d240d2863d17ce061c0c28b0b057e0fda2dfcc450ae30e8c04b80990ae1168e1c58fc28ae31b5432d8aa1145914f61d18093012a15c21d1c31b064e0c844a9894b12b60104651411b8d8225b203fc03f129501060208977064a01b4037805100e2013c029807f188a01044bb865f0ef201b4037805100e2013c029807f188a025c049804112ee197c7cd4041874625ec038806f00da014c02780510ad6046c4a9873100821cb4821850f91620f7a237cdc318890e8e036806f00a201c4027805300fe3114105873b0236254c2b58015153a06e44b5430186fa200a08dc06d00de0144038804f00a601fc622865d012e026408d87d71132205208dc06d00de0144038804f00a601fc622809701260c5c7cd407f860201fc4bb811b03860144029806d00de01c402790410cca0c942f9407f80fe0144029806d00de01c402783012082046c0e183a30cc60144038805300de013c0369043012e026469887d7113200c434d870087470c4c6cd832312950c06105830112ee063c10143018cd60c942df411b8236254c180897706620144038805300de013c036807f20861ab4329866b00e201bc0368053009e014482085a316ce37ea180c07f0236254c028807100a601bc027806d20860e8c44c8bbb1bf625ac334862d041610b410142f58e6e259a08dc07f023625dc18082f505ee0c4c1a0836712b6200c4108c4307450c0608d89770602252c23785410a1e0d0442a450f80fe0e8c44f877d12b60cd437c446f823625dc03f846f07470144038805300de013c036904300620e8a237c301129602e4049809511321ebc19181168747025c04c8703146e1a6434d86530c5625aa180c11b1e3e25da08dc05100a601b40378071009e1704820866500fe0e8c4bd811b0602410c5e1846f11720d9c3be82f101720c4c287853c8b830e8c4bd830100a201c4029806f009e01b403f90430b82399c18985be8b83025c04c86530d3a1462287c093012a0c4c19f8719168a252a1d2c0db0a1e36c21d1c3a5023602e4180805100e2014c037804f00da024c04a83a320822f0c45b88b916821df408b894b09f20bc419f853d8df2256a27cc367073a200c4ad43a586260cdc178839d12b50e8e05c8093012a1c6445b8b41022e252c06a88850cd618aa08dc30109f2252c19d811b12f63a1c17b895b06ce0e8c1d28803103e2cc46b8871d12d6194c08c411b89f2252c19d830100fe1c644578afb00a201c4029806f009e01b408d904289f30c0427c895b066e170438c44f9867e0bd2237cc7f0e290c06192871100a201c4029806f009e01b403f9043012e024c04a84f9017211bc4b1853d12f6193c82086650c0235c445788b5116e22e45868b410efa0884180894b0162362c087430188de258c2a08097012a03644af8abb12ce138c41282cf0602255c1ea8dc712b5193e218866b01aa243c08c453d89f211bc4b185410e2214f41f680b08adf1764744453d9576259c028807100a601bc027806d00fe410c06c895f0b2a199c34e8c1889f3199c03f84f912f60bdc1b3839d12b615bc40144f980a201c4029806f009e01b48218717115e2bec08dc2f706ce214203fc11b0d2e01fc327837112ee025c049853d0e2a22d46218b0d09f219240f58325044114f62a089770a7a1cac4b1846f0a8e252c0fec33f1c561f0c2d981fc8a7b15044bb895f0162150c4b1844516c6383c4308ed70a79193e03f86970236199c1b889768ae303ac08a407f8236256c03f8977066e15c42df896a8b8322e43be86f88b7f025c04c86670c9e24540e188b50c56310c363457192b601fc4bb86650b7d01fe34b895b0236082c2b885c10cc625ac66f807e8b83256c2e086f98766378a356c3310cce245435688b503d6310c27c86488d5b025c049833119711a9e1988d708d2f254c105873500e6255a327c6670be71c5c54d8d308ae30c4c19a87290ae2252a2e0c11b012e024c40f88210fae310c1108955146d16fe19b8097012a1c5c45c877d07660f5208dc11b0cde0c944bb411b823619bc4bb44f98d9e28da08dc4f9116a2c3408d44f980a2014c036806f00e2013c3358d712081046e33586530416425469881c30236194c17b83670e6a255c399872d059e259c4bd83b90e2e35b457f411b8ca619ac028805300da01bc038804f2082046c1b384f90e66259c39a89570e5a0ee4167897b0e2e35b460c411b8ca634c40e1866b04164254028805300da01bc038804f20820bc427c85bf08de258c08d80d907db2a341f68c54823711bc4b187110162046c69a45bf8172194c049809501321c6c45a88b718862d0408b894b067e31744ad457d8e5a25ea27cc72d0d5225ea237c5470a86257c06c894a877724cc64f892e86c3172c2e389f086bf2c6415d4271867a2cfa114c2bf00d506de0358e8116690346314862b085e07640f080d100d504ce2b185571f0904362b68122815b090c086880b169e2bec1b982c912c21d0c4288d570d32126435480ad09e604cc2cd81b718c20b9c01287710f1e1e943f285bf06660cbc5058229135106de099880b15f60dcc4288d570e86258424c810d0b36009c3c787e506be)) (q (ReplayFast.packedGroup 6 0x22fc01c8037119e256446a8b9b14720b1c18a837d022e20142e2814d1d1a126417187a11ac613fc1cb421d87663762104c02f090224ea017c241005e08744978209053224dc32c90311235082610e892f048200bc10485ff19de24da104cf9511121f6c14c82f504120bd47ca8889100e09040178acf06260aaa17ac21d125e09040179031123e3e54444891b005e087449782411516245c40387db007200d401b8323061a0c3c10f82cf038601dc41583b3124d0a66120802f043a33bc497424192860a6418d8321064a0c9c48f89270337246c01f891680fb17640cd402f807200dc03e89430606247c19483a3126e00bc17a8889100e0c9448d880104810e8e1948761153a251a194c92700fa250c01c803b06520c8459b4329924e01f44a18321126e0ca4495807d1286249c181891f007200dc1d186530cbe246c1d9824f100e22e45f99085122d0e8e03e8943007200dc38b88b5115a298c5218e9f1f290ca603e8943124e00e401b803b07462cdc49b8329115a290c1ddc3b3049d0e8e49383458642250a194c07d12861c5c38c86530a822492181c07d12860c6c17a402f807200ec32d802e860322b452182aa85eb01f44a18299807200ec32d86d51aea28b2128c959124d090672d892280fb01f449b8a9d0daa251c3af8731124e2f44491407d80fa246c01c803500761d8c49386d50cba18fc44487db063a2fa203ec21d125e01f46cf891e80fb08744978043128e18cc03e892b053224cc2ca82411a9a249a120c043128e00dc62d407d8086251c33b80370a9e01f419483130556249c1638c5b0ffe0df42c88b4f04a108fe155891e843b087428e86d50775087610e872f128d087610e89430a3a196c54e9099126e37b4495421d8c660a642b085a70e5e251c54e8a1f126d082649b80350f26246a0f6c71b17ca20b20f4c54103d224bc2a18ef1125507a6335844516c6118c263849a81930b44814409987fe20a441d841d0d4611e204bc0410b8e172438b88af15f630b408582730b2a138c4078ab7097e28cc22d883b012e01640a781470a16161c1ff847918be107204bc0411652138c4078ab7091902565e689b88127010458f8cf701da2f243aa87590606383203fc0410a522d2c4298593168e2adc5a788f280e328644fd89ef044a1dea037c9c313a2042c4e3406d87ce08fc12081ff03d1014e2ce8cb080a341cc80f404f8082008c6e5804880830144027805300da01bc038807f12ee024c622809512f601044b382991bda026204ace0b008301044b1806d00de0144038804f00a6024c237404180fe25dc020894f012a25ec3ae9030812b01044a7807f12ee025c1a28953058e0d3c4a58313012a256c1be8301103e20743fa8afb05c62c5405c895f114a31c204cca9d20810256020894f00fe2bac4bb409380fe25dc020894f012630044a940938082253c03f89770ce202544ad8105012a256c04c8963012625ec020894f00fe25dc338895f03da259c39b895706e60ee452b80c883db02644b1809512b6024c4bd8041129e01fc4bb86710b2a1ff4064ccc51295025604c8963012625ec04a83b3062a3b6c40e80c912ae2c7417a4099812625ec020894f00fe25dc33885551566254c163809912be30dc082847312b633a4180844b0d3a1cd44b9409980fe25dc020894f0aaa19c45598953012625ec04a80990b2a259c5a4873701c62be4458895b022f0c54583409980fe25dc020894f0ce215545598953012625ec57c88a712b607b44a540938082253c03f89770ce2024c10440978082253c03f8ae912ed024e020894f00fe25dc04b809506260d141a7834b12a6252c4ad83b3058e0f5440f8bff1722359472a896280ff0144029806d00de01c4027807f208219841d1805100a601b40378071009e01fc8208717116a310c04b80990e0e1a6c354857d12e501fe036806f00a201c402780530b7e01044a7807f0d06254c1d18093012a373c4af8117129615245d080c51689045e020894f00fe1a0c4a982c70ae207ac1d1823312c61a5c4568a43061a038c1ec407f8ae207ac1d18041129e025c04c869900fe254c163821d12de045c38c88b5115a22dc6218a4316821c0c18686cf01c636044b1853d12960f6631e845912b5045e10e896f0a82045c4a5823312c6150c3274233888a375a10ec6990746025c04c865b0a1a28b208bc041129e19e42a08549124a257a03fc69907461c44020894f00e201bc0368053009e014410e895b10020cf44ab823300fe3a6401f84f9086225ec2e08c4480ff01044a7807f074601044a780970126025404c87190a3222dc32d8b4112de045c05c83d884670e8c3888041129e025c04c881f10422cc462187070cb625bc01f84310e3108762b881eb0746025c04a823312ae0eac10e8c78846701044a781e307461ab44b986b70d721ccc35d897b1cda3cdc119896712fa02e44af84e30b2a252c2a48ac48d5b01044a781e30d320e8c3888093012a0264356895f0be625bc3368aa5210a12a44a584311e6e25445f946ad8d320e8c020894f00e201bc0368053009e0264028823309522a9462285f38cb61b4470f42338082253c0f185711cf608cc59e44598ae207ac2f983b308b2207a34bc3a30e3238d42a0864f9dce257a2b8c64f0d9e15c44b78041129e2a144b18a3d193e0bd44ab46698cc2) (q (ReplayFast.packedGroup 6 0x1a1c0fec35d06c6051c6b541ed87521d3c67c83ee808b0cfc2ea856d034a2f9c02285c30b5a00dc01f8c390eaa07b41c58f8683db0ea40f488b5161a1cdc1f789c51332270c15681c50cce0c1c11041e99d6638d438b81bf8cce26720cdc0410e3222bc55b8add170a06667378eb082e337845284037864a00da0b4c4df0b5217d208fc56d034a0cfc17882f303ca077406582a1083e10f426f8411093e17d208bc041005e165427186a90dae1cfc45f87e7179e05c203ec3f904f622a201dc58d115100de01f80370a8200d44ce8543133e069401d8039067e01f42fa84df0f86045c80589a2822f26ac54e811680fb00fc2e18d3318721cd42d54063834a0cfc2fb807d14fa175c26f80130f86405a01dc03f067e00dc2a08035133a150c4cf8039135600ec55d85a9040e26943e18a9d13460794178403b807e00d44ce8037007226ac19f8543133e268403181a500761644389811f0b56066444b8afb186a05a20ccc03f007226ac19f81a503321d4c1d483ef055a1d940b44199807e1b4c0b4c735134d047e51e86d5022f37a44d2406386ce1f0c1c5805f0216127c4cc88bf059e0ee451e880907be0d7436788a1134d00ee2e185d10bbe1634454838b1872266201cc1a5007e0cfc3b0862e806f00fc19f80370072268c03189ab05e2070c396803a80c700e401a8063115e1c5401f8a9480c7045c01f89a3146200bc02089a300c62bec39d899d11c21c442cf859d1846267c4689093126a393c3a088b5115a310c58f8bc90e8a2d443b98a33108e301c5284117807e041e4d18a9d1349018e6cb8a30807702844d34039807e00dc01a899d067e1c4417882f303ba079405c80d501960a8401c88af116a2adc531803b0b56018c4d286df020e21944d089070e6226aa083c4230c52414435d89a71b2a2ac2031c4230cd610fc5c98463023e119a01dc423147a33fc36a89a7134a1ae455c40398e2a289c32989a51726066408f8b78806f00d401b87c3007e0e744d5838b13320e6c1b387110072231401d86bb1b7500ee598842b1572289c4d2403988561d043a186990b22365c55c8487034a137c2b68f970bea118c2e8840e806f00fc1ce89ab06ce268c54a8715115e2bec8498740806b159c06c81fc805f045c4a18063124e00bc01a8325064e066a01ac02f022e09444a1402f82d200bc49d855f1dce00d449b81bf0d52251a01ac209116a2c3401d891b03d2247c4578afb037e251c0b48035122e041c74240358076246c49b8209116a2c3401a8039022e250c332821f039a070c0b481e9123e157c0318927005e24ec080804d006e24bc2228a8d18aa21b42ec87c31d120bda01bc041041222dc5a088af168e045c4a181bf128e05a42798035006e233c2a381ed022a044c38484e9029630647ce8d62807705a42af8209116e2d044568b1f00c6249c08b8943005e24ec01a8037007619cc12089370cc208fc48f803f067a245c13c82ab125e151c29781150226170c0c680b9054e3bb2155c1690abe00bc49d8299888a218a120c169005e3b9c49d4209822e08244a1423f822e250c1808716837f06fc0b4802f1de224ea0dfc169126e1cb42da893f0e62248c0df891f0592090434d823e848324dc08b8661128508fe08b894302d200e401b831b061a1ffc4038b471172251438d84131f4906fe0df891b02d216d40318927005e24ec042896c837f1cc44918937022e250c01c80370cca06fc48b833b1b12396a0dfc937022e250c33281690e62248c396893f0c02158c0df891f06620b240e781e9181e1f520dfc1690b6a158c03189270ec206942fe872d12da036419f8e9d037d07a649b8117128619945574063848205a408b8943005e24ec11f8807117228a40318937085a07a2120c91b0482245c08b8943064200bc49d8039006e0ecc12788071172235405185c31bd224ba11fc117047e250a120c1690482068448f4241822e250c19082ab100e22e4104c169005e24ec5158719214e24da0b4c117128605a4493892b0412245c2a483390e3222b4521823f807200dc1dd416982d208fc49b41699256045c4a18209122e15240b4891b007200d401b86610e2a22b445b8a4316820c9c72d82ab0226248c48f80b90b4508fe12088ad148608fa120c92b022e250c10489170a92208a104c24102d2246c495802f127622b458f814d041108fe01b80391cb6248c0b4891b0532200411f429982d2246c08b8943007200dc72d831b1246200448f4241805e24ec0b4891b1256045c4a1814d125e38d41208927007e094618d891e8483045c1a24169822e250c33381688413045c4a1892f0a860e5a0b4c11712860c9408b89430e2e00d401c88b5161a087c11082ad116e2d044568a43022e00bc49d80371cb614c41878923123e0ea41d9892707160824058833f02d108260e18923124e0e2c01a803705ee371c05c8113122d053633984450ab614ea08bc117148600bc49d866f007200dc0a688db020a0c4c5f68926829b0824497802f127619bc08b8b1f148600e449583970a8a245c78f8cc504a2247a08bc02f127619bc104892f006a00dc3d58117124e31b41b88105198a246c48f892b122e0c5c06285450225045e3e9802f127619bc1048039006a15ac61e8947022e247c78f8ae31262246c00a8be90372198c49b411780820ecc49787f11036) (ReplayFast.packedGroup 6 0x2ff45988a4f05fa1c5a000c7410e7e054c132848b0aee038400084768a7b196c26086d510861d440cc81791c11130630386d507be2c6414684c10ec9131e01884c68397072c1c1894084e3075c1384537931e151c4fa452f931a151c4f9452982a608fa286ca15063626ea27fce39183113e6496873e898f1b4c50a44c1978e225a25fccad1f9e26a2257cfb90a71002e00587b8894f080c4f343eb90ba23142c2858318720faa246cc6d0029121e10380d4890b0ecc54b8b1d136911c60cc80d488df23d44fd812113650d362b08763200d03261a68fae805f00bc064407f805e01fa020c0410b6d07e6020802f03f10076020802f0039069e0178041034d119e0208dea88c701043734459805e01046334453808200bc2384415808200bc20a428b808200bc1454437808200bc529441f805e010436e4231808200bc1184017805e010400b440f805e010441f406180820182206c02f008214da0f9c02f008207ca1fcc02f0082292a090c02f008204821f5c04108a50a1e020802f050d00ce0208032828700bc020814287d301046914217805e085a0f8c041005e07c21f3c04110610f6602084ae87ab010481143bb805e01045e043af805e01047f642d7805e0b5a1d1c041005e3eda1cdc0411d210e6601780411f410e5e020802f0f390dc601780410c690dbe020802f1af50d760178e52868b00bc02086e2865300bc0208cfc81d3010401780e8862f0104745430f80823ac2183c0411d5d0c0e0178ce4860300bc6da42fb805e242a17ac04118150bb60208436855701046f7429b805e33b213dc02f1a7d0946020802f16550906020802f197d08fe0208d62844300bc02087a6801700bc005421f805e1daa104c02f0edd081e017876683db00bc0208a32833700bc02084be833301040178ac882d300bc0208772825b00bc020878c80f700bc020807a824701043b8411f80821e3a02ec04100b903d6020878a81c3010452840d580821e1a055c02f008204b2054c04114c1025e020802f11ea26cc4cf89d5176e27ea049c041005e26dc83488fd13b2268c5d98a0c80e33cfc3aa406f9d02157c07a40639d0238ba01dc5c50f2d00e616789ce806f28f44e34035806a156c01d844500723b7c01b806306ce1f0c1c584df00de2ce41f480e30b22129c23186530e2e2bfc45689d114863072037cabb088a175c24d86530e2e22bc4568afb14862c9c0374063806a00ec70780630b86175c009803b006a111419f803f034a1d44367865118423ba414d4063888a156c29a403b806a06942ad803b0ba2025c29a403b806a00e401b803f00c60e2c01d80710b22177c08f87351c721c440554071806a018c0d2855b00e2137c04985f480e300e401a833f00c60e2c0d28edf006e00fc1d78e390ba61c5c45788b515f6310c0498a7f09aa01c405487531a062aac1768a06815338e40f640938b8601c639a8e0680c700d401c855b0a3a00dc01f810101aa1f0c07080930e2e22b452180a9023e414c0388f77183900ee01c81a50ab63b7c01f833f0076018a054c55b0bba178c03140938f8606942ad803f067e194c71c836f0126108c82480a881c300d476f803901aa1f0c19f89190b8629fc2c680a881ab00d40d2855b09be035458885f481ab00dc01a8039034a137c1f580690e22156c28e803f067e04042c884a701aa2bfc1b388a90bbe047c33e901b00e103562ad86531c720dbc231843d0125032e16a804481573c5478e8c1881533b240354097806a156c28e8037007e0cfc08087110866111421e886501260dbc39b80708127032c7dc812280e301040178e390e2e22bc4568a4300e20b3c51e8c390772011473b84c1000a1e9a038c9cb139217b44cc4045808200bc40582cf147a30e41dc8c1d1cca39dc26087a700f602ac05487e5104a323c1b182650d0d00d601b803f034a15b4022803901c201a426f807114fe170c1cc82c1006a0cfc0f480d507162c8c1f740718072038426f8485008a15b40d28037007e0cfc16c83cd0e2216442d984a703d222bc06a8ab715f6203c1ab809308c610cc03887430e7e025c0b88169037d05c6333899e82d301042a18b770331024e1ab81e9115e203c57d83cd0ca6025c11289fb0ea2024c3358d02812f01043128aff0e7e025c478840d13ca3ac40a38584812f01040178aff02d223d44f88eb116a2051c04b886a82d3150c0cd40e18ada1f0c7868045034a00dc01f833f03d222bc57d80d5075e024c4f189f113f636dc4f94093805e01040f488ad116a310c4578afb156e189464580e10a862ddc5e48093134228144fe86f3170a3d545a886a91592210c3c384d71bbd024e0178b770a86322c58f85c50bce024c0718a0d1702048a070c9ef13ca279c61f8c290e6a038206ac8ad115e2bec55b87f701aa038c09180b902d23f4458e89e482d3290c2a18b77179205a44e3890713a105a6017804119160b3c61c8e65044a2b2441840d5963e290c60e89c71cfa270a022c56d034a01140b4872f0b5a00dc01f81e9115a290c39b80d519160bec73b40d5805e01040f488ad116a310c4578afb156e03544e889c511d226644e18b511792150c5c286670ee628cc42384d71eaa05c206ac041005e290c4058573067e0b3c60e8e650772333451e80e3165a319c091878d00f6112406a87b90fca1e6c03581b504c2)))) (q (q (ReplayFast.packedGroup 6 0x8dc0138b5b11c108de6fe812084330ecc20f420380e2274c0388adb13d1065e104883c822f171408b414393aa27cc4cf836d063a067200dc01b1f71047658e898880e313cc0388e05023a004461881970e6600c208ec73b0ad601c470284f3052e165408e8f7b186a1cd47c7411d8e7613cc03886750ad6080c70282970b2a407408e814309c622f418988c5109a1fd410c82c7076626147e480c504b5086646287f50eaa1d4c2e186d51bd2276c4c7837d12e9050e7c187550ea6170c6f48d46823b15cc08e89af136612144c0411d823a26247218984823b16540628b730ffa2752038c07100ee15ac39d84f3052e04743b18c6d00e6110a08ec07100ee050c0398071028613cc08e8c3100221cec2b582971ef2042c46287f5069a37a40a685c312ea2e7a0a1c4f3023a30c4008873b0ad60a5c0388f7902162bec03b8bfb203e26bc45383ad08e6385469c411d8e7613cc2b5829700e201dc08e8143203e26dc4d7866f19ce1ca45e888c506261b3c5ff864903d633320a1c73b09e615ac14b8071023a3de403b84cd1fce090c40e8219131a261435483ad08e6228c7718b2d02863b6a10cc2c9018a08644ec86a908e6247210cc2c9075e0cac0148e2711e9047639d84f30ad60a5c038876318da133422140718ad613cc39d8737023a0a5c038876318da08dc10c844391de407a10cc0110b2a0864462873f0d5227cc3fe898c84331654271884d0fea2b7c1128219088617144c4899f039e1e52221c595022e267c3fe897e846f01c4049c7630ad632ca038c73b09e615ac08e82970e6e00442ca80710bc223143fa8adf11023f9c00884f308860df47218975131101c639d84f3023a15ac14b87370022165427185e1118a2134112873b012e024c2e2811700e1047639d84f305461cdc0088595023a31b411b901f17162e6c1be88c50fea0d3223ac2c707663fa21a6d02d20c508de33d872a823b1cec27982a30e6e00442ca84e30e6a24b408e901f18de406208ec56b0cde11148368ab50a66419c1a88d0f023a08da151c56b052f2b8c00a42258052009428541458e8e1412098c0a5028a04c2100c475005d063e74c8aa508561f0a0b1cacb1c6d0426016809b81361cc414b409b8e5a00c43a9407f91161e6c2bf8c82805b01fc0168c6d0cf6063a016c02d13de01fc618801109c6026c50689ab002a147c4df82c70212284c68185ff15c9042669482010ec6188203fc02d00fe1cdc4fd8109002a3cc2084c02d0e6e134c2b5807713de31b457189e1203a26fc1b4905480ff042463682250dd200b400a89bf13de0a8c4ca80c51356026c506801113f63d2c28f8545044a0cbc03f84330cde332c0b142a3821200444fd8da11ac104fe1ae861e805b00b4240813e82f73154601866f054504fe016906d20be27ec31087331d5900b604d8565005a04fc4d58a0d142619546818e2902f500b609f89ab01362834509802d13c2004468185bf1b7a0d346e189fa8b7f284c41782b90caa340c5fe88991aaa0204648870503321aac6f9434d8aca340c21987f284eb135c02e8846827f284c1a6813e82f726fc2ff886f179500b67ec802d020a05ea09ec7330279026e33a809b1c0a063e310813f0ea6335c509409b831e16fc33a82031fee39444ca89ef13f627843108275137e026c52b873706d201da0c7c18f0b7f19d4728817a89671954441889716de331c259821f1b3916de3ef81ec85871a7444788c5190d09d60f18671156609d41614487817e031c2434527918a30d2258c65f03e61c6a17cc33f05f1120e2178ac6869f035c19a40e78662039a19ac34909050ac6181882481cf19940e78abe80230ac42588e290a4e262c008807701ce26840ae89fd13ae2dd419a83df14021cb41a745278022039c0ae89fd196e2dd41ef8a010e5a281454e8cd51e3e27fa258c01101ce335400880e7078e00545ba81f8869f28141b6819c856326d4008807701ce01ca0fcc3df1bc9067635482b90339004639a8731056226d400889d71c521232008c15d13fa280430087310ff628141ab80e7134223e401885270572304c6488ca71132225c1bf838117762bec446827d0e7e071c7ce8529002207e2158ca0102ba27f43988a0506ae039c4d088f90a4e1b4c6fd8a2f10ea21ec5a3888b118e225c5378c83186a21443b28d6709160e1415884b101aa1f7441c824b001211da079c6d903d9039e073867b11b1039e07989ff1a7603cc4ff80e7180226d2073c9d701e627fc3388fff02ba27f450280e7147623143fa837d13ca25d44c540f3940a057407940e7869e04040ae89fd0ac240bc3ae8763140a275c3548a9d13fe39344da86ef10e6312c0738da308b10d3e4c5834f0e2231a45bd415d8b6e05743b189d682bb16fc1e688ab02b916fe2df8a05079a23e480e898b200226d419586ef058e04841188dcd195516fe3ae85b78b6e275c4778adb13fd0d861b081988b6f2a0c543820285170a2c06a45ad958225a2229c247048a114a2d5cbff1ec9168e41a819a8b0b20e406a458394b22c5a2bec69b13b115de04185148ae30e7406f874d0b7a021a2aac0db1f9a01aa2a7c1991be514f62a589fa8003196c00084c18daa35243a840018cb61b5429e8bcf000217c444688c7112e1cfc6fc86fc8003196c2608aab02f205a442081ed0daa2e548308001118a) (ReplayFast.packedGroup 6 0x38c0f587cf125203b42928521104a06d413d861103f60fec333810d09a202e410882e513ca070c12c80cc84bf00445018717122a1c6432986f3134215046c0825f1dce3fec7af40f18022280c50283a9023626d44568a430ea61d5459686db0b860b1c73b8fb508b224a40d285f901e217ec2b1858c874b0ea40fc434d89be2b0217cc5b9094a1d3216dc3c307890a864fe82ad0022280c3798717116a310c38387050d5238b414ec72d140903c61638011140623e45a887550b8617ec2fc85411d021c644f288af115a2adc57d8a431aae12ec7da8e7701e10a5e77889fc852b1acc070418f8e6a271a08dc2970022280c08d82ab052a27fc0c78717115a290c4578afb11f20d5c1dc82cf183a0d345968e7701c60cfc0d28b7f06d6279214bc9c7079a0b6408d829513fe063c39a801114060aac38b88b5188622bc57d88f9140238b434e8851186a1d9470f815304d612441cd418f8022280c0c786f2852b0044501811b05562aac32d86d50ea205e451688b514c62a744fe88f916a233c44e38801052a268425881f504ff145c1cb418f8022280c33389a1026f0cf40c7411b940a1cb4500811b13fa1a6c300801114061b4c13f8e4f026e22bc5a3888d176a320c34583df179e015c24783ff08ee0a3441d82fa84ff281413f811b13fa1cb4500839d0022280c2a082db13ca16d417c898b0a220c9c2098d7c84ff281408d89fd0e5a28043b0839d0022280c0e1827f0e9a101c4f282db014109fe08d81c313fa1cb4500801114061d2413f86c9014212a42a082db0a22279208dc761073a00445018731052e07940f1811b1342019c0d182a1053a0c4c1a688ad12290a5e398839d0022280c74382f1074a0c4c19e833f13ca26844c5834d115a0a5a08dc06b1902046a1e7cc55151a15bc717434d938e290c0088a03069a0b3c73243b1961215da1b5c8a303320f9a155c0110556280a169c5ff02de10da12fc011140627c438c8e350a8227947408a1e82732a740088a030cc21aa45b688b518860b4c09c8d67064230a4248825e827300445018b6d115a290c4578b47064204e41688bc485a71b641b5425f91f20044501866116da22bc57d86a914721d041bf83211852054c45a8c43115a290c1698e6b168e03843e6825f14ee10340fd8309079e0ec437f84750e0d10360088a030cc22db445a8c430d52324462e84b706d50b4e0088a030cc22db44578afb168e0c84354870b18521d0430e815305a50dae0088a030cc22db44568a43116a310c4578b4711f20c841e686a906d60e041bf8da30dde13c4206870b05a61872206c321061239dc206841b8836066a278c13905a20c2212fc25f07d10b4e0088a03145622bc5a3826f0d52198447c870b035a0b4c614861b07f23e74294436b995222ba1a1c3430cf20daa14ac80113420a544c582a905b6279214ac5410022280c2a38549052a27c44f288af085a096c57d827908ca16448438c35140113be0088a03145a22bc57d865b11f21b5439f8e1f092214a223dc14f07350cde33c892481e313cc0cc81ed025a035419b87a9170a1cfc6968497182a03c216dc0111406152401a898a805f105c30c802f0f350aae18d8327064226d44c5803513ad084638c88ad15262e142384113858e1c644568a431cca22bc5a78afb104a290425d830d0616044c4c48b851cea0aac0e241138e3222dc5a088af169e0b1c0628795158a044c10882da883b01c40164403867a3a8a200c1d90cda38ea0bec18702f90ff650c8823132908b64f684e304590f5e79e8ddc866f0cdc2cc859511e2038219bc8f913ca1674070416b87a205ac1eb42db8b3e16745a78ab70a120b9417182dd035e0e0c157c2af01e900264f28b4f0f2a004450189e50a922e8445a8a63018a2adc283859f11f2167457d83331aae03d43e3850908261cec0e183370012105c1fe8401080607544fe82db0cce191434c86310cd6311c66e4337818a152455b85070b3e167457d8333169e355c07a845b01aa0cdc1718da9035a081a19bc549018a0ccc5a78ab70a0e167428482db104a0b7420e42958676345a12fc3370cce245415c88b51172310c586877d004611ec12f829507a20adc39e80e117be3174242c84511c50a5619b82b9122a22e43be825f0cce22d4621847b161a008c14a8daf1c3603842428845096a135a242c3370572245445c877d04be0a543a8425f8702097a14ac667066e245445a8c4308f60ae45868023076e0a5223dc6af0a55008e011802704450a5614a8337122a22bc57d86d90332376c06a44758dee12dc3a0819906fe0352239c19307ad0ebe45780ad01d226d21a6c98b138e0c9c7b283b9059e32ec22c4097812e042218ac07b0fdd089e1a48226852f1524718425b8a9a287a0f0c1e11ab905765fe82c31c0d034604b80d1058e080c2b0873b171601cc03b873702ba1cd412d40d1812e0b1c101856105b21cec5c5907901a211cc4ee869d04b605747088737017211ea12dc9dd1a4e276c4768e070b8a275430385c30b92171c161853517fa1e7c219864109de13c405440978406158404b8adb140e240409080b90d523844625901301c6170c5398ae0812f080c04b823701a319dc44e80d0846f00c4556409780e601dc39b82030ac20b6439d815d046e16445cd858b15f6171423a8096846f0c541be82c70766)) (q (ReplayFast.packedGroup 6 0x275447a89b313120adc12183bb020630ca064c09300620374458813d0191037601888b11bda032658e80088127042439d809301920c4c46d8b8b063a041a064c10501261584018807702121cec09288db0e522e2c1d6875309961d5436785c301ba032471b8a731e1e10f47eb8e3f1d0216cc0ed82551cc61322092c093006201dc08488b102ba04940a1836d19fe27740de817b8e660022092c031020a22c41a3809300ee04240ae8125028505760188077020a0b3c722809302121cec0bd844b171625c4083412582ba04944bf89a31eca36e4673415d930a27647b286a908c104960ce8971131a16ac40f41058126042401880771ef2034446d8313099a265c4d789b7075a0672068c1090e760aaa049c561021206e477880d1118500c60498125021203440388763006203ec1a58df680631cdc092810900621cd4082873b0192381a082c1250212024c068840b021201c40928093058e00c439a87370c4a2e1a049c2370126049401889d50e6a1cdc00485c51b65024e01881250e6a0f1c4d989bb137228fc03fc5c500a31cdc00440438b6e092a018c031024a1cd4021905b021100c604d8043024a00b403885d300861cd4016803100a2049463781051c521d8c7ed84430ca6002416381070126283c5038dfb00fe2f3a049cc6f153a2f2c0ae8a0880a3010c092809308a200b463680d100a1024e09282e101f6080c08440439156024c13b80fb0086107213bc09311561cdc00481250e6a042457c80710ca627ac4f4899d02ba3132049c8ab024a024c0218d9f005a01c4152409384ee024c45583510e620a8a049c55d2042024c22e4125890219bc39b8735024a00c40828d58824b0494170c0710211049609289d3046f1cd411b4125824a0b8203fc07f10e90b8607d82e113620b1c39b8625133a1cd44f587b5094d0b863988014807b12ac01e42b788de2752155c0d1203d0a9606889b0853b009401382e8851301dc4e7418d839e313c07382e1029e0182053c2ed059a0632022c0a71a81001659682cf008a001411042298a9a356a0adc7090c32056a0fcc6370a5904e62228b26806f18ec31f8609087100460728328801300241528011006e37a2008c1f905120aac00489d70022280c09c89f10a861c6445c877d056e22bc57d8c891b4608a2144c0090ddd097e3e281d4827304e44ff800910e1078633c81e083f307e450241398012275c4f28ef113fa07e409c8a0483f3002437781f884530aac0088a0313e223e425185430bd208420dac4210aed00de0048b4d13ad00861be841f058e0082004c0090fb200da0c6c4ed1049046e3578bbc822301a4033856308c900de0048111140a06d434e8a010d9e1cd401b411185120044501811b136a1d8411481a513160ccc088874d0b5a0d9c1c889c7059239fc4f2872d09060a72088c0111406046c4da8229034a262c199818d0b2216d42f589e519563b142a488b7158a2d04312825f022108a608d82290ec2002436782f919020e7c15f8ba507e90be63b082890b5a137c2fc42a1862a0d7a144c699036a281400486cf0e6200da0dac01114060024367811b136a0f3447c82ab036a199c32d86f3134227fc6f48ef113e218944f282c7051238d42a181a50ada012c31e834917ce22b432280e302ca290c1c283831b560842144c9e50c4a0aac0088a0311f21e247a18112836b0aac0088a0318321c5c45788b515f6310c6ab8741070a0a22054cc1d19760394054418f858e3992004c009140a1cc40c781b4853b28040088a0313fa1bcc300869b1afa29a45ea841307462b1c4f241b5938e33fc500418f853a0026004811b11f2063c0da42978a060662144c01114060aac47c87510ea60a5c0708289108a01e458c8dc0852f004450182ab0b3a12444f284ef0dfa27fc77886f28013004450182ab023626d41e688f914021a740da8e2d115e22d457d888d1886355c4288c3507be2f3c1c280f1051a0a242ce89e50b22157c004428982f2035407081990fd60bec7e28ebf06bd03c6345868d0c1a122c25c858508ed0026500869d0022280c15580f1023626d447c81b51c5a000445788b713fe2bec5a08c35179e170c2fa818d034a002427984670cd20a5a004c98b0556004450189e5195600242a481110946097e071853884572d440f640f181e206d60088a03055628b40da40f181e200445018a050556135408d89b5079a22bc45a8afb1886355c11589ff04be2804716869d07be2f3c3818ebf0b8605e4144835f1bd20d843f4425f81e2281408d88f9031f0ebc0c7422b8022280c0788a05023623e41d789c7116a310c26a86d50cb61bf434e8735140103c608d89b50022280c18d80f104560d340088a030ec2135417c83f5034617bc035874d0d7e1b0c5008e2d0cd227f2115c4d50022280c12f811b136a0c6c3b080f1057e32041a682f905421d340bf8de70d3208ac77585f313fd097e08d82298e6233520bfc761158215441f881a3045103c60088a03023626d418d80f0821b1d842dd8c810b720e7c0bf40f181e20e9450283a9023623e455589ff04be0ebc4e384dd05b503c608683a507522aac07881b584be27fa086c01114060e9450283a9023626d447c83db07ba2aac4ff825f115e22b41d78afb169e290c4e38d570ea60f7c3aa8b2d1c5a1b6c1638e771f6a0c240cd81ed08b2) (q (ReplayFast.packedGroup 6 0x4c15e812b07de0ea40ac412b86260ba406883190192019406b801305c204ac14483b902b104ae0bf8699020a0d9c3a088c9117e231402f82e901a20c6406481a500ca035c0098285058e0e3c75b86bb094a128417683df179e0bfc1e085c30bea15042b1855702660d540818a930f3e346c61f860f0656010409580bf0f2105663a986d5013619b425140d781a20c6406482e9034a05fc08282c700ca1a64170820b02ca035c0c483670e8223145ff82390d721aec75b815905120ee43e08755114633c459685c30336062c3e780e311fe0c4211cc17f03120a0402f80d10632032417482ed0d962f3c25285c314fd062617482e100ca034418c80c902fe041406b81a506263f040c486bb00d60bb481f84a519fe2f3c14485c300a217d461f855702050626174831301a20c6406481a505c201940bf810501ae0fbc15684b92049035e0b282c70d320ea416d818905120dcc4b08ee50f821d5446283df0ea62cb44518cf10fea0494367812d03da026c35d87b90fbe035c0a08cd302060b9c2e28d0a82ff034418c80c900ca0b841748885074205fc3b08e5d057a004c0c2863c82ff0ba436082e1062605fa07bc0f701ff156c5aa408d857e0a0472e4067809602340a684410ab6026c07f8c9308d6325c156823909aa130c381832b045a225a032c31305d20b840328b9d034a019c17686bb044f012c33c84dd0ada324c64b888680cf019418982e905c2019c5ce867f204a21641138b9d05c2022e1fd82e880cf1b04045406585c20ba418980d1063203240d28065110a1aec17684c710b2019c113c06b207e136c53f406780d20afc257875280cb0ba4068831901920b84189806700ca089c156808b0d96041425cc6990e6a05ec34882ab05120ee41b98755193a2c742e1809b01ae040a045c08d011629240bf422781a20c6406482e105d212e43b083a1044d12e6033806505c21b2c33c82e901a20c6406482e10972034418c80c90ada0ba406883190192069404582e106261f2a25cc08d0bae03fc37580d6895f0ea41dc83ef1d6e0a2206bc66d0aae2f8c77581ff095d018e23280d700c512de70a8bda824f049c34985f689630e8408c401b91ae006a229c761190217f21a5c65d0cb60572198c41f18e50b5e16c8331069500b66fa802c83c32e740688319019100b663982d7096200b420f8ef105ae35bc16b84b10b223a040f086991832196c22944b1824a040c5e785c5083d00b6258802d173912c633c842d1449114e77882d7005a283c1e98719115e2bec6508c72805b19e401642d78cf22c0a14fc29f05ad0cbe062832f08a512ae25584610e620412255c28919fe04921d5c289027a0eac1ef812485ef0bcc17b81e302c5129e2098ab88947012c8564493947a0a22246c3b914cd010e1468042884f109c314448b84961d4a243c6a10d3e0352241cfab14a912061ac875a88ff03441748d0088fb0c0c07a44778afa277223ac9f70d3a27ea237c9f70d3627ca230c69d024911764fd81050ef627ba18ec321063a0572229c2c90b49114638a88af156e12d47398d77072d112e37f84930e090b7638582dc86f30ebc1bc40018d3a0002221c5730bb510f62b98738827715cc23f40098276002221cc5af001110c62e88008884316a4004441f8b4e00221fbc47d00110f563978008800f1654003402380460f520c7c31b031d0f8e2b383f680db0f8c03644159b5a10521bcd08d1bfd0cb61968378883b3dfc082440d9d2a026a205cf050209101e8408104836306c404b41b78abe06da1fec025090d026624b809887f300a41fc43e9804e0fa21a7c567069d0a9e2af82a687f719e47fd43f18abe21b21eec52f012d086e10d814287b716f46b443d38a6e026a0b8c17102050f1e56e8142846b08d406e43c5a11203421e1ceb902050eee852813c875f41f408243a59f7e04121d1cfc702490d867a7809686ab29b406e4353944203721a8ca2301a10036006813c869732b40ae434796ee050a1a0c4231b190cae2c7800885f319e480f4015802a0ff2116c01504590bb600a850c85d3005484142e1802a12fa01cc0150071010600a80408267005409942b7802a363a155c0150c8d02c600a80b0854b005421842a3802a24d213bc0151a29092e00a8f56848700547c84237802a338a106c0151e49080e00a8ee0837b005479441bb802a3d7a0abc01502ad06e600a8efe8323005465e4163802a0d520aec0151351050e00a8908827b00544ef4125802a2852084c01506a5041600a8a18820700544fc40dd802a27b2068c0151379032600a8992813700545084097802a282a049c015143501c600a8ec12142277a018c01517fa2cc438b84d8805b159c492400f841a003a00ac0151c0a024c00a8031012e2fe4016807118da12347a24097813600b403885d28127005483680150aca024c0188341069606ea049ccdb002901de34584530d11005608480710126005403b89b1180215ac08480710e7606442e94077802a0424038809311e2274c04b80771822261a03bc109006201dc121881d0ffe0db41d6832b07a60cac60e8103024100560848071012600c403b89d3133a00544d88243103a332200ac09302121cec00a40938ac2024c19b8093019241cc2b0803101a2212c61b867111620c4c06e844516c61b3c0b140dd821200c47bc873b00ee) (ReplayFast.packedGroup 6 0x11dc1e38ea7115e22b445c8ab717921df46d18c89033207642a1869b00c23d641d18e70838b1cc411c81c5042f19840ecc9d91a422f444e441c585b2143c48289dd13d628244fb89cd1eb20bf427088af116a22b445c8755156e310c5e482d50efa173445181ed07461f142a18e71042e016c20c8e73038a07620f0c6d30e2e1d446be8e1f115e12d424784d7111a210c64181e11072388217fce1f1afa015c20c854e85fb0e8c38b42f9915e22d45a3888d171e310c342822685db1984050909f035a089a170cc3f02050b6e8328aac857f09d438241d389c6106469e41c598ba074a077c5cd01de071215dc1470b0d0ab613d8bda845b08b41ea40c38b2e030a113cbcf07be1b4c5de8179044d0a9e4ec8c1b14110a164e589cd16b22662140c14309560494368807684bb2e3c053425994560f7438c423d9a8a299211cc21f0e5a1cc44588f7315ee132a10fc72d043d08be83f8f1b0cc20f72113c04314dd07664888622833f07640cf89d4843f1cc40f083d484072fd469241e183c2277461f89d483c307844fb8bd31389078658e8c3f1eb107662e28f72833f306c4fb4197876201aa0c4cb1d0205061618e8f49027905fe38b88af116a2d1c531861b0c72281a055c0dd09c619fc25581430f321e7c3ad85f110ba0ef434580770b2e02aa0a0ce19051104ce325815c801f003c18440678cd6111450e405f8b2a0e9a00dc01b00be078417082e90626019c106813301ba01b62b3834f029a19cc02581a500da18f2099c01b03c20b8402f8067041a05340818141056e0d8426384ab05da03441638133187e1e7c46280510405019e00d8141098e12ac17681e105c20ba4189802d0cf2019c0818c3f022205f604d8cf102c30144144406781a20b1c2ad81a51926019c0b080fe80cf019c00941418282006c02f81e105c205fc106814d020617140bd414180360784170817d029a05020bfc1e100360b841748313022202be04d8cf1015d05f600d8103025205ea099c4e309c204cc081814d012503fe2ad804b1b4e03fa0a0cb610135017e17482e103c2017c095c761019a2e0c1a68a7c81e7158c77c851081af2d443a882fb0ea502d60ec81ff04b101d63f58869057601d403c85ce811f3ddc31f408b8db603ca00dc31b01ae26b4170808b00360d9c0f082e90626012c339814d215a069431e8111025602d47e08365011e08f40ff825c8257012c0a6856d1e6a2f9a088c1a50ada04aa06bc2e106360ee404581e10ea635140a689b3163a05ea066c7611cba1d3415f8c8081170c6c04580d7203d022e17081e105d2022c0be806b069e0c6c06689bf05d2022c0be806b02820b846a383511372006c47283cd06aa044445788b515f6310c3408cf1061e2d941cd40cd819a1cb417640cd811605f403582e10636351c1a889b900be07841748001019a26fc38a8541066a05842d6417d85c20c6c6a38351137207840be82ed019a1c542a0804b0cf211b20bec31b137233c40b9c7351359044633c818881170b8404581e0819b22d45318f1705fa1d4a00dc1730222033400d82e1063607841748313034a158c6a3804b069e18f40a6806d97ce061c0c282a700d60f8c0368fc082e7033418d82e10ce6351a097c17303da1164097858104f61e7a088c01b019a0c6c7788d46819b006c18d805f03c20b8417483130222194c1e28563034a109c63a80cd02fe1452088c01b03c2158c17481a502fa22d462182e106360c4c51e89ad0e6226fc3a8875302fe170c1d485f509aa1c146b382ad06c20fbc0888eb682fb006c06b82e1063626fc38a854103c20ba418981a502fe012c31e8a1f06c2407c354814d045e2f9c26a817c82ff3a0415f8e81147a1d4c4d683a9071a0fba06bc31b01ad006e18d801b137e035e0f082e9062606943b080d70ea628f41d489ad07220fca00dc31b06aa23940bf859d0b3e006c3298197136613847538543115e22b45498afb0e822d4464586b108e1065e00d81e106361cec170814d05f1006e1aa817f0b3e16740f082e906360b8439d88e50626062445788ad15f61d045a886b101c2062c00d83c283172f2464581ec8313078417481a505c20c6c1aa83130ada006c4d98ea706a204ac1e2401b834a15b4649863d029a006c0098227203d05fe0f082e906360694170873b06aa0c4c3a188c5109a15b431e8c9301722f5c1e1814d0036407c17c8165844e004a02fc05f03c1057e07780ed0081056636d82ba82531c8c057c73505110196057821e80bf0b84094806505d20c4c2b6808d0e5a017c106408d834a023436241338286138427384e50206053404d84c109662d1c44688790c3a320c0e48197093904a603282e905c20c4c18d8129203e017e0a6804b034a15b431e8be71e6a061c099805f1f823f72099c6730bee17d403684df1f821b32094c06505c20ba439681a50ada02363b0808d0d92129422940d78e5a3512032c0d7063601940948d47173a1aec2b682e105d22e740cf83130257012c6498b550802303421f83408253019406b831b1a890196170806506aa00b4032835501ae2e7417082e9069e1aea032c75305c219e406b82e109e62e7403282e9062604a41e181a5002504a606b831b077226b407bcc9f00a1004e2ad804b01fe03dc09480130036057c5af40d781a20c64064806505c20ba418981a501ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc41ea84ab024a131c14482c91bea037427180910136181c3cf870f0156056c4478acd0b8e17241248247048a0a040f6825f1aa5024640c801f8e5a007c021c6730e55007e009809101ba024c04d8125056e131c255809701a2050c00d82c7045a1ffc44180d316d6331c2a9801f019232ec1ea84e302b61e7c6f88af1111e105c13280f9172a02a420780430eb5024604980130136131c2558097038a16d42a58c0901961444209886707b610cc2d68c8d012102ee0cd8303072d02560028a3c805f28ac4568a430a060b1c5a888af169e2adc5a386610b8e074c1a684e3005d02360e38226807b07141ed8086803f0714095872d0119004e01e8df5038a0f543b087310e5a004c00f81a50176033470a8819050a01cc7a284e3012903360e181c4803f004c00f803d1bea1cc439681bb10322af2009c01f0a8200f46fa81c50ec20bfc06681a5069203cc08685fd0bee131433c8012821b04340e240f3838a0d240d285410ec22aa40258126819b00f40e2801f0a8237d439687610376206455486790996046425883a9034622441fa82bd1181032e2da81c50ec2069404680f30b5900f639680cb0126007c2a081c50ec231bc700803d02fe0be400d8717116a310c53180cd034a3ce43a883130b862e0c2fb40cd80361c5c4578b4718de03341348549131e2c4c4bf42f982fe00f400f81c50ec21cc417280cc83870cfc317417f803e15040e2838f003e00f439880cd874e15244c18cff132100f60658e0106aa024c00f85410e6200f41428073019a006c70a8f6f174e12344cb40cd8b6a07143b0896d1dde1a6462b8e1f17c21d4201ec01f0a820d542da8511082630240658e0118de024c0e2803d00360f6c56085ad019a1a646468091086605fa01ec5b5038a25b401e808681971cb4065801f03860bc400d873105f233fc7b743138da62f3c1ef85c3075217ec1fa84d519f109a613489e685e307143b080b105cb0cfc0d2862e8387032c172801f0a8216d439885110826070c00d81bd1ede01cc84741c38b6a3bbc1b040cb8e5a007c0e1801b05e20c4c28e873107aa0e4417c83a70e2e152427188af115a0d3c52180ca85f327244d689cd037a270c3308a2b09ea0be2066c1c5011a0332189c541038a0e3c0dd42f187aa1cc405d8af716e1070e0e28761073a15c417880b0803f007c39681c31c020f543988365200a138c55e82ff0036385451e89cd18d6272a17fc1c5073a2572176c3b907c904461a4811083870d5440c801e8143199c4cc401f8e5a0d9400f809318de380438a88af116a2d1c531885f0142279c5038a091c1228fc2028a4f004f05e425e80268143007c04983650e2a22bc5a3885f0386006c050870d1c0e132c0bc8731074e138c07682fe8143070c00f8c6f012612dc00f8c6f01261c5445781c3116a310c446835701420b1c5ed41c386ca007c0498715115e31bc1ea8731074e246426584e30b92070c18983b905fd007e1b483650786006c38c88af168e0d5400f82ed03b22dc2176c1c5074609a64f589b101f63c0200fc66106ca0f0c00d8719115a290c1aa801f04d2385484f89bb0a060eaa134c3650786006c38c8661003e22d462188af111a2adc1aa835707423aec0e980a1069a198400d8719115a290c4578b4f168e086c163850316a200be5ed81ed0332066c13d8463005e350a050c661137635147f280a10dfe09a417643c38e62428c1b2873107aa0d5472788af115a290c1d384e307aa2dc42e48661038a0e741d58313038618041928327134e2644178c0df0199070e55b8b47038a0e744128a5f05e216440e18f9912d90eae5b885c305fe18b460e42ff8cc22734369869b16a20bfa1d3c93d13d50e8e27183a1886237a21c8c6530e550e3e046812a871b26c427089b285f31a6c17c401f915a27ac00f89b10c023eb417c42ad89c62bca076c719115a228c3308a431cee0ee461c8a3d183a116404580ed0a4a0ab21b4c7312145082616380ef0cc23a3c5a88cf50c06066c41a8209081203b473443659bea16d41aa854b0a22104c60481c50ec21cc4396836900360d942a583ed034a17f4226845710c50da62da83550a96144420981c50e621cb4777896d007a021c62b836106cb2bb40de43618b6a0f3a172c2e507a90d561ea872d05cb1cc405dc0bb19fe0b92183cd7d0da62d72172c72313ed056e7f1868a82630ff4172861502b5002e55b8d4f156e138c2828417171e002c2718ab70261073630086a5039904c64078507026221aa0e6c1cd0c39009e1838fb0804b00a401280271d36239210dc21b11c90d1e1a388f4869f05344c6434d89c6165c7d4434193d618044f341279902049a19ac9f50e46272a195c09b0daa122a10fc9e9137239fc4c741c58e5a071410f88190e622eb213ace7304e90c764f188e71385094626f842b04a107e61638543213a1794305820901da07e218dccf101350bf617e82f08633350c13d4311888a194214cc5530ca60a6404942fd83be320215fc44b057d097624b849917b909461fb84ac8473148c12e42179c8627ca0e2c72d0e6207140f0c50f139a3d6410184cb03b3170c6f441c58e6208e40e283ab042e076412889dd08ee0ba40f042518a1e27ac4fb89bb139a3d6475382e906d21d5445785c5169e202c1288bd0838b1cc41d58731038a085c2378239003e) (ReplayFast.packedGroup 6 0x1d040a98ebb01d21664017839b01aa368c0408198805f28ac45a8c43115e2d1c33082b5190a1c1a012c1530c3a3e74137823e8017004c005820d0036002c01280dd01a2025c03b802f118a1fd43ff814300f20e8408184e115a60b1c73b8b510f3e07b430a831880f3004c04b81050d520b1c02f82b7053204a4081402f802604143548143097630b401783a10206322c569822a80ef004c08286a902862bec5a784bb1af21a0461680d50742040c27082c7104a0d7430a8d4280eb368c5908026804b004c01288970ffe002c04b81050d520374068814300ee23145dd884d00ea0b1c73b8b510196009c07084150b3a106427380bf0a1501de0098105028612ec01782c71cee2d4401340758706074470b402f9af21a04070402783da022c02b8d66804b004c0058097020a1aa406e80d115f602b461681608017002c4f382350036004c4f789b11b32274c35488f1185228ac45788b5168e2bec40780ad050e2c346bc874113860e1407d899d1f0239646278291047e038406a87090e16180c1ae8ebb03da20e40738479014a17242c4400b8026002c01288fd141a26dc4ec82e9005e024c013402f805e0a8c03a8ec51c6a034a03ac01313b2283447e88af16622bec1b78d570d020dc414c8ad313e500be00989d9141a23f4013c7171662069a012c00b004a004c80f80271b322e2a013c2e9004d0096005802f00ea198400982e9004a366461483bb0a7e0e8203ac013001600bc1748633121a0ebc4f08717115e22b45a38b4f19ea290c1968da30c420b1c4ac8503165a0dec0cc807b01aa1f4460b81fa805f006c009807c8017004c0058093019a0f3400d8717005e22bc45a88ad11fa28345038afb1886298c25d8d570d021b5455580e10ea205e403b82f505f641040c5863f0e0a35540fa807480ef01e458c82be805f024c1e68717115e2d1c42f8027058e1c5c4578afb097635e44568a43116a310c03b85031cca1aa434080e107b2022c37f40278026024c38b88af168e217c45a8a631a06284c551875321221d442ff80268017004c066801b0016283483480cb005e1c5c7628e350546034e1a789f2805f004c50688fd115e22b457d8a431aae1a045a8850301c2062c820808b13e61d442e383a0803b1c6445a8c43115e2adc45684e1179209d4660803a801703340058549005e0e84271801d0b2a30a200ec013121a0ebc4ca8717058e053445788b5115a1e6c4d58dd300e62d1c5a78b0d1c26305c0738d43018e0072017c0130016150c1d28a2b185222bc2ca84fd168e05ec0dc400b819a034c1d0800b05320092005c0130e3222bc55b8af5069a074c27188ad14862d3c5a383af005e3aec0c78503058e30e4005819917b60b7423140d38e3218cc06986610049034e00988af156e0d1c45689fb17920822066c013203e006c00989b700fb26fc35483c511ca30a438b85950b3a167c4578b4715f613dc1d089b30a86014e38b88ad16a222bc57d8741116a310c0778bc900760664135884303dd009638c88af156e2d3c57d8d7900a62d1c012807c80a71c2c029407d80fa1c62029c7090c0a180c029813081970e142cf80c7205502f61c181d118f902ae1c28aff02a229a203ec8af19ea1c544578afb1af22d1c2ac8f5301aa0a6c5ed82cd07f23e9c53540778cca073c35388af168e2bec5a78cf51af212ec72c8d4301aa0fe409f403b8e3222b458f87450421007e58f8a4309c22e145e4874501c2063c0f6401791be32245e480168027007c0e2876100fa0b9403b81c50ec201f4177801f00261cb4092815d0e6200e41ea80dd09c6336404d82f10512032401d80aa80fb01dc6fa807707aa1cc4396801f0026057406881250512037426382c909c601f466c809b017a0bb41198102817b004c03b872d024a007c0ae873105120b241ea80dd09c6336404d859101921ff4055c819020501f603b83d50026037427180d10e620a24164872d024a007c0ae8cd9013601f41198077015622143a586c301960f52055c1c500261cb4092801f02ba1d84398828905920f5406e84e319b202ac04d407d8026034403b801f038a042405e8885034607143b0801f0e9601f2055c0ab0e9902f606e80c9003e05740e283d509c61d8439882890e5a04943a68367065e181c04d80ab838a0e7c03b866b096101de0e2801f01560e7439683d50026057409282b700ee3c3439880c9051200e41dc83230b06026c1b08833020501de00980ab0e5a131c00f82a307aa049415b84ab012e05740a1873101ba0a24271803902823d043cd879f1be2056c2e485c70136212444784170492091c03b82f10082165c05e85068157007c05585b50e5a1cc4009815d01a2025c0c88289039e0b241ea8dfb0f6a21d443f84e911162b340818e2f098e320c05c8a6f0afe120417340ab8e5a02aa065c1c50ec2007c53e856d09ba2244221808905820602055c013012e0374068801f05460adc00984ab0156138c1ea40ab8266007e009801f02061cb426383d50b8a1cc40a0409189c61c6c5c688af0b2e164c5a7879512ea09bc157403d86360a2200fc1c5003e0e7401e895d003e024404980130e5a0adc04b809b07aa131c09284ab0a3a037439884e3051200e40a08df102b613ec2e385c90506091c2d14091838a0cf41ce80df05fa25b200fc0130416034400f86130e5a)) (q (ReplayFast.packedGroup 6 0x22d457d8b4f1886355c54880a58cb61b545a880a48477082c28e83cd023608ec4e5411b9c2a196c51680ab115e22d44568afb169e310c5218d5715222d4448c85030daa0e5c08d80a4834b157c19b41658b9a338207fc349034a19e40b280fe814b03841ec80a484eb0644135caab028109a64dc8cf113590336066813e84cf16545fb4047808e26c2130c6991831090e5e48398847702b43ff82c90772052e51e8e7714ba1162079cb2108b103060568ac2817b27d452789f680eb08ec4bf404782b202b44e1404580aa2372001c09f01a2025c0828003027a090c3548a3b017a231446388cb17761fd45ff8c430efa01d4125847f008a3b6c0a5841480070f3404f80d1012e04140a1800b09e6011c08180030956049405e8287112e131c61f8bcf15a61bfc2e68b1903321fa41af820b00a2055a001c735000502ce64f8c8b0115000e04f8105012e03443548a9d05120b2405980ad000623143ff8bbb114639dc0794047813e002c02381250182070a023c00b0a96027c04b873501a2041414480b3008e22fa12fc345194a0662009c01308790966009845c84af004c23a424980261ba2122c01320a5005600980148483004c822423d802614f211cc013104d08b60098d02844f004c82e4223802634da110c0130c41085e0098b8a841b004c29f420980263d2a103c01314e107f6009841c83df004c7d741d3802610320e8c0130815073e00983ae8393004c81241c78026174a0e2c0130749070e009820c8373004c1bc41a380263c720c8c01309a506360098f5a8303004c486417f8026285a082c013020905de00989e082d7004c4df415b802626520acc01313dd05060098a12827f004c4fd413380262832098c0130d8904ae00989aa8253004c4e841278d6a0a5208cc16b08e5027e009809f141a26dc0198a07145a22bc05689c900021cd4504410d8a06311204fc0130066002c279809f0126407c38b88af168e217c08685ff0e2e22bc57d8d79168e1aa461483e1164a1d047ce81c902a611f4294410d802613cc0498717115e2d1c42f8287015a414c39a8a0e81bf1ad43a0826f0c39035e32b8717116a298c45780d706ee16c206bcafb013a195c2ff816f1aa210dc12087f8813f004c01989bf0026284c32b85ff0e2e22d4531809f02de22bc48680df0a3a340c555875102f2035c0cd40df8026284c32b85ff0e2e22d4531809f115e24344fd8d0311662aac3a881790471035e1cb82c7198e0ac2069c3810b6100ce019817b001613cc03c803301a6035c06f80512145037e0098f1d041636643308c29145622bc45a88ad168e2bec6218a430d7a355c78c80250a521c2c2488d670e0e1b6c36c835f1cee0c5206bc0d3006601e40bd801305461c5c4578afb1aae2d1c00584f31e3a3c6427c86bd070a14a423384951c3e1bc469040d38026002c0198a0d145622bc4468b4709e60e844fd8ad302f6004c5068a1706f2099c64140a581ae1c12036c6af0b323062023ca430772095c3aa403380f2002c279855f008e19cc01980a500da0184069406d801613cc03c8033014a011c339855f00da263403089f31532037a060c85918a9029633080a48067004c02386730016157c01980cd13f6018647b8445093500ce009800b141a28ac45680e7142e290c4578b47075e3aec023820b00f218cc1e6806d132a0b1c5a885030336066401980f30e6a2742019c013169e24340308bab018200cc16586170561039e0098bcf187e170c406404780f2002c27982a3008e02944d188fd0e2e22bc57d8d5714ea22b452188b518863aec0738c190b32038442284d71c3e140c04540e791fa1abc06a80e1108a135c6608296814b1c5c4578afb1aae29d445a8c43168e3aec6cc86a9185236b42cc811f01c203d43f7884508b6135c64a8d670e0e073c0ac404780260a8c38b88b5161a22bc5a78ebb00f2243450689ab1ba602946d182b90102066c111819903da1e140238bb904f60b1c0c640a5802628341518717115e2d1c03c89ab1bf6374c407880b169e01cc005855f0066101c68387ad0e121c2c30286030826039c05c814f0a36164474082610712029440884890f66391a019c013121a1aac0194109876623543a98b2d02ee148411040f987660082079c3b9199a2cb4278841a81bf01b412c4033858e00ca069c21713b101b6005834900d9033600982ea814b004c0a7890d023e03543f28817040e0e2405283b906c61d4c147824c80f3004c319800b09e626fc47289b700f2082c03e80cd079a05ec11e40cd80fa30a43548a2b115e2bec3a088ad16a2290c45a8c4310162d1c330807680fb30a43548a2b115e2bec3a0815316a222d462186611d76166406680e100fa020401340cd9852166451588ad16a2290c45a8c43115e203c5a386a90cc209bc135827d17aa1bfc384870b0c0639dc013819b107609ec3e7847911260c24186874f196901f638b88ad148622bc5a380e107361f3416783b9199a399427881fa80f3004c4db88e5137e002c27989970cca35c445788b515f6310c3548c29005e1d040a9807911be119c62e4079802626fc61489971ae222bc57d86a90e82239401788ad16a2290c45a8c4310162d1c332807782a61aa4012870b0c02181473b802716521f7c40988570b42016c1268387077207f460e402f98521aa451588af15f6) (q (ReplayFast.packedGroup 6 0x196007817b179e049202dc0111de200ca02bc4e1058e050c08281ed165205d409a88c51196346c3cf860f02be0192024c3a10021010600784928067003c011c2ab00050046007809b0022040c6e1800f01a2008c06e80110066058201ec4210d720942019c1030136050c08282c906e605944518ad306d623143fa827705c6182430580bf00810046007809b007a0d2c0ae80330a3a008c06e80d100a21b540a1810503ea2d443a983c116c2171c0b481ed106e00440ba403d8066003c01180dd0136034401e80c900a2138c062820b0daa050c08283cd058e032c5b085c70b923294096819b03da1efc3c28175032a012446288bf0f5e0ca4072810e807b003c01180ff038500ce007803c8063370c1984023801e070c04d80d1020a008c02b815d06960cc439a8125058e07d401980310a4d015e00781a5038500ce3038a3f0aea1e7c1614023801e070c0d28156802323145fe8036801f006c02b816b00220f3401980c1025601cc0868091038a0564104813f213a24544568ad31486140c5a8819b106a2c7c31984091762199c48a88af156e04fc16380c7115a2b4c521850316a2066c41a81ed1026066445a8b0d030218cc047802300b6097422883891c3e14644a0874f001d031e73780c714d1008e01182b501c10306008803300ae05ac319820b058e043409f80c1038a056438c8e8f01de22bc4568b4f14862f245a8807b0fa2044411181fd035e07ea060cef10021015e00d805681670ef43fc405780ae063c06080b311ca26cc4cb85c5122a1d4407481731a8902ce0608057002200cc0c78ef103d222bc57d8b4f1aae29d459d80ab016605c2060c057031e03044cb8915115e2bec55b86671366239400880331de20e344d88543170a3d5400e86b100a5030602b8011031e014475e8073133224544578afb1aae199c47480331de23d142a185590039015e0c781cb00ae26cc4c080a3116e2d044578afb156e151c008803304160f345a88ad3191606643dd878101d63bc402489b1022a3d5439240578396063c008803304160f3477881bb04361c6445788ad116e2bec5a08d57018203ec0ba868109761ef402787252072015c4c440c1837603044e188eb1e22044a0e5c011022200ca059cc9f01661bd462080e083673d5401d418f803604360088819006502ae1638717015622bc4568afb169e290c6ab8b3b0219046e0d9843a800f3264003410d96a2140c02540f7915e22b457d8a4302ea30b45a885030dea30bc0f640a78b2a138c38b8ebb115e22b455b8afb148608940ba8b510a0607b2048c0111de200ca047c13f0c663bc40ac82590812427202bcb510315012e75d806d08e100460258057025605040b5808f02b60ccc51688ad116a298c32d8181045a1d443a9817914860ccc16381f508d2145c008853080af012c047815b00ae04fc2a3814102d60ccc51688ad163e290c45a8a63115e196c0c0822d15561d440bc80eb031e331c44a8637014d015e105804b028205ac047815b066628b44568a43116a298c62188af169e027c32d83cd0a3a08b40c78cc7034a1d4c0b5815b06661d440bc809f0c2606040ac82230a9225d4048826f072e075402b87c70fda0432047c04b02d603dc16b821f115a290c45a8a630256050432d8181045a1d442e1808f03e604fa047c55703ea023c29840f78236012c11681cb01ee04fa0e5c1cb034a03fa0e5c01b013d046e0258129009633c40a0404b8036012a086c26d06be1c12025c3cd009623941a889b90e2e351c0008aab115e22d43a88afb101e310c5318179045601b475d8f93198e07b40cd830310762fbc08680e11796166c3048aff08f20aea086c7171f26066442187e9116a01b4621835f1a55012e025810d047627d42e287511c021cd408d404b821a08ec4fa809f058e09a402589a50cce072c5a88ad3191609ec622404b813e08ec1638269021a27d408d82670ea217342e58b5104f6311435883830c8a24742a083d30172012c5734269819609a213dc09f170a09a619889e884cf1cd4700410d845608ec0868ed3045608ec2a9809f066e27a407f81f9131d0436163871700da3aec05588af115a2bec5218d5716a2043211dc22b145a22bc57d8a751aae2d3c32d806d0daa3aec3a885c9058e3e4c5478470840f28b44578afb1aae22d46218b4f040d08ae028811a814b2aac32d86d50ea205e451688af15f6355c45a8a6318862d3c34084bb058e0efc547839709d60292103c2c7151e02920fcc4e304cd05d66ab86810976038208dc26902ea046c10f88af169e02b454889cb1332271436a81f2823705d404f811b040e196c516806d115e22b470a8afb169e02b45218b1f0156355c54889c501ea13a40fc81a5008d081e04f89cb13ea02b445787191c6a150419b89e88237082c0ba83cd0236272c4fa80ad01820ee461c87ff0a423ed208dce150cb628b408d80ab115e22d44568afb169e310c5218d571522352c73b80a50daa2d44150844a82eb081c10f88af115a2bec5a780ad1486355c54889cb1332196c11d8a7500da038470a81f512ca14c40ba8d55045508ee10f88af015a272c32d8999116a298c28e86d515561d440bc81f516a209fa10fc915145a2692103c09f041608ec70a827b1396081c05688af0e32150419b80ff043d09ee70a83cd0cb628b403680ab115e) (ReplayFast.packedGroup 6 0xd1c478403b801e001401d865300922c0c1a98595007a22bc57d8aef1479012601d86530a3a003c0028b0300ca22b401ec7190cb6016a01dc51d001e1c5c45788ad15f6290c01d8049016624642e382cf147a399460e803d0eda066402a83e680931c5c456851d00ca003a023c035000500f64568a43115e0ee404a403b80060014018c54b04f211940348003085a096c01d8228801f001401e800f138a00f438b88ad00623c4458f89c30a861d144578afb156e3d5445a8c4311d2272c0238b51042100c64e28031139500f632d89ca801f23a41e68717115e2adc57d800f138600f42ca810b185a138c139804900ae125c5ec403d800a1c5c45a8a6313961b540008aab0ea227340bc80030a3a00f43e18f9312ba0e5c2758998801f000c002854b001d011e36a8bee807715542c88260801f09e4232842d034a421c1424005801e0014010c141031a2aaa002c00f1f66003c00280211202272c4ed8f6b13ea0db401d8e39008e27a42a18e35165e191445c8079024e1df418083d0808f000c1b689f5120213cc0d0898f07a6028c58e87770c8a01e435a804680771c5c2b4803b115e01e457d809d1d422c74023c6b3047d008600780050bfe195c38b88af116a22e45a38afb14c61df442f80df1ed2011c04880d700420594169829300f2274a048c9c513823c444e185e91912150c1084079875a0d6a010c9d506da0eb4079400f800a003c0a08129026604fc2ff8657004101ce2a3884f1ec900861678717115e22b42248824801f000c002800f139227cc0118072801f00140078335001e008400285ff0cae1c5c45788b5168e2adc57d8a6310be037c7b480d700f1003e010800f1202272c02d808f859e03b2007c021000a17fc32b8717115e22d44568b47156e2bec4058a6310be037c7b4816f00f201940b2843706ee003c3a14079938a012478881b3138500860028021066a011e01086570e2e22bc5a3885f01ae0912010c003000a107c7428021139627d44c78023814629147b240218cae1c5c4578b471aa2217c122802302f624b200dc0030abe06d2002c021000a22c400d8aab140d006e01080051162006c12280471202276c4f480930075011e54e8020800b006c28e8047140e272447e89e700f222bc4568a43000a019203cc0030e321524039c035131901961dc82cf1486052a023c01b0a3a2a7448089cb00b61c6445680e9008d016e00189e90a9200d44c7404793960ee41678a430c863994596804680af002c085847b120d012600189c30a9200d44c140479cee0e5a01dc36d0e2e15a445788b906b6167457d877d013a2fd45e88b2105160f42011c6570e2e22bc5a385ff15f6037c4568c190e823aac1bb8529082e035427b829e8037006c010c141026617fc32b81290302147438b88af116a22b45318a430dc205bc1678c39199a39dc41281f70175007e00181df03ae3a040cb401b81261c5c4578b4710be0914074801a800b02cc06b8d5516ba0b3c1dc8ccd000a1794054401b848a024c38b88af168e152c20f8511082605ec4968c6f0c363d72008c4391ad1003e0a48c8e80170b64001c00f0036034411b800b0c26006c0018103001e04f40688143020a0044319824b02420dbc3fa8bff00422efc40e8afb14722e6c6ab8ad31b46007a005c01b0045000e007801b027a03440a181050022000c12582c704320dbc11881eb17fe084c5d7815d01c6002c5688eea80170044546800a8007006c007813d01a2050c08280110c66092c00182c702420dbc30987f517fe03e440e8afb14722e6c6ab8da3165a39dc00fc6af02a211c200dc00f05d2006c00789af02d6239400880791de226c400f89b3071a38d42a188af18762bec2f480339b4600ea00fc01b0022003c03c8d811f062b4200dc01f0036056400782e9006604fc71a88b90efa22b452188af169e05dc163909d177e0dec56983b3172225640f88bbf002218cc5698da312b223ec0cd4033803e003c0bb83b300220ba46ec809e803f007c00782e90066011c40e83b30ea61bec68240478066007c57d8a390dea2ab2019c0490036011c01940498022007c00782e9043a027a023c01f06fa003c174871715fe22bc45c859b15f62d3c3be8d57053a2c84020cda3009500ce028800f05d21c5c4578afb1aae007c1be8aff147212645a7829d015a2cc445680470486271200fc00f05d2027c00888ed0066199c4cd8ef113a6007c0fc8985029a275407b8e34803f003c16382e9013e004477889d3019623b402089d5077638d445788ad15f6355c00f404187420042019c00f05d21c5c4578afb11da006c4e98175115a027c0088b51031620644ea401b801e0ba404f8ef10023003c195800f05d2004400d80330092276c4768d2713a6010451682c703e62e140658206809300cc00782e90036004456d890113d2309c16381a702422e8c5ff8b31017e2ebc08487188083003c17489db13a6196c05380a48067003c174801b0022027c0198adb1202069c59881a5043d00ce00782e90036004404f89db0cb602ac198401b801e088413540119186003e00d800f008201240088103187e1cd409240118066206400840498066004400780d102ae0a2408280ad0ffe19b451e895519990106007805b01ba0124081817b098e01041ab812501a2041403285cd0b960b1c5a880cb00ad)))) (q (q (ReplayFast.packedGroup 6 0x23c44ce89e7004600ba004cab715f6015a002c00500123d240028009003a01c200fc2170672089a00ec003060a00f40028009009200743308ec6803b0014004801f003a22c40d887150eaa1aa445788b5168e2bec621800d177a0c8418f89d5002e274a024c14d000a00244588321086900fe32d8ed28057267419d898680470c944ce401782ca0daa004c009000a011c62b40158046413c19d81068013000c1e68005041600fc02480090036005c00a80b1002200ac1e586a91462198445788b5006a167c2ce8b4718860dd435e88a307b2038437f84850a310126002803d002a0ee4193803f00921d4c08e817b03cd0126001803d079e16cc043403f809200fa00ac015000901260018679080500fe0018005007e00ca01ec1a1000500d65a1871480670c9c113402382560cec0ad401f86420eea00ec32102ed006e193815a802f0c9c4c34015864e260a004c03f000500160048129000a005c00d8191002a3764066401b801206441ef817b02fd00560018137006a04ac0ad82a5002a199c03988ad027e290c09c4017801204a40028133145622b45218017032228f46668b1d0d9e07ac188813e802f00240998a2b115a290c0948181000a30e451e8ccd183a1b3c0f58311027e148404740138102012a008c1370005003e34c800e801b2a9c35e4009800a003477880090036007400f81e9115e2bec7ba8069000a00347788009003a007c0f488ad003622bc57d8ab7007a3dd4632859f002e080c00882570e7a3cbc2a18a930b9a0122008c01d000a00347788009003e07a44578ab7007a006c57d8f7518ca167c00b874100223a8400986671335007e001801b001a00240028683060a22c434c82a50c8a0f7c63d401d800a0034004805a803700140068ef1001205ec00d82ad003e07a44578ab715f600f4034801d0e7e1a6455c841301220eec5878078803f000c0bd8005001a3bc400d82ad00122a941828413054a025200dc003000a00343358009088a360432686ed08aa006c6798e671c1e058a00dc0031b021a443414017800a0034778807900350036004800d125a008c019801f115e2bec6318f190022005a019c00300120034011803303420a8c0d88717004222bc1b38c7b168e3f5449c4033845e22bc57d8f191e563c2a011c00d0012078200cc51318a90036004800d0032007c4578afb18c601a40bd401f8e321c5c11a8a2b0a8627ca00cc003001a00142228019014a1c6438b85410162194c29d400d800600240bd800d003e03642b381a105461c5c4578afb18c6164428a401f801222c41178b1d11ea028a006c005001222c4222854d18aa2a3443180e3030e194c00684550e2e0c4445681eb1486093a00dc0091382270c4e28f11187600ca008c3bb1d4201e2004c003000a002434c801100363bc401a82a5003d006e001801100121a640028035003602c400fc719115e22dc57d8b410e7e357c2ca801c8037000c01a801100121a64002808505461c5c60c88af0b222d1c1e786bd0145004600180090d320014008817b0262072409b803501621c6432288af06ce2bec39f8153003e019c00d401f8906000a00dc003000a02c438c88b71682357c4578afb003605c405081650cce2b4c1b5899c8037000c00280b10e3222dc5a08d5f115e2bec39f88ad00ca270c4e28f110b3a014a008c00300121a641e6800509e63bc4042824102620a8c60c8591003606dc12a81db038207ac1518717115e2bec3a08b470d7a22b45218c19199a002c38b88ad148622d462188af10162d1c4e48b5100ed00260018005008e007c00880b10e3222bc45b8ab715f62d046af8009003a138c2ca84f9094e141200ec0e9138500260018011003e011c002801d0cd604dc55c862b0856108c0f281dd00d6033c00480b700ce03f40448cf307910076001800501621c6445b8b411abe22b44578afb2146006404e866100c900661d0800480270dd40a98719115e223400986d3179e0f7c1ac80f0802727ac4fb801d134d004600f8013003e0014778892d008e00442af841f0a22104c0de83071322008c4fb401180063bc42a68019002206d40438591008b0a8c60c401f8006011c002817b003e02c438c88b71682357c02280a7014722b458f80e90145029e0018005088a0294335862b03ba019a052c8ad148622bc57d8005164e270c6e88c2c808b000c38c8005026e010c074809c803f05ec02380051de2007c02682a30e2e22b45218b1f013e028c07480451839028e4c185011389027e001855f088a31545468b5707e223042ec8279036e3f4c09d86ed04a5007e00280030abe19cc19e808718ee16cc21484df0762007c25681ff0d2a3122030c55f00c10196032816515a60dac0398986813b1c644578afb156e270c6e889c513923c445c28f550cc2014a04ac06901231c644578ab715f6141452340799c46270a00bc06918f619140a98719115e2adc01e88ad111a2bec00b8ea106ea27544e9816509c208443ac86e5048e03c200bc9c11386271400b89c880d308342ca831c80b729e46c0403b81c21e0a010c71715fa3c62007c4e30289001600780210006003c00288b1086a00ec48089cb03a60c5c2a0821f066e0d0c02ac9e90a92263a01dccd1001f003c13a40318062000a007c00f007601541dc818280ab05ec576800e809321441b589ea807b) (ReplayFast.packedGroup 6 0x1b438b88b5188622bc57d800506ae007c4288c350da6054c010401f8e2e22bc57d8013000a0d5c4c889eb00da042c00f8c2c80432fbc04e401f8012024200ec0130e2e22dc5a08d5f01a630ec020400380d201dc001401980163bc4003400b800a011c703800b00fe00ba005c0470e2e22bc57d8ab7000e00141ab84cb00020f3404280c70016006400e859509c6042c6168009044a1abc0484001984e000476640198062001a00ac4970121002e45a8a630026263c03a89908013138c2a480c2800f001c009815b001205642a48133000a0d5c023817f03a21c544578b47111a06e411c8c83179e0f7c14682630356103a004c0070012011c0bf822107bd002600480c7000e001439a80e702fd00260038133028217fc0638005045a002c004800d816e021c2d980c0801708f42e2824880132c4c0954007800e004c00580ad0e2a22bc5a38afb001a002402384f9018e1654015803b13cd00260098007001602b438a88af111a2bec5a388ad0416006402384f9001200942ca83408013004c003800b015a1c544578afb008e3c6427c800900320a9c496820b168e008c38a88af15f62d1c27c892d0b3a3c640a9801300e222b4521888d003e005402540098026001c00580ad000a0f3407d8009018d007e38a88af15f63c6427c859d02a624b45a3800d09ee037c0298d1c8033004c003800b015a1c544578afb0032011c27c801f041a165416d40198026001c00580ad000a0f3407d80090741002e27980c70032002c00c8047125a001c0098c57183216441e74019818e011c00c8089033d006600380050042011c00c80068043019c03180b7010e01ac0418425088e104424f80588017001c319801318ae1c5c45788ad168e2c7c00680810026315c005807c803f0e840034015809e24b401a8715115e2bec27c8153168e1af42ce837f01ea1f1c06a88b7168222b4521888d00260ecc5968015131a282408d825e802b004c02484cf14b5001e00f800506ae001c4968c6f00e6005401084ff212e054c45788b5168e2bec621885f01be3e74070809d09960edc1da8026802b004c00a4007802619fc113817b0066071c2a48006806705ec0098227003e315c84b88ad163e00cc28081ee806705ec00f801318ae425c4578b4710be147445a8a6309e600cc4d2800b140d00ce0228d551f2605a441b8a9d13461b540fa80368053004c02a4025925a13e402b8578800f138c2ca800506ae1c540048f2117b222bc1c0837f00522adc57d880f120e1cfc24b805d024621043dc8e4707fe001a00fc0250416004c0198047125a31bc00e801f00e6085c38b802118322f541c0837f115e22b42ce80a5168e2bec0d684f70f35002638a88af15f61654004873e80670f34002802501f6011c02d80130065016e637892d000a0d5c38b8c19115e167c2ce8b4715f6223442f8741013a037c1328a0714123c1c830400989c6165400283570e2a3c845ec88af04e600a424b800880af166c2cc861d01be02940d681ab0f3613a42bd868f13ed0096044805b00ae082c0238c6f09e6004c0388f1b183222bc45a88ad168e2bec531885f0e82054c1628f9d01be187405281a9035a1e6c01284e90179022600280630112029c0db4081931a14044f9405b808e016c8198073940e0004504405b80ae004c00280b7010e00cc60c859100b3152c0604057925a011e39a8004808b17241e08754807b08845554013808e004c0bb80c7007a390c09f403d8026011c0bb822111aa2aac2e18de9028100ee005899c8027031c0098047000a1cd40cf402f93ea00044fb401d93d200044f54013803a08cc00e8013017e00fa009c005003a004c02d8047007a3d2460c80510b2a00ba009c01304660072009c03d007e0014023801d00a2040402d803d1e92011457f8717116a2c3401d84e3115e2adc11288b90efa203c13986af00ae0e0409187bf00b20acc0094057808e015a020c081008100ee13989d311e226744f483810d5e00ec5f54045808e3d2408085950b32166c106873d11e226741a98b6d0d620ae445c81230efa1efc08c403d817e007601e80c7018a01cc0228595003901ce0a680c7007a03140498047038e165403940c5818a0012063c051000901ce60c8321042d00f60028073007a37142c88045018b1cd40d14045808e3d24022402f93d23094555400b801600ba03ec00b00f9000e17b800281830ec400140bf860a000a05dc85b000502de138800280df01bc00140b3840a000a058cc530005020e0418002815b02c400140ab8d06000a054c2a50005021e0438002814f0e4c00140a580160fa2051cea50005028676f8002813b002c1cd40998552000a04acf3700050246005830e811f3874001408998ee000a042c801000501e6552800280ef036c001407381b2000a035c2f3000501a61ca800280cf0e2c001406583c6000a031c33d0005016e001855701b20b7c031842f02a901660c9816d02ce21aa02bc00b115e2bec616810b04e6138c2ca8ab7044a203c598800506ae276c02b83eb1f26355402c85c903da204c1c34057801609cc002835713a6276c1cd84e31f2635541f5814f028e17242858587013207b2025c9dd0093002c300873f02a600141ab8dad128a3e7406f805d023e0e6c42087e5076623545568e2109e21da2011c6bd13ce0d04012401d8016)) (q (ReplayFast.packedGroup 5 0x414483b902f600040c480071bb21cd400080050006003c06e8097001205740058011022e040a008c001000e0a240ec8c388017000400780dd0512004408180390006001400083b900120a8c04b86a902ba228c2708c8b15a606641b5800b1086231c45f8bbb17fe1e7c62182d50c06057c72d830b042a083c38386230832135a008c3a1000d003e00180010512025c004815d001e04f41d6836d030a0672007c00102f60a241dc8189000e00246f48a8d0142176402683cf00de3a24051809e8013000400380090022092c0bd8b1d0086040a004c73500020014001817b012e002433f8289001e03742718c2d118a22fc404803907721c8c5a88a3d18720b540228b2d011604bc3ef8c8f06c60dd4126400f80020a241dc8001000e19cc0bd8b1d00c2040a005c003000a231400b40098006001c00086990d5202ac04b400780020cac000800301361b540e18009000e0494303800b02ba0d2c626875117fa0b0a005c00100061184042802d0072017c06e4009800205f2003c001015d0016000814280070414000c0050026001c32980010006073c33380a90256023c042806500f200542548ec1012a104c0ac80b90e3222bc55b8a8100a1000e00080070ca6004c001800b0152006400483d70e3222bc55b8afb018e1654007873e8013004c001800b0002315c1e68019015200141ab8719115e22dc55b8afb1682357c06385950216002448340198032000c0df800680330054005c0030546001a001c00b002a00140328001015601e425480950172004c054808520fe22b452188af156e082c211801900a2241c40c8002803300140328001015601e425480950176001c32980b50165005677880008017001c0058235002600040568047000a0f2c4578afb09f21654028400b808e001c0448661054d002639f8dc9029e0052001c01300e20004319898713a627ac4f18c250c4e32245c8845f165a01ec1688d128003001c000865b0281000600480070006002c01f835300ca006406384e30b2a006c00084ca8037001c3298013000a2fc4760844f01290066003865b0051000e00480070016000c016803e8007002400386530026001400180b0801700240038005010a00fa004c093000f0014005800704420f7c39a817e800f004c005815b003205642a4801b0e362d4445a8c430302001c00280850256031c75d8009008a06640f6804702fe1b4c5e7848721361bf422880e08033001c778800b028200f40058007000a02140958141045a011c56a817e8017002c0038019002601c200cc0050026021462b400b800e004c00580a9008e031c00c80130e2e22dc5a08d5f003a) (q (ReplayFast.packedGroup 2 0x231c2f88097056e307c100805e801b001c77880090002131c24580010006002c00780110512025c2af800d02ba0a8c00a88c5118e2eec62185f1039a023413e40158006001c000800f00220a240098099012e317c2c883cf05c1004e0008161002333fc007c00900020492005c0090006000423040098e6a) (ReplayFast.packedGroup 1 0x1c000800f002630fc0818819001200040058003001e001400984c7001a03743a885c70ea60efc2e4819b185a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474026 : (runProg 6 (evenMask 217) (s2474026,get4 s2474026 0) p2474026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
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
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h56 h58 h59 h61 h63 h64 h91 h100 h112 h120 h122 h125 h127 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474026 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3575,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z931,Z4135,Z931,Z931⟩,(R u1 Z1649 1),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z303 71),Z3784,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1103 70),(R Z1901 u69 69),Z2704⟩,⟨⟨Z527,Z3927,Z527,Z527⟩,(R u27 Z1333 27),Z2132,(R u56 Z2882 56)⟩,⟨⟨(R u71 Z721 71),Z4016,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1497,Z2289,Z3351⟩⟩,⟨⟨⟨Z35,Z3617,Z35,Z35⟩,Z976,(R u100 Z1721 100),(R Z2566 u58 58)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3833,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1150 71),(R u70 Z1941 70),(R u56 Z2757 56)⟩,⟨⟨Z575,Z3948,Z575,Z575⟩,(R u27 Z1382 27),Z2177,Z3097⟩,⟨⟨(R u112 Z778 112),Z4039,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1523,(R Z2351 u48 48),Z3410⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3670,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1003,(R u100 Z1777 100),(R Z2620 u59 59)⟩,⟨⟨Z433,Z3874,Z433,Z433⟩,(R Z1212 u120 120),(R u7 Z1978 7),Z2796⟩,⟨⟨Z633,Z3970,Z633,Z633⟩,Z1414,Z2223,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4077,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u63 (R u27 Z1553 27) 63),Z2380,Z3483⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3743,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1057,(R u100 Z1845 100),(R u56 Z2658 56)⟩,⟨⟨Z472,Z3905,Z472,Z472⟩,(R Z1291 u58 58),(R u57 Z2067 57),Z2819⟩,⟨⟨(R u70 Z677 70),Z3994,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1453 u61 61),(R u112 Z2261 112),(R u112 Z3306 112)⟩,⟨⟨Z884,Z4100,Z884,Z884⟩,Z1625,(R u112 Z2466 112),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3589,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z950 u91 91),Z4148,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u1 Z1656 1),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z311 71),Z3792,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1118 7),(R u6 Z1912 6),(R Z2721 u61 61)⟩,⟨⟨Z532,Z3933,Z532,Z532⟩,(R (R u27 Z1344 27) u59 59),(R Z2141 u58 58),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z732 71),Z4022,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1505,(R Z2302 u61 61),Z3373⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3633,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z981,(R u100 Z1730 100),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u1 Z379 1),Z3841,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1156 71),(R u70 Z1950 70),(R u56 Z2764 56)⟩,⟨⟨Z579,Z3954,Z579,Z579⟩,Z1386,(R Z2191 u59 59),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u1 Z795 1),Z4045,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1534,(R u112 Z2357 112),Z3427⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3707,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1022,Z1789,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z443,Z3878,Z443,Z443⟩,(R u57 Z1223 57),(R u71 Z1997 71),(R Z2802 u120 120)⟩,⟨⟨(R u6 Z642 6),Z3976,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1418,Z2239,(R u125 Z3192 125)⟩,⟨⟨Z854,Z4083,Z854,Z854⟩,(R (R Z1583 u91 91) u127 127),(R u63 Z2398 63),Z3495⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3752,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1069 6),(R u100 Z1849 100),Z2675⟩,⟨⟨Z481,Z3911,Z481,Z481⟩,(R Z1295 u58 58),(R u57 Z2076 57),(R u63 Z2824 63)⟩,⟨⟨(R u7 Z691 7),Z3998,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1482,Z2265,Z3318⟩,⟨⟨Z896,Z4117,Z896,Z896⟩,Z1629,(R u112 Z2473 112),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3598,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z954,Z4155,Z954,Z954⟩,(R (R Z1687 u105 105) u113 113),Z2511⟩,⟨⟨Z315,Z3806,Z315,Z315⟩,(R u7 Z1127 7),(R u6 Z1920 6),(R u125 Z2728 125)⟩,⟨⟨Z550,Z3940,Z550,Z550⟩,(R (R u27 Z1348 27) u59 59),(R (R Z2164 u105 105) u122 122),Z3052⟩,⟨⟨Z751,Z4027,Z751,Z751⟩,Z1511,Z2329,Z3380⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3642,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z985,Z1744,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z396 65),Z3860,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u56 Z1170 56),(R u7 Z1962 7),(R u56 Z2768 56)⟩,⟨⟨(R Z601 u5 5),Z3960,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1390,(R Z2196 u59 59),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u1 Z804 1),Z4052,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u27 Z1540 27),Z2361,Z3437⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3716,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1031,(R u100 Z1828 100),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z454,Z3896,Z454,Z454⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z2004 71),(R u56 Z2807 56)⟩,⟨⟨(R u6 Z651 6),Z3982,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1422 u91 91),Z2253,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z863,Z4088,Z863,Z863⟩,(R Z1609 u64 64),(R u112 Z2409 112),Z3505⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3763,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1076 6),Z1860,Z2682⟩,⟨⟨Z496,Z3917,Z496,Z496⟩,(R (R Z1317 u89 89) u122 122),(R u57 Z2083 57),(R (R Z2854 u120 120) u127 127)⟩,⟨⟨(R u7 Z700 7),Z4004,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1487,(R u100 Z2269 100),Z3323⟩,⟨⟨(R u27 Z903 27),Z4123,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1635,(R u112 Z2480 112),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,Z4165,Z958,Z958⟩,Z1710,Z2551⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3828,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1139 71),(R u6 Z1925 6),Z2753⟩,⟨⟨Z554,Z3944,Z554,Z554⟩,(R u27 Z1378 27),(R (R Z2168 u105 105) u122 122),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z771,Z4034,Z771,Z771⟩,Z1518,Z2337,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3661,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z999,(R Z1768 u36 36),(R Z2615 u59 59)⟩,⟨⟨Z421,Z3864,Z421,Z421⟩,(R u56 Z1181 56),(R u7 Z1973 7),Z2785⟩,⟨⟨Z612,Z3966,Z612,Z612⟩,Z1394,(R (R Z2219 u105 105) u123 123),(R (R u125 Z3155 125) u127 127)⟩,⟨⟨Z814,Z4057,Z814,Z814⟩,(R u63 (R u27 Z1547 27) 63),(R u112 Z2369 112),Z3446⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3733,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1048,(R u100 Z1839 100),Z2651⟩,⟨⟨Z463,Z3901,Z463,Z463⟩,Z1269,(R u100 Z2038 100),(R u63 (R u56 Z2814 56) 63)⟩,⟨⟨(R u70 Z667 70),Z3988,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1430,(R u100 Z2257 100),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨⟨Z875,Z4095,Z875,Z875⟩,Z1619,(R u112 Z2415 112),Z3512⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3778,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1095 70),(R Z1875 u5 5),(R u100 Z2689 100)⟩,⟨⟨(R Z521 u91 91),Z3921,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1321 u122 122),Z2124,(R u56 Z2863 56)⟩,⟨⟨(R u7 Z706 7),Z4010,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1492,Z2280,Z3335⟩,⟨⟨(R u27 Z916 27),Z4129,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1639,(R u112 Z2485 112),Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3577,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z937,Z4137,Z937,Z937⟩,(R u1 Z1650 1),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z308 71),Z3786,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1105,(R Z1902 u69 69),Z2707⟩,⟨⟨Z528,Z3928,Z528,Z528⟩,(R u27 Z1334 27),Z2135,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u71 Z723 71),Z4018,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1499,(R Z2297 u61 61),Z3352⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3619,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z977,(R u100 Z1722 100),(R Z2567 u58 58)⟩,⟨⟨(R u1 Z370 1),Z3835,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1152 71),(R u70 Z1944 70),Z2758⟩,⟨⟨Z576,Z3951,Z576,Z576⟩,(R u27 Z1383 27),Z2181,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u112 Z781 112),Z4041,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1525,(R Z2352 u48 48),Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3689,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1004,(R u100 Z1778 100),Z2627⟩,⟨⟨Z434,Z3875,Z434,Z434⟩,(R Z1213 u120 120),(R u71 Z1988 71),Z2797⟩,⟨⟨(R u6 Z635 6),Z3973,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1415,Z2226,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z845,Z4079,Z845,Z845⟩,Z1562,Z2382,Z3488⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3746,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1063 6),(R u100 Z1846 100),(R u56 Z2660 56)⟩,⟨⟨Z474,Z3906,Z474,Z474⟩,(R Z1292 u58 58),(R u57 Z2070 57),(R u63 Z2820 63)⟩,⟨⟨(R u70 Z679 70),Z3995,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1454 u61 61),(R u112 Z2262 112),(R u112 Z3309 112)⟩,⟨⟨Z886,Z4113,Z886,Z886⟩,Z1626,(R u112 Z2469 112),Z3522⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3591,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z951,Z4150,Z951,Z951⟩,(R u65 Z1670 65),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z312 71),Z3801,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1120 7),(R u6 Z1914 6),(R Z2722 u61 61)⟩,⟨⟨Z534,Z3934,Z534,Z534⟩,(R (R u27 Z1345 27) u59 59),(R Z2142 u58 58),(R u57 Z2927 57)⟩,⟨⟨Z735,Z4023,Z735,Z735⟩,Z1508,(R u125 Z2305 125),Z3375⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3635,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z982,(R u100 Z1731 100),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u1 Z383 1),Z3854,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1158,(R u70 Z1951 70),(R u56 Z2765 56)⟩,⟨⟨Z580,Z3957,Z580,Z580⟩,Z1387,(R Z2193 u59 59),(R Z3104 u122 122)⟩,⟨⟨(R u1 Z798 1),Z4046,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u27 Z1535 27),(R u112 Z2358 112),Z3432⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3708,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1025 u5 5),Z1798,(R Z2643 u113 113)⟩,⟨⟨Z450,Z3879,Z450,Z450⟩,(R u57 Z1225 57),(R u71 Z2000 71),(R Z2803 u120 120)⟩,⟨⟨(R u6 Z644 6),Z3979,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1419,(R u112 Z2250 112),(R u125 Z3193 125)⟩,⟨⟨Z856,Z4084,Z856,Z856⟩,(R (R Z1586 u91 91) u127 127),(R u63 Z2399 63),Z3498⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3754,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1071 6),(R u100 Z1850 100),(R u100 Z2676 100)⟩,⟨⟨(R u27 Z484 27),Z3912,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1306,(R u57 Z2078 57),Z2844⟩,⟨⟨(R u7 Z694 7),Z4001,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1483,(R u112 (R u100 Z2266 100) 112),Z3319⟩,⟨⟨Z898,Z4118,Z898,Z898⟩,Z1632,(R u112 Z2474 112),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3599,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z955,Z4156,Z955,Z955⟩,Z1693,Z2541⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3823,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1129 7),(R u6 Z1921 6),Z2730⟩,⟨⟨Z551,Z3941,Z551,Z551⟩,Z1375,(R Z2165 u105 105),Z3072⟩,⟨⟨(R Z761 u48 48),Z4029,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1512,Z2334,Z3382⟩⟩,⟨⟨⟨Z88,Z3644,Z88,Z88⟩,Z986,Z1746,Z2594⟩,⟨⟨(R u65 Z399 65),Z3861,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u56 Z1172 56),(R u7 Z1965 7),Z2770⟩,⟨⟨(R Z602 u5 5),Z3961,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1391,Z2214,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u1 Z806 1),Z4053,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u63 (R u27 Z1541 27) 63),(R u112 Z2366 112),Z3441⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3718,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1034,(R u100 Z1831 100),Z2647⟩,⟨⟨Z457,Z3897,Z457,Z457⟩,(R u57 (R u27 Z1232 27) 57),Z2005,(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨(R u6 Z653 6),Z3983,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1425 u91 91),(R u112 (R u100 Z2254 100) 112),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z866,Z4091,Z866,Z866⟩,(R Z1610 u64 64),(R u112 Z2410 112),Z3508⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3769,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u6 Z1077 6),Z1866,(R u100 Z2683 100)⟩,⟨⟨Z501,Z3918,Z501,Z501⟩,(R (R Z1318 u89 89) u122 122),Z2117,(R (R Z2856 u120 120) u127 127)⟩,⟨⟨(R u7 Z701 7),Z4005,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1488,Z2276,Z3328⟩,⟨⟨Z905,Z4125,Z905,Z905⟩,Z1636,(R u112 Z2482 112),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3614,(R u65 Z32 65),(R u65 Z32 65)⟩,Z972,(R Z1715 u36 36),(R Z2562 u58 58)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3829,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1142 71),(R u70 Z1935 70),(R u56 Z2754 56)⟩,⟨⟨Z556,Z3945,Z556,Z556⟩,(R u27 Z1379 27),(R Z2169 u122 122),(R (R Z3076 u58 58) u59 59)⟩,⟨⟨(R u112 Z772 112),Z4035,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1519,Z2339,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3663,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1000,(R Z1769 u36 36),(R Z2616 u59 59)⟩,⟨⟨Z424,Z3866,Z424,Z424⟩,Z1184,(R u7 Z1974 7),Z2786⟩,⟨⟨Z613,Z3967,Z613,Z613⟩,Z1395,(R (R Z2220 u105 105) u123 123),Z3158⟩,⟨⟨(R u65 Z821 65),Z4058,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u63 Z1549 63),(R u112 Z2371 112),Z3469⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3735,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1051 u69 69),(R u100 Z1840 100),(R u56 Z2652 56)⟩,⟨⟨Z466,Z3902,Z466,Z466⟩,Z1274,(R u112 Z2039 112),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨(R u70 Z670 70),Z3989,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1440,(R u100 Z2258 100),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨⟨Z876,Z4096,Z876,Z876⟩,Z1620,(R Z2434 u127 127),Z3515⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3780,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1099 70),Z1884,(R u100 Z2693 100)⟩,⟨⟨(R Z524 u91 91),Z3922,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u27 Z1323 27),Z2126,(R u56 Z2866 56)⟩,⟨⟨(R u71 Z714 71),Z4011,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1493,Z2281,Z3337⟩,⟨⟨Z921,Z4130,Z921,Z921⟩,Z1640,(R u112 Z2486 112),Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3578,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z945 u91 91),Z4138,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u1 Z1653 1),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z309 71),Z3787,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1110,Z1905,Z2712⟩,⟨⟨Z529,Z3929,Z529,Z529⟩,(R u27 Z1336 27),(R Z2138 u58 58),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4019,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1500,(R Z2299 u61 61),Z3353⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3620,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z978,Z1724,Z2580⟩,⟨⟨(R u1 Z373 1),Z3837,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1153 71),(R u70 Z1947 70),Z2760⟩,⟨⟨Z577,Z3952,Z577,Z577⟩,(R u27 Z1384 27),Z2183,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u112 Z784 112),Z4042,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1526,(R Z2353 u48 48),Z3417⟩⟩,⟨⟨⟨Z141,Z3690,Z141,Z141⟩,Z1013,(R u100 Z1780 100),Z2639⟩,⟨⟨Z437,Z3876,Z437,Z437⟩,(R Z1215 u120 120),(R u71 Z1993 71),(R Z2800 u120 120)⟩,⟨⟨(R u6 Z638 6),Z3974,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1416,Z2227,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z847,Z4080,Z847,Z847⟩,Z1563,(R u63 Z2394 63),Z3489⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3749,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1065 6),(R u100 Z1847 100),Z2662⟩,⟨⟨(R u27 Z477 27),Z3907,(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1293 u58 58),(R u57 Z2072 57),(R u63 Z2821 63)⟩,⟨⟨Z686,Z3996,Z686,Z686⟩,(R Z1475 u89 89),(R u100 Z2263 100),(R (R Z3312 u120 120) u127 127)⟩,⟨⟨Z889,Z4114,Z889,Z889⟩,Z1627,(R u112 Z2470 112),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z952,Z4151,Z952,Z952⟩,(R u65 Z1673 65),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z313 71),Z3803,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1124 7),(R u6 Z1915 6),(R Z2724 u61 61)⟩,⟨⟨Z537,Z3935,Z537,Z537⟩,(R (R u27 Z1346 27) u59 59),(R Z2143 u58 58),(R u57 Z2928 57)⟩,⟨⟨Z739,Z4025,Z739,Z739⟩,Z1509,(R u125 Z2316 125),Z3376⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3637,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z983,(R u100 Z1733 100),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u1 Z386 1),Z3858,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1163,Z1952,(R u56 Z2766 56)⟩,⟨⟨Z590,Z3958,Z590,Z590⟩,Z1388,(R Z2194 u59 59),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u1 Z800 1),Z4049,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u63 Z1538 63),(R u112 Z2359 112),Z3433⟩⟩,⟨⟨⟨Z188,Z3710,Z188,Z188⟩,(R Z1027 u5 5),(R u100 Z1826 100),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z451,Z3881,Z451,Z451⟩,(R u57 Z1226 57),(R u71 Z2002 71),(R Z2805 u120 120)⟩,⟨⟨(R u6 Z648 6),Z3980,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1420,(R u100 Z2251 100),(R Z3210 u122 122)⟩,⟨⟨Z858,Z4085,Z858,Z858⟩,Z1587,(R u63 Z2401 63),Z3500⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3756,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1073 6),(R u100 Z1851 100),Z2677⟩,⟨⟨(R u27 Z490 27),Z3913,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1309,(R u57 Z2080 57),Z2845⟩,⟨⟨(R u7 Z695 7),Z4002,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1485,(R u112 (R u100 Z2267 100) 112),Z3320⟩,⟨⟨(R u27 Z900 27),Z4120,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1633,(R u112 Z2475 112),Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3602,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z956,Z4159,Z956,Z956⟩,Z1699,Z2545⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3826,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1130 7),(R u6 Z1923 6),Z2742⟩,⟨⟨Z552,Z3942,Z552,Z552⟩,(R u27 Z1376 27),(R (R Z2166 u105 105) u122 122),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨(R Z763 u48 48),Z4030,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1513,Z2335,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3645,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z996,Z1760,Z2607⟩,⟨⟨(R u65 Z405 65),Z3862,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u56 Z1176 56),(R u7 Z1967 7),Z2771⟩,⟨⟨(R Z604 u5 5),Z3962,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1392,(R (R Z2217 u105 105) u123 123),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u1 Z808 1),Z4054,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u63 Z1543 63),(R u112 Z2367 112),Z3443⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3719,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1037,(R u100 Z1834 100),(R u56 Z2648 56)⟩,⟨⟨Z459,Z3899,Z459,Z459⟩,(R u57 Z1234 57),Z2011,(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨(R u70 Z661 70),Z3984,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1426 u91 91),(R u112 Z2255 112),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z868,Z4092,Z868,Z868⟩,(R Z1612 u64 64),(R u112 Z2412 112),Z3509⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3775,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1084,Z1869,(R u100 Z2687 100)⟩,⟨⟨Z504,Z3919,Z504,Z504⟩,(R (R Z1319 u89 89) u122 122),Z2119,(R u56 Z2860 56)⟩,⟨⟨(R u7 Z703 7),Z4006,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1490,Z2277,Z3331⟩,⟨⟨(R u27 Z907 27),Z4126,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1637,(R u112 Z2483 112),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3615,(R u65 Z33 65),(R u65 Z33 65)⟩,Z973,(R Z1716 u36 36),(R Z2563 u58 58)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3830,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1144 71),(R u70 Z1938 70),(R u56 Z2755 56)⟩,⟨⟨Z561,Z3946,Z561,Z561⟩,(R u27 Z1380 27),Z2170,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R u112 Z775 112),Z4037,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1520,Z2346,Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3665,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1001,(R u100 Z1774 100),(R Z2618 u59 59)⟩,⟨⟨Z428,Z3868,Z428,Z428⟩,Z1194,(R u7 Z1976 7),Z2787⟩,⟨⟨Z619,Z3968,Z619,Z619⟩,Z1412,(R Z2221 u123 123),Z3178⟩,⟨⟨(R u65 Z824 65),Z4060,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u63 Z1550 63),Z2372,Z3470⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3737,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1053 u69 69),(R u100 Z1841 100),(R u56 Z2654 56)⟩,⟨⟨Z468,Z3903,Z468,Z468⟩,Z1277,(R u112 (R u100 Z2042 100) 112),(R u63 Z2817 63)⟩,⟨⟨(R u70 Z673 70),Z3990,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1450 u61 61),Z2259,(R u112 Z3302 112)⟩,⟨⟨Z880,Z4097,Z880,Z880⟩,Z1623,(R u112 Z2463 112),Z3517⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3782,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1100 70),Z1886,(R Z2695 u120 120)⟩,⟨⟨(R Z525 u91 91),Z3925,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u27 Z1327 27),Z2128,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u71 Z717 71),Z4012,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1494,Z2283,Z3339⟩,⟨⟨Z925,Z4133,Z925,Z925⟩,(R u1 Z1644 1),(R u112 Z2487 112),Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3579,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z948 u91 91),Z4147,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u1 Z1655 1),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z310 71),Z3789,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1116 7),(R u6 Z1909 6),Z2713⟩,⟨⟨Z531,Z3930,Z531,Z531⟩,(R u27 Z1339 27),(R Z2140 u58 58),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4021,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1502,(R Z2301 u61 61),Z3372⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3632,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z979,Z1727,Z2583⟩,⟨⟨(R u1 Z376 1),Z3839,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1155 71),(R u70 Z1949 70),Z2761⟩,⟨⟨Z578,Z3953,Z578,Z578⟩,(R u27 Z1385 27),Z2188,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z786,Z4043,Z786,Z786⟩,Z1531,(R u112 Z2356 112),Z3425⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3696,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1019,Z1786,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z440,Z3877,Z440,Z440⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z1994 71),(R Z2801 u120 120)⟩,⟨⟨(R u6 Z641 6),Z3975,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1417,Z2233,(R u125 Z3187 125)⟩,⟨⟨Z849,Z4081,Z849,Z849⟩,(R (R Z1582 u91 91) u127 127),(R u63 Z2396 63),Z3491⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3750,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1067 6),(R u100 Z1848 100),(R u56 Z2665 56)⟩,⟨⟨(R u27 Z480 27),Z3908,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1294 u58 58),(R u57 Z2074 57),(R u63 Z2823 63)⟩,⟨⟨(R u7 Z688 7),Z3997,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1481,(R u100 Z2264 100),Z3317⟩,⟨⟨Z894,Z4116,Z894,Z894⟩,Z1628,(R u112 Z2471 112),Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z953,Z4153,Z953,Z953⟩,(R u65 Z1679 65),(R u57 Z2506 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3805,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1126 7),(R u6 Z1918 6),(R Z2725 u61 61)⟩,⟨⟨Z548,Z3936,Z548,Z548⟩,(R (R u27 Z1347 27) u59 59),Z2161,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z745,Z4026,Z745,Z745⟩,Z1510,(R Z2324 u105 105),Z3378⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3641,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z984,Z1736,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z391,Z3859,Z391,Z391⟩,Z1168,Z1958,(R u56 Z2767 56)⟩,⟨⟨Z599,Z3959,Z599,Z599⟩,Z1389,(R Z2195 u59 59),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u1 Z802 1),Z4050,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u27 Z1539 27),Z2360,Z3434⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3713,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1029 u5 5),(R u100 Z1827 100),(R Z2645 u123 123)⟩,⟨⟨Z453,Z3895,Z453,Z453⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z2003 71),Z2806⟩,⟨⟨(R u6 Z650 6),Z3981,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1421,Z2252,(R u63 Z3231 63)⟩,⟨⟨Z860,Z4087,Z860,Z860⟩,Z1589,(R Z2404 u48 48),Z3501⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3757,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1074 6),Z1852,(R u100 Z2681 100)⟩,⟨⟨(R u27 Z493 27),Z3914,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1312,(R u57 Z2081 57),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨(R u7 Z697 7),Z4003,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1486,(R u112 Z2268 112),Z3321⟩,⟨⟨Z902,Z4121,Z902,Z902⟩,Z1634,(R u112 Z2476 112),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3603,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z957,Z4160,Z957,Z957⟩,Z1701,Z2548⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3827,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1132,(R u6 Z1924 6),(R Z2749 u113 113)⟩,⟨⟨Z553,Z3943,Z553,Z553⟩,(R u27 Z1377 27),(R (R Z2167 u105 105) u122 122),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u112 Z769 112),Z4032,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1514,Z2336,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3651,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z998,Z1763,Z2610⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3863,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u56 Z1178 56),(R u7 Z1968 7),Z2784⟩,⟨⟨Z607,Z3965,Z607,Z607⟩,Z1393,(R Z2218 u105 105),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u1 Z811 1),Z4056,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u63 Z1544 63),(R u112 Z2368 112),Z3445⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3722,(R u6 Z260 6),(R u6 Z260 6)⟩,Z1043,(R u100 Z1837 100),Z2649⟩,⟨⟨Z460,Z3900,Z460,Z460⟩,(R u57 Z1235 57),(R (R Z2033 u36 36) u48 48),(R u56 Z2812 56)⟩,⟨⟨(R u70 Z664 70),Z3987,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1428,(R u112 Z2256 112),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z873,Z4093,Z873,Z873⟩,(R Z1613 u64 64),(R u112 Z2413 112),Z3510⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3776,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1089 70),(R Z1874 u5 5),Z2688⟩,⟨⟨Z507,Z3920,Z507,Z507⟩,(R (R Z1320 u89 89) u122 122),Z2122,(R u56 Z2862 56)⟩,⟨⟨(R u7 Z704 7),Z4009,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1491,Z2278,Z3333⟩,⟨⟨(R u27 Z913 27),Z4127,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1638,(R u112 Z2484 112),Z3568⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3616,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z975,(R u100 Z1720 100),(R Z2565 u58 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3832,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1148 71),(R u70 Z1940 70),(R u56 Z2756 56)⟩,⟨⟨Z568,Z3947,Z568,Z568⟩,(R u27 Z1381 27),Z2175,Z3096⟩,⟨⟨Z777,Z4038,Z777,Z777⟩,Z1522,Z2348,Z3408⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3668,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1002,(R u100 Z1775 100),(R Z2619 u59 59)⟩,⟨⟨Z431,Z3873,Z431,Z431⟩,Z1200,(R u7 Z1977 7),Z2788⟩,⟨⟨(R Z627 u69 69),Z3969,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1413,(R (R Z2222 u105 105) u123 123),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4061,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u63 (R u27 Z1552 27) 63),Z2374,Z3472⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3742,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1055 u69 69),(R u100 Z1844 100),Z2656⟩,⟨⟨Z469,Z3904,Z469,Z469⟩,Z1286,(R u112 (R u100 Z2048 100) 112),Z2818⟩,⟨⟨(R u70 Z676 70),Z3993,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1451 u61 61),(R u112 (R u100 Z2260 100) 112),Z3303⟩,⟨⟨Z882,Z4099,Z882,Z882⟩,Z1624,(R u112 Z2464 112),Z3519⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3783,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1102 70),(R Z1900 u69 69),Z2700⟩,⟨⟨(R Z526 u91 91),Z3926,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u27 Z1328 27),Z2130,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4015,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1496,Z2287,Z3341⟩,⟨⟨Z928,Z4134,Z928,Z928⟩,(R u1 Z1647 1),(R u57 Z2490 57),Z3574⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474026 ok2474026)
