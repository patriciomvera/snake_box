import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (lf 286739) (lf 12282405043) (lf 14027432133) (lf 208915598770268)) (node (lf 819742003801809042) (lf 106115288719513) (lf 12765561280206010400794) (lf 3408169)) (node (lf 14966579355) (lf 69823350956091) (lf 15369789635) (lf 3539315)) (node (lf 58827831877675) (lf 14295802051) (lf 130307900334251) (lf 125356808634426))) (node (node (lf 1433759) (lf 101716973740181) (lf 16040730831) (lf 17114718399)) (node (lf 1269787) (lf 105016045559963) (lf 68725718605853) (lf 3473719)) (node (lf 87650737709102135901454371) (lf 140200686117039) (lf 128108474425509) (lf 3539325)) (node (lf 1053944579064422562) (lf 15503777987) (lf 68726792429645) (lf 139650862661696))) (node (node (lf 29139004497941) (lf 101717107957911) (lf 5839151171) (lf 3227907)) (node (lf 981886983952629915) (lf 33539064504349) (lf 6376087639) (lf 3342661)) (node (lf 6778363941) (lf 35738356260913) (lf 13208364209916567142438) (lf 128653061865496)) (node (lf 8707709976289488486564) (lf 1044949476048404616) (lf 69826438324327) (lf 138552827412566))) (node (node (lf 954862087519273109) (lf 35737953558553) (lf 14899929238) (lf 3244303)) (node (lf 14832607389) (lf 139100906021037) (lf 1004422578034032798) (lf 3457381)) (node (lf 56628540203047) (lf 7121298999747529801888) (lf 136904835916005) (lf 139650057355316)) (node (lf 8781505959783715651750) (lf 120410416439491) (lf 1144045712696983758) (lf 1917034)))) (node (node (node (lf 1597603) (lf 12550856883) (lf 15906480325) (lf 1711436585126035516)) (node (lf 1253401) (lf 136902151184565) (lf 121510733373595) (lf 3260715)) (node (lf 8191210140627843104918) (lf 69823216705591) (lf 15504007331) (lf 3424633)) (node (lf 10994736881380318609451) (lf 125908377182403) (lf 129207851638955) (lf 136351925076026))) (node (node (lf 1812111379) (lf 103915996881045) (lf 14966972615) (lf 17114833089)) (node (lf 10404224882845128286226) (lf 105015911276699) (lf 68725718556701) (lf 3391803)) (node (lf 15235063971) (lf 140200551866551) (lf 130307766132901) (lf 3441023)) (node (lf 7315267629) (lf 118211393151171) (lf 130307900350669) (lf 126458065109076))) (node (node (lf 99516071190675) (lf 105015642742935) (lf 5704933397) (lf 3449251)) (node (lf 6241361947) (lf 68723839311917) (lf 8523604055) (lf 3342681)) (node (lf 125905692565667) (lf 11806208974138999439392) (lf 131407143526567) (lf 139648178307096)) (node (lf 4228243495) (lf 1663051) (lf 69826438324271) (lf 139652607492186))) (node (node (lf 47832446984211) (lf 66524279136281) (lf 712789) (lf 3178773)) (node (lf 6375612447) (lf 139101174472885) (lf 1585318752055590944) (lf 3424615)) (node (lf 127005875364007) (lf 13356277955) (lf 136355080093924) (lf 117659958689846)) (node (lf 106114751783085) (lf 981897982156300482) (lf 1144045712428351662) (lf 2031736)))) (node (node (node (lf 1245321) (lf 12550824083) (lf 7449747535) (lf 139104060407996)) (node (lf 101715094462613) (lf 1116998273120780468) (lf 999920078253801626) (lf 3375413)) (node (lf 10625612834976808796184) (lf 96111964126363120197550110) (lf 1876069) (lf 3187075)) (node (lf 129204227498147) (lf 125908377247941) (lf 1062978719843958954) (lf 117660629778496))) (node (node (lf 12013707411) (lf 846776247694688404) (lf 1712209) (lf 139654890193088)) (node (lf 120407060603027) (lf 855787295844221082) (lf 139103053766861) (lf 3277119)) (node (lf 12013887651) (lf 140200551833759) (lf 1062977070778040484) (lf 100065759117336)) (node (lf 12684992683) (lf 1035945575865442498) (lf 139104127590605) (lf 138552693194836))) (node (node (lf 117110136283283) (lf 855785096552431766) (lf 14765695124) (lf 3178761)) (node (lf 10537361557) (lf 95509714830349899919622172) (lf 122610245099727) (lf 3490139)) (node (lf 125355869642914) (lf 12953575609) (lf 1044962122311188646) (lf 117659824472116)) (node (lf 11879702695) (lf 58829979639883) (lf 13503584176538181550126) (lf 136354743648356))) (node (node (lf 100615582834835) (lf 3825639449) (lf 991317) (lf 3424537)) (node (lf 4228112407) (lf 139100905971869) (lf 6778806339) (lf 3309933)) (node (lf 126456052433063) (lf 15235342531) (lf 61030076801067) (lf 128655075131446)) (node (lf 3691421747) (lf 5167996997) (lf 203416228479026) (lf 139654620758136)))) (node (node (node (lf 1679517) (lf 11363464596172608782356) (lf 7449862223) (lf 210015244632126)) (node (lf 828750302635278484) (lf 11584834534455804051482) (lf 6241869909) (lf 3522869)) (node (lf 105563922088092) (lf 140200686117051) (lf 13134568224772871192612) (lf 3416479)) (node (lf 129205167055019) (lf 56630687948871) (lf 59930565189709) (lf 128655746220096))) (node (node (lf 801725406134829203) (lf 11437260579666835947542) (lf 6107603027) (lf 3162371)) (node (lf 120409073901723) (lf 1548349) (lf 995415378645057692) (lf 3440961)) (node (lf 3557072931) (lf 9371810785588751483038) (lf 1892455) (lf 117657945423896)) (node (lf 15906250925) (lf 15638077637) (lf 1067481769849749676) (lf 126458199326806))) (node (node (lf 117110136348821) (lf 3825655861) (lf 1761367) (lf 3260685)) (node (lf 12684894365) (lf 139101174472891) (lf 140202699612319) (lf 3514795)) (node (lf 6912532515) (lf 12953559225) (lf 66527500755045) (lf 128654940913716)) (node (lf 16040452267) (lf 129206509478091) (lf 140203773485263) (lf 1884262))) (node (node (lf 118209782161559) (lf 8120639513) (lf 1794139) (lf 3522847)) (node (lf 12819112095) (lf 9298023808194401632412) (lf 6913024035) (lf 3482023)) (node (lf 7046897701) (lf 55531042021443) (lf 131407546245347) (lf 139650191573046)) (node (lf 3959873587) (lf 14027432139) (lf 206716307046456) (lf 3959873587))))) (node (node (node (node (lf 141841429446674) (lf 12550840499) (lf 14832771277) (lf 208915598770236)) (node (lf 963857191877664914) (lf 136902151184567) (lf 12765570287405265141786) (lf 3522857)) (node (lf 12819095703) (lf 35738356211759) (lf 15369789603) (lf 3252619)) (node (lf 58827831861283) (lf 15369543875) (lf 130307900137643) (lf 126456320278586))) (node (node (lf 1695903) (lf 103915996995733) (lf 13893198023) (lf 17114587327)) (node (lf 50031738724379) (lf 103916399648923) (lf 8389369941) (lf 3506487)) (node (lf 11208532131) (lf 140200686117023) (lf 130307497681061) (lf 3359103)) (node (lf 1417261) (lf 14430101703) (lf 68726792429613) (lf 117661971955796))) (node (node (lf 46732801155093) (lf 105015777091751) (lf 6107586627) (lf 3260675)) (node (lf 981886983818403986) (lf 68723570860085) (lf 6376087631) (lf 3342663)) (node (lf 6778429477) (lf 11806208975238779568176) (lf 128108608643239) (lf 1245208)) (node (lf 1433647) (lf 127556637982856) (lf 61030076833871) (lf 139652339056726))) (node (node (lf 1237015) (lf 66524816023607) (lf 14430027926) (lf 3260687)) (node (lf 8117414157133615939732) (lf 139100906021021) (lf 1144036915530088606) (lf 3539301)) (node (lf 100617059360931) (lf 1597507) (lf 15638257893) (lf 102266795671606)) (node (lf 1450033) (lf 129206509461699) (lf 1144045712696983726) (lf 136355146301546)))) (node (node (node (lf 13020446866) (lf 12282388643) (lf 15906611405) (lf 16980484317)) (node (lf 84626873552489231146975240) (lf 136901614280857) (lf 122610245001371) (lf 3309867)) (node (lf 4362346527) (lf 69823216705583) (lf 15772442819) (lf 3449251)) (node (lf 102816082665643) (lf 14295867589) (lf 1071986469458690250) (lf 138550948364346))) (node (node (lf 3422773267) (lf 846777897163571364) (lf 16040714439) (lf 17114800321)) (node (lf 10404368998033204142098) (lf 105015911211163) (lf 121510733455565) (lf 3440955)) (node (lf 11476983971) (lf 140200551866543) (lf 128108474179749) (lf 3506559)) (node (lf 4094009381) (lf 127007486173379) (lf 130307900350637) (lf 128657088397396))) (node (node (lf 117108257235091) (lf 855785096552530086) (lf 46734814781461) (lf 3482023)) (node (lf 6241394717) (lf 68723839311901) (lf 8523604047) (lf 3359067)) (node (lf 125906229436579) (lf 106115691421881) (lf 131407143297191) (lf 100067638165556)) (node (lf 7449468967) (lf 50033081294923) (lf 69826438291535) (lf 126459138850916))) (node (node (lf 47832447049751) (lf 4362543157) (lf 8120885333) (lf 3227925)) (node (lf 2080595991) (lf 139101174472877) (lf 1859683) (lf 3457383)) (node (lf 100067236438178) (lf 13624713411) (lf 1925227) (lf 119858981978166)) (node (lf 12886352046) (lf 1053955576194228418) (lf 811091) (lf 2064508)))) (node (node (node (lf 368669) (lf 6863008549520194945170) (lf 7449731147) (lf 2089087)) (node (lf 101715094462601) (lf 1116998273120780440) (lf 120960977551514) (lf 3391797)) (node (lf 106113677910169) (lf 106115691405495) (lf 13134568226422340206660) (lf 3219847)) (node (lf 129205167038635) (lf 1026937276964839618) (lf 1071985919098699946) (lf 119859653066816))) (node (node (lf 10403111059) (lf 846777897163456660) (lf 184723389923404) (lf 17047716032)) (node (lf 120409073885339) (lf 855787295844155546) (lf 139103053766813) (lf 3350935)) (node (lf 15235113123) (lf 7084410014100092207262) (lf 1044961022799544484) (lf 102264782405656)) (node (lf 15906218155) (lf 15637995717) (lf 139104127590573) (lf 139652204838996))) (node (node (lf 99516339658901) (lf 855784546461073558) (lf 14295793812) (lf 3178765)) (node (lf 12684861595) (lf 106115557187765) (lf 140202699612375) (lf 3318163)) (node (lf 125356406513826) (lf 106115691323553) (lf 1071984270166769830) (lf 119858847760436)) (node (lf 12819243183) (lf 58829979607107) (lf 140203773485287) (lf 138553766936676))) (node (node (lf 118207768879251) (lf 8120639541) (lf 696345) (lf 3195163)) (node (lf 6375596055) (lf 7084401006900703232156) (lf 6778806307) (lf 3285391)) (node (lf 3288653861) (lf 15235375299) (lf 13355938164705535475786) (lf 1490998)) (node (lf 3959857203) (lf 6241755205) (lf 1859763) (lf 139654889193596)))) (node (node (node (lf 1679533) (lf 11363446580124630417428) (lf 14027448523) (lf 210015244501054)) (node (lf 828746454143238280) (lf 11584825526706189451290) (lf 8389369947) (lf 3359031)) (node (lf 105563922088088) (lf 106115691372719) (lf 13134568226422339960868) (lf 3441021)) (node (lf 129205167022243) (lf 1468220762757849154) (lf 59930565189677) (lf 1572928))) (node (node (lf 1220629) (lf 11437233557518980268054) (lf 5704933443) (lf 3187075)) (node (lf 120409073868947) (lf 35738222026805) (lf 1135028616763637916) (lf 3522881)) (node (lf 6778298403) (lf 9371810785588483047582) (lf 13208364209916567371846) (lf 119856968712216)) (node (lf 12684992677) (lf 15637979273) (lf 1135037413930401964) (lf 128657222615126))) (node (node (lf 810733705035423890) (lf 31339772813337) (lf 52232641470487) (lf 3293453)) (node (lf 14832378013) (lf 103916399665325) (lf 140202699579599) (lf 3375461)) (node (lf 6912598055) (lf 12953559217) (lf 7047274597) (lf 1474612)) (node (lf 12819226791) (lf 120410282221763) (lf 140203773485231) (lf 136354877866086))) (node (node (lf 118208171532435) (lf 106115288719541) (lf 12765570287955625001034) (lf 3211553)) (node (lf 14966595743) (lf 9298023808193998979228) (lf 7181459523) (lf 3359091)) (node (lf 10920940896786848202788) (lf 55531042086981) (lf 131407546245323) (lf 105565599039546)) (node (lf 3691405347) (lf 13758980293) (lf 16712016057) (lf 3691405347))))) (node (node (node (node (lf 1335443) (lf 12148170915) (lf 15906513101) (lf 208915598639164)) (node (lf 963870386419859607) (lf 136901614297241) (lf 122610379350219) (lf 3162411)) (node (lf 14966579351) (lf 35738356211743) (lf 15772475619) (lf 3375481)) (node (lf 10994520702001000833058) (lf 117111747289283) (lf 131407411962059) (lf 128655343566906))) (node (node (lf 1695919) (lf 99517816152213) (lf 14966972619) (lf 140203706269886)) (node (lf 50029859659795) (lf 103916399583387) (lf 8389369933) (lf 3522871)) (node (lf 11476967587) (lf 105015911309487) (lf 125909316706469) (lf 3383707)) (node (lf 7315234859) (lf 15503843527) (lf 13429720636300764741676) (lf 119860995244116))) (node (node (lf 46732801187861) (lf 105015777091735) (lf 6107586579) (lf 3326211)) (node (lf 2214830107) (lf 35738221977629) (lf 8523604059) (lf 3195211)) (node (lf 55528894341157) (lf 11806208975238779568160) (lf 131407277777095) (lf 136349643374616)) (node (lf 7449485359) (lf 127557309087880) (lf 61030076833839) (lf 126458467762266))) (node (node (lf 30238650343447) (lf 3825655833) (lf 122060220711062) (lf 3293455)) (node (lf 2214846491) (lf 106115557138605) (lf 1144036915530023070) (lf 3359079)) (node (lf 127005338427555) (lf 4765294659) (lf 16712016103) (lf 105565330604086)) (node (lf 4362477615) (lf 129207314800843) (lf 1076488969238724782) (lf 138554169589866)))) (node (node (node (lf 1122313) (lf 12282388627) (lf 8707854109071898132676) (lf 16980484285)) (node (lf 88520954929301) (lf 136902151184537) (lf 122060556427466) (lf 3178801)) (node (lf 4362346525) (lf 69823216705567) (lf 15772442787) (lf 3473785)) (node (lf 129204361732267) (lf 15369609413) (lf 1071986469458690218) (lf 139650460008506))) (node (node (lf 10134659219) (lf 846777897163571348) (lf 16040845519) (lf 16980582593)) (node (lf 120407194837147) (lf 102816351084699) (lf 139103053766869) (lf 3522875)) (node (lf 12013854883) (lf 140200551866527) (lf 130307497435301) (lf 3539327)) (node (lf 11879686315) (lf 127008023044291) (lf 139104127639757) (lf 1736788))) (node (node (lf 99516339626131) (lf 855785096552530070) (lf 121510330671253) (lf 3547567)) (node (lf 4093878293) (lf 68723570810925) (lf 8523603999) (lf 3391835)) (node (lf 125906229502117) (lf 12953575613) (lf 1071984270166999238) (lf 102266661453876)) (node (lf 7449600047) (lf 58829040083011) (lf 69826438291503) (lf 128658162139236))) (node (node (lf 10256777031044749778962) (lf 35737953542169) (lf 991319) (lf 3277077)) (node (lf 4228112411) (lf 139101174472861) (lf 6913040483) (lf 3391851)) (node (lf 126455515504802) (lf 15235326147) (lf 61030211084363) (lf 125356540198966)) (node (lf 12886352044) (lf 1053962173398221003) (lf 811059) (lf 2080894)))) (node (node (node (lf 147339658756124) (lf 1482805) (lf 6375989319) (lf 69826438225983)) (node (lf 101715094446217) (lf 1531963) (lf 122060489179290) (lf 3424565)) (node (lf 106113677893785) (lf 106115691405487) (lf 13134568226422340206628) (lf 3375485)) (node (lf 102816082649251) (lf 1630279) (lf 1941613) (lf 125357211287616))) (node (node (lf 12013723795) (lf 1499191) (lf 14027440332) (lf 17047683264)) (node (lf 102815008776339) (lf 846779546229620890) (lf 139103053717709) (lf 3375425)) (node (lf 8338730055520019054755) (lf 9371810785588751548590) (lf 1062975421309026468) (lf 105563317338136)) (node (lf 11879686309) (lf 13356277897) (lf 1135037413930598604) (lf 119861129461846))) (node (node (lf 117108525703317) (lf 1515577) (lf 120960574849172) (lf 3195149)) (node (lf 14832345243) (lf 106115557187757) (lf 122610245099679) (lf 3408225)) (node (lf 125356406571173) (lf 12953575601) (lf 1071983720075411622) (lf 125356405981236)) (node (lf 11745452199) (lf 12175256455500821782594) (lf 131407411994831) (lf 139653278580836))) (node (node (lf 100615985504407) (lf 4362543129) (lf 991257) (lf 3244315)) (node (lf 86441664369572614550798358) (lf 9298023808194401697964) (lf 7181492323) (lf 3309935)) (node (lf 3825524773) (lf 1017924579749298371) (lf 13355938164705535475754) (lf 136351656640566)) (node (lf 3557187619) (lf 7315497029) (lf 1851570) (lf 3557187619)))) (node (node (node (lf 13691617436) (lf 11363464594523139899412) (lf 14027448519) (lf 1720444884026638398)) (node (lf 828750302635278472) (lf 105016045559987) (lf 6241869853) (lf 3408183)) (node (lf 1335331) (lf 106115691372703) (lf 130307766132963) (lf 3473789)) (node (lf 837765199746654370) (lf 13893165251) (lf 68726792478797) (lf 136352327729216))) (node (node (lf 29138736029715) (lf 11437260579666835849238) (lf 5704933395) (lf 3195139)) (node (lf 837756402579759250) (lf 68723839311931) (lf 1135028616360984732) (lf 3547567)) (node (lf 55528894275619) (lf 9371806279240076607646) (lf 13208364209916567371814) (lf 125354526933016)) (node (lf 15906218149) (lf 127557309087940) (lf 1135037413527748780) (lf 1753174))) (node (node (lf 954848893111279762) (lf 66524279136309) (lf 122609976533143) (lf 3162383)) (node (lf 12684861589) (lf 103916399665309) (lf 140202699579551) (lf 3391845)) (node (lf 6912663591) (lf 12953559201) (lf 8121032807) (lf 136351522422836)) (node (lf 16040452263) (lf 129206375243971) (lf 140203773452495) (lf 138553901154406))) (node (node (lf 118209782145171) (lf 101717107974297) (lf 12765570287955625000986) (lf 3391779)) (node (lf 10671579287) (lf 1564735) (lf 15504023779) (lf 3391859)) (node (lf 10920940896786177097736) (lf 1459212463857246274) (lf 131407546245291) (lf 116560715481146)) (node (lf 3691405331) (lf 14832738507) (lf 16712007864) (lf 3691405331))))) (node (node (node (node (lf 1597587) (lf 12148170899) (lf 14832738501) (lf 1711436585126035516)) (node (lf 963870386419851410) (lf 106115288703129) (lf 122610379350171) (lf 3195179)) (node (lf 14966841503) (lf 69823350956087) (lf 15504007363) (lf 3408249)) (node (lf 10994736874783114616866) (lf 125907840311491) (lf 131407411962027) (lf 1523770))) (node (node (lf 13825851550) (lf 103916265447573) (lf 16040714443) (lf 17114833145)) (node (lf 50031738707987) (lf 105015911276715) (lf 8389369885) (lf 3359035)) (node (lf 12013838499) (lf 105015911309471) (lf 130307766132933) (lf 3408255)) (node (lf 4094042157) (lf 15503909063) (lf 139104127639781) (lf 125358553464916))) (node (node (lf 10182981046451145187346) (lf 105015642841239) (lf 1744981) (lf 3350935)) (node (lf 1946378261) (lf 68723839311925) (lf 6376087583) (lf 3211601)) (node (lf 99517413499043) (lf 11806208975238511067168) (lf 131407277777063) (lf 138548666662936)) (node (lf 7449468971) (lf 127557309071496) (lf 69826438324303) (lf 1785946))) (node (node (lf 47832447000599) (lf 8120639543) (lf 122060220711062) (lf 3326223)) (node (lf 4228128799) (lf 106115557138589) (lf 1144036915261587614) (lf 3408231)) (node (lf 127005875298467) (lf 5033730115) (lf 16712016101) (lf 116560447045686)) (node (lf 1369129474381430828) (lf 129207314768067) (lf 1144045712696787118) (lf 139653681234026)))) (node (node (node (lf 17716936713) (lf 12550824099) (lf 1695823) (lf 16980353213)) (node (lf 84122774184073) (lf 864792845495992472) (lf 122060556427418) (lf 3277107)) (node (lf 4362346521) (lf 69823216672799) (lf 8634112179769926238370) (lf 3539321)) (node (lf 102815948431523) (lf 15369674949) (lf 1071986469458493610) (lf 116561118134336))) (node (node (lf 10403094675) (lf 828761849185206420) (lf 8781650092566125297862) (lf 17047716088)) (node (lf 102814874558611) (lf 855787295844221098) (lf 121510733455517) (lf 3178813)) (node (lf 15235080355) (lf 140200551833775) (lf 1062977070778040516) (lf 98966247473176)) (node (lf 11611234469) (lf 127008023109831) (lf 139104127639725) (lf 136353669906516))) (node (node (lf 117108525670547) (lf 828762948696850582) (lf 14765695172) (lf 3383707)) (node (lf 10805813403) (lf 68723570810909) (lf 69825364451415) (lf 3440987)) (node (lf 98967590576290) (lf 106115691389105) (lf 1071984270166999206) (lf 105565196386356)) (node (lf 11879702699) (lf 58829979623499) (lf 13503584176538449985582) (lf 1867876))) (node (node (lf 87421443301523) (lf 66524816023605) (lf 712729) (lf 3211543)) (node (lf 6375596059) (lf 139100905971885) (lf 7181475939) (lf 3457387)) (node (lf 126456052375714) (lf 13624729795) (lf 61030211084331) (lf 126456051843126)) (node (lf 1466419) (lf 1679437) (lf 679987) (lf 138555109113976)))) (node (node (node (lf 1417373) (lf 11363464596172608782372) (lf 7449731143) (lf 210015244632158)) (node (lf 720660063086346376) (lf 11584834534455804051498) (lf 1810525) (lf 3473717)) (node (lf 88521290514584) (lf 106115691405471) (lf 13134550210374361710628) (lf 3391869)) (node (lf 129204361715875) (lf 56630687883331) (lf 68726792478821) (lf 126456722931776))) (node (node (lf 12013756563) (lf 11437260579666835947558) (lf 5839167571) (lf 16913465536)) (node (lf 120407194820755) (lf 855786745484361882) (lf 139103053717661) (lf 3408193)) (node (lf 1351717) (lf 9371810785588751548574) (lf 1062977070777794724) (lf 116558433779736)) (node (lf 12685025453) (lf 15637995657) (lf 1135037413930598572) (lf 125358687682646))) (node (node (lf 117110136316053) (lf 35737953558581) (lf 120960574849172) (lf 3244301)) (node (lf 10805813397) (lf 106115557187741) (lf 140202699612367) (lf 3490145)) (node (lf 1368103) (lf 12953575585) (lf 1908841) (lf 126455917625396)) (node (lf 12819226795) (lf 120410416455883) (lf 131407411994799) (lf 128658296356966))) (node (node (lf 118208171548823) (lf 8120705081) (lf 1549304248285167640) (lf 3277083)) (node (lf 10805829787) (lf 9298023808194401697948) (lf 6913024067) (lf 3342703)) (node (lf 3288637449) (lf 1613893) (lf 13355929156955920744490) (lf 138550679928886)) (node (lf 3557187603) (lf 7315628109) (lf 2039929) (lf 3557187603)))) (node (node (node (lf 148439304618014) (lf 11363464596172608667668) (lf 14966989007) (lf 17114718431)) (node (lf 828750302635262088) (lf 105016045559979) (lf 68725718605909) (lf 3424567)) (node (lf 6644129827) (lf 140200686117047) (lf 128108474425541) (lf 3506557)) (node (lf 1053937981860438178) (lf 14430036163) (lf 68726792478765) (lf 138551351017536))) (node (node (lf 46732801122323) (lf 101717107957927) (lf 6107619411) (lf 3219847)) (node (lf 981871590655615122) (lf 33539064504365) (lf 1826911) (lf 3195205)) (node (lf 3557138469) (lf 1581121) (lf 13208337187768711561254) (lf 126454038577176)) (node (lf 15906349229) (lf 114362498449544) (lf 1957999) (lf 136353804124246))) (node (node (lf 954862087519248530) (lf 4362543159) (lf 14899929286) (lf 3211535)) (node (lf 14832345237) (lf 139100906021045) (lf 1144036915530088654) (lf 3424613)) (node (lf 56628540137507) (lf 12953526449) (lf 8121032805) (lf 138550545711156)) (node (lf 16040583343) (lf 129207314784459) (lf 140203773452463) (lf 139653412798566))) (node (node (lf 118209782210711) (lf 136901614297269) (lf 12765570287955624935450) (lf 3375401)) (node (lf 12819095707) (lf 35738356244535) (lf 15772459235) (lf 3424627)) (node (lf 1400875) (lf 13758931139) (lf 130307900334283) (lf 117660227125306)) (node (lf 92484965266054652776169490) (lf 15906480331) (lf 2072701) (lf 92484965266054652776169490))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x190400146b189da1ac2478c03711e120062fb880092b7082c4ad489984062262477c55b11dd234628488d0932b159c2fe49938512199a49fc3fb127d2646087826d0689263e07084bd131b006c17d498b87ca12324c4c3e50b21261e1d78554930b0f942c5498387ca14142ea858a93030f94217497f8746117a37cc8770bf11bbe37c86ee92fb160c24946958e161a52376c7190dd925ee08082b092f3064c157465d8cba007a4bbc1b3033d129e2538975859e18124b9c30f099a186a020c041059e08624b8c125055d196e00a86d30cb518f631e8002917b22f415746bf8e261afa4b7c12d02560aba4b6c49b0c0125ae0d782ae89f3057c27c853c92d3170430b496783360aba4b2c203055d258e1cf845e822f134c31240cf81ee033c08b496188ea1cda419c3e306e916de15b82af01a620ca2dac5b5003616da4afc1f906120a624aec8170c320c043b2495b82ce094a4acc019002e16e24abc3a50aa10cde081810708c10cd619b802106691ba6374870b0e5218624aac1d9033d254e25b84b5003925461ac834d0495253e00c801b05e525361db8462929708bc11580dd00b925263c282bd0f31251e12f81f905fe08da37ec6fd0be124de12f815d126e14ea4a2c1f303e21d8a4a0c143128223ba4a1c4ed09de1f5a32ec7110cb9250634b8216927f0dac1f546b18a761ac4289493d8c4a24ee18c8636927307cc10b4937909a08da49ac1f1107d24ce2cb860092630804116492f841217d2496c80b0a291b7e38586de8ce31c2c338492b89ea170447546a58d7a1a92494c00700662372493c589056d249601b80bc924708042fa492190ea185a48fc5650bf9247610188be9237080c2fa4919840e17d248bc3010c31245627785148cc3198400f49138c3623a411c46d78db21b5a488c00701762372487c38108a5243625687f692170e041ba490987ce20ac1568494920f0b0c30249058c0a050c3908699042d240e2f4858a9203080c15848ff918e181247ec8c70c2d23ee31d85f891f301e4142809c90bf143442f486d80c621b247bc1f1042d20be01d882e91eb014411848f38522015c14948f191c617d2477c14310c923b62c382b68c931ba432487290c2d23ae0ae853c91d31ca434fc70b0d3d239e39488e58e161ba2471c005000e143a1e0c37106da0f02470c1290be92146428851491bf059c2aa48dd87d61252440c30111011aee28785f48c9b193435d48db8b8214ea405c80b0dbd236613f82010455235e2e0853c91ab019c17f8238901b165c301463d8e2618f232ac655003d1c260f882388ca7194c00a463b901a1c2231cc63b0c71234e16386048307010c10c41818302060c23e847b0146029c1e983cf10510bde1b583fb07250bd617b801705e921ee01a808085db0bb443d48d182ca1542467c1650a9d23362038392906f12cc41b48cb874a1532464c3070c31231e4398714918b1324461c3070c35230614585fc8d631b9436d4311803e0c4433186f30d6122fe27f85f48ccf080c169822a8c8f007c3238666917b17cc2c648bb8176125245cc5cb0c2d22de13f85fc916b02ec15b46838c9a1a0a459c8730db522c608381db067122be4558604915b0e3c297487f863e21fa455c80b0d2922a6276853e912f0c4c44b48a784120ca415848a58992186a451c3a70a9922860ed80268d5f1a4c35b42d18d5e0b42349c7190d251b7638c86dc8d6b0e2c227469b8d361c9435a489f8c921c2220cc61b0832186232fc01f0156197c339c7130ce5227610482d90561226e1f3849291330b7c15848978412093244ac3910039224e100827f0499224615e8604911f17c434887250df52236268888b87ca1252444c5b30039221e38387178e321c5a442c8730d211c8e091834d045519fe0be867f0e45220e41186909103131430d487f840209ec126487d89aa119a34cc64d0d3121ee175801c90f31c1c38c869304351a5e325869690ef186443ac70510e71c94391487189a6119a437c49b0c091a9e14b864f8c9e1a9a436c39508c5213e427869290d7080413f824e90d30e9c23146898de61a22433c1f30586085a372c7250dc92196276851490c7038425d83fd08161642172c2e500392186215885a90bf066c2c9485d89de165c2b9485b83be009a33fc7250cfd2166151848e90af062c15948558a1217d2429c5030be9214636e884f8e321c1a426c6a10dd71be4375484b85561252424c4670fed211e19684dd0c49211607082b090870ac4420c107091d1b8605d848e8c97192c370483f80ce08e241ec15d046d20ee22f87f6907314142fa48378962007241ac2e3103d20ce2c68593037e20c61ff801c905f0ddc229482d873e118a32ac65f0c7f005431f86548c7318e4001482b8a160f9c2c848298006005431c87110ca5209e11b88258e0a208e392869a90430dac227481f8b5e16b400e481d87ca206e26b848c9033080c16982b0902f0c2430c4815858e180a409c3a708bd0e761ce881187c20dd20b0c15f02c2000c00f863d0e26197a407c65f003d2036300880b8c921c6a404c36d06d6162a403c07908c5201602884529007015c229426f84de1d92400c7f70fff0e3c22747fd84c61d94137874a84c70974131874e8ff71fa43fcc7cf0ab21f623dbc46d0f6d1fde3fb847108da1e8a3fbc7af08d21efa3fac0d10039) (q (ReplayFast.packedGroup 6 0x296e0b1824a8f8b11d43e2482581a200bc02d47c58c3611b452e40e581ca1fa239dc0d108a9039623a84c9097e294c07287470f8209cc50a88130eee1f74184855d02ba17e441289ec81cb132426284bf04e603942fc855d14ba1cec3da88130f891cee0f9829514c21a444118a5a81cb12fc0f982950e0e1c14349882314c21ed439d8a1510261dac07287c494c312b42278451091e123401d80d1005e02f41b583fb0432008c15c83eb14bf207c3084a5d8612296252dca590f7a27b4409815d0fb129663a18773142a1ef252bc5631145197e0f9821905320a5c01f80ef0cbd29562d3861087ef0fdc31f4a538f5a11c43f44a378b4e14d2357c1f30d5d21f603c824d04a2256c1068169001628dc1d6887c94a30c34185880e949f168c3654a0983f22822526c30114970af40878344949311b43e14a1d80f20944126820b041a2874005470b843200ec3858906948f13f44564a0f89fa283a4fec49b098a241c463861a8e17125c22846ab89da156c28b4673807619120d2c1a5023f07cc16184a70e361c5434a864f0ce503ae23c81f305861aac30d87290e4e1a5434f87170d1e08e4483829901d6129408f46ab88f207cc26481a50f46185638b8a1a8083129c45580408b93132c26681f30586069438d87150d2a193c439821905320a5c30c803d0cbd069626584cd03e60b0c4838603094a069431f865b101e1bc42e486190e521c9c34a868f023e0a622e4c1f3058617240e382970b4a1aac34a870a834b07cc0d2457393fa011a27dc13f04390f3603c824d08c6082c106844f06d2002a14dc30b061a07cc16184cb0c2a198440786410c7e0a6c1e6859d09f615ca353c7670e6e28543d14645871e114a2b8c389089d047e0f985eb0432191401486770155004e0f9871b0e2a1a54331864f05320a5c08f8571030e004c09f80ab007e08720d2c5eb034a1a9c3484a45808a0872521c1f30582086401f80aa948313cc278863c887710ec21e863c947f13fc2984a3d8256067250dc69d0e4e08e450d861a8d5f0aec3574a3b886e1f0a51cc7a105fe1de251bca3308ce28d6268802694670ebc0134a3180f20934231820b041a28b61cf800a839707140e5817a8d1319d433b86410d1228b40c34a2f851a0a0c3984a2d887613ec33146af8086264435782189457207c514c50d03221632513c2bb02160d12160c1f30582289602282188ce708640638298853719cc3438187053600a40554a2389fe16ac29a4a118bf2155c2af855d08da11d43e987dd0f8228443a34a218286146a062c72d0c9a1c9c34787290d2a07cc18082bb0189197e0e3865e8cd7109449f45eb83e619aa225c21b0bd6112c28b4a1f841a17d250ec46308c20eb41d484e5004205b250dc4bf00c6118250cc4450c81285e0a1882f8dba1a4c28b882f0435285603c8460942713ec22186ac924324842fc4a11871e21a41d38453011e0f0a507c81310d2228c216810509c92836299852f037a053a505c079049919ae15f813f042d0396184883c818b086414c8991068a031401480e50156011c335867494130c2411c4a0789ea170435687270c2d28163348046940713f42b0854c9403015422b49ff87120dd2336c0470c8619b2053c0a7105127f633580148d4b1a9411b49fb83e61ab24f8c9f1015127e6105816c93ef26f44fac6ad0e4d27ce27686ac910b0c0437988850c3527c6339880e93df09dc139874e8f93099c139874a8de70aec37947b58f92131426487b48f931f0c26087c893db07e411b49eb831a163a4f4c4db13cf137401349e5883e10a41e245b7833616da4f1c05905ce08b24f0c26704f21cc24efc7710b2e1db24eec1d903ba04d24edc1650aa92766012842513af164c369819c93ab041404249d3821e13a24e8c4290761235e27a88d6939f0c041848764938f271c4e6c7e70b2e1f524e5c9bd0ee5272608080bc938f1f9c4e087d4938b250c4e1c5970a2527062778512937f1f842cb87ce937b0c2430d49bb885a17a44dcc02109cd26de28684e3840a17d226fc4e30046137a4dac50b0be926ce082808293630e2c1df49af87020efa392c89d0e4926b608280869357141c2a649a9840a17d4094822a934f08b4119820502a126961dd809e934709d412f8730934302f4249499f8eda1c2c3a5499d8a16266e286800a9333265c25d844e932f114c06f844e8dff12ac37f494180fa093244ec46d08ea1ce23dfc36b070a1c4a37ec005040e1bf2392c7bf08de1d1238cc75108da1d72389c58b0da616f2366c1250d991c4639782850e951c2e0a188668e07162c36985bd0e03102420584568dff121425786d300391bf602886fb845e08b40dd81508de707cc1358143042d1b661f383748da7162c0d985928da3043c13a83488d9b06bc0a746cb82822192362c55b12811ace189889c80071acc001401f8da6007a32bc6f30cad191637986448c871bcc32146418e061902335c7030cd51af638986c48d0f1c4c34346858e221a12331c70b0cc51ab638c86fc82431c6409046a98e321b32347c7190d51196639286588cfb1c9436540f58d7a03d233cc6bd0d59199636c86d08be31c042f846638dfe17c232cc6fb0be107fe34781fe824319f409040f58cf203d200fc665003d195e331801e802b195c00a46458cb20052001c6450005190e32180028c83) (ReplayFast.packedGroup 6 0x5b2510c1dd02d9287638b86b693fb13fc51b443d83fa10f435649d785be08c224fc49f0c091a960cc82b68be317c40ae86a49273077c19d491583320cac15b48ab858e0c1c0f882570e521cb434a869f0c9a085c11b8173114b0b1c1a14895833e0ad2444c2c5144922160228602861f05ac2aa40f3861e08e4079861a87e7168451083f30c0100a601480a886970d2c11843d586ce0f52440c1990b1921f6183823690a3157c0a188510bf1213e083810105651c2e1e18a79078d1bc632c87148d93109424946bf81fe0cca357c0fb023105160a289148b5316ac2d4801c8d4f0a2c34bc05704591a2617782f100391a1605984928cf70da41d84679856206c415b466992020ad40eb89768cbf0b1c13581430dbe1a5428a85ed8bda085a328c329055d193e19880828c2b09fc12545eb892e113a2e4c2870ccd169626d85dd0c49129e07e8080839308e40e4823a88ef114422980e1112911264f182e4881b14a4295840c888317cc4eb443b8abe17e2208c6970d550c36016805a8617213c10c42c18e2a19f423d42bf8cf21c820bec14302f908762d88888801f1974328800e83cb13f452b41c784ea29320d2c20b14b5060e0ae89ec81cb03943ad41758ac6291a08fc63f0216079440740eb88e21eca072c0130fd903162568450815712b43ff404780aa1142020c695043100f638b869c8027011c07280c5007a27f41618175099a132c02084a3120e1c54439861903e61c543278297038e0a6438d8695003e195c407868b0cee004c21e843b015604e45224041808205d426484bf13fa1e943538259023e03aa0bac61b0e4e1c5c0d240438ace14c2020c0430082186a088c8ab120d010613881f3008227f42e4404383e60b0c394869500861eb201ec5ff007a18ca021c271030500f6021803d061212fc2648a58808b22ac10c403d83e609c402084c5058605d4483871b0e3a1c5434a86ef0c9e219c10c85eb0079010e1848043145e069438f86d70e2a21cc0f982c30e361a540ba87ad0222011410e81430535044630b81f305861a54180830d0536050c10e803f0892198c520867b14a2044420884e8853726543e74043858607cc13881a50e361a5410c80430f590696483817589461eb2062c0470bfe18cc0728047018a13143e381750536132426284bf03e61ef452c82590c2a069214dc4c90996133422385f70616191c3648476807b00f409c829a82eb07cc13880410112132426284bf0f7a172422f846106121dcc1418a76818b03940238175018a1d0c3e3828d093627f448382fd06121c543b98873143a11043de41798936241a062c1f304e201043e3849b13fa241c18487150ee621cc062417581ca011c16182c10cbe1ca4393869511ca1c5c48384a70c06125c25281f30e860a34228803b057e086410e865b02f205d40a186f10f9e169446b85fd0ac21f6232fc9bd145e185c2df861b05fa26f43b9874308821ef450a83cd00f221f412687d90be6170437f87e0888317f42ab861b06160c3422381f3123e26543ec87cf1172050c2768a510cba1afc32f871b0dbe198c4778517088216841be465f8586241c2538603094a168c32942c1808e0b0c0f9827105821ca439386950e2e1c2a160c0e50582011a24cc5610bf90b064de861b03e609c40208773018b0a0c48f8995058607cc3ec87cf11721b1452885a10b4618fa023c0e5008e03143f54187850a17f20c0c28d123d031631680c503e61eb43e3879b1102131421c849906020aec39388850d5a1a3c35487cf09d60a5c0c0847b02fe1f841e485a70b21031623c80c5030e1ca4393872d0d1e193434a81f30f5a1e6c18082bb04d6289c1a1821912720a6414b85eb03ca00a409c86891485061e23c81f30f5a1e6c3a18301057609ac30d88a50c32106425f87bd142a1dcc50d86930d1e0b0432f40c584e21eb43cd83010d5d011e06287eb088e03943168a6d14e61ca4393872d0d2a193434781f30f8e1e6c18082bb04d60d141a1821912720a6414b85eb021a07940148139008e19a434286391426061a539ca7301c922063e388810f3529fe180861a94db03943168a730e5a1934536879a94fb11bc3c84a79883a10d2539ca790c3628ae26287c6818b1fac539847901ca111c3168a2b018a1862515c0e50c5a11e422382950b7e0314256861b097e12342478451089e0fec1b5882500aa012c3fa80bd0046002c515893e818b03143cd4a7b9392124a27dc4bf091d0afe0f982bf09f529ce53980e494f30c04316879a94e70c045394a778bfa01f453384af00b60ecc2294a75895a1faa539c79b0c5a1faa3e2c7c50919039607285ff0c5d29c629a86cd0b2103960728a5294df11c43d640e581ca1fa2531c49d14c529b61808a1185762642072ca1101c9283e21484e481cb0394394889f04e617e4236855d0f7a1f642af8557141e1f3a508c0e50e52227c53687ef04e62842536c0e514da1fa2062c26b018929b6394889f095a09cc2fc855f089e0e3c3e74a6b841629a628685f494cf123c532c82508a1298e051847c81cb03943f44a618702002a072c0e50c5d297623687c08f8b040424940e594a603943e284750c360bf44de87430ee6297426f8a1d050218d252ec9bd0ee60a54256846d089e11443de838100aa012c268800b1392082c24985f50a1a24fa3e2c0e50f89))) (q (ReplayFast.packedGroup 6 0x2a5c7c07f16e52e365218b3116e62df45c5cb8b0015290e1988a4297170eb42aa4b8986260ac242dc42d020e216a5c3c07d08cd2e1618e831b004d175e2eb85d5004d2e0e26e807f0a96119a5c0c3e7167d261e0b38509004e17744c34b69857a292c5b486b696ff009c19789c50c492df62848b7b8a0e002a5bcc05d002e05425bbc71712d92dd60b4832f04952dce2ee85df004d1036117822d0df610341724a95829a2a5429a4b7193d2119a5b7c3290c492056029822c87ef0094011801d017e0f940f585b503810b9617382e48353114422780dd081200720b9c48f091a02cc1ef801c81cf0b1c1a18173042d032e16386b90e361ca44528345102a234c0d480e701960fda5b6c285002125e6170897896d70cbc59546498b82192446b4b698e2e21ba447c6f309da223a5b3c011077d065e0cb802696cb18a40724b638e0e17e25b0c2b501fe02fa5afc2af056a0cb405f4b5d85ae0b5400e4b5b8c22257e171871185c2007232ac3cf0ca917de11588f304610bae189824a81df113c1c584510fea2d4c1c0800b00aa0224050874d01862c3405e89c900460084246893f0a1a207c0c886110b1a0ae417585bf0e9e03bc3ae86270bd21d8448f89170e221c9c347895e81df17dc0774b59817e007407f82e116af063c1574b5584aa08bc3e44b5380961142539c2b5055e03fc53948278aba057441385f896a30e942a94b4f89da15642894b4d895e12ac00e4b4b81b61142224c05708912abe2778aae969306f41184b4789ae13640134b458fda0c1c3cd44498d2e08bc22481bb134f038417c497b837e06f4119487180a60a1c4d346e58aca0ef2371c81f0b191a662138683892a21c4246853f81aa2c321a0c4710ee90b46016808083970cac15781d90c49069e083897a81e309640ae855b09da050c28b86db0dc61b9441186830d322b2429f82370476072c0bd82170436105c07881a70682033432e82d0968717cc2a889ab03ba05aa5a0c4ab09252cfe2c8858b03b2067259ec58b0b1e14340eb819c96770e3c3ff852f0a66265c2058b39837a007259bc52f0a6e2cd6281814e9667108c1b783e8966301f41294b2f841e002a596c00701052cae2ef8624961b03f45864b29820e2c9e07f848e964b02cc15a4b2382061182077c4610e3100a6240847b01de00a2590c10300712c7e05b895b00152c7647e86009637231c53f4b198b821ba24e1c4ef13852c5e3a681f90e952c561fe83ea886f10dc378c6f10c012c4e0a187809623125424680d501792c3e00b84bc961b00cc05e4b0b8e9e1d2c397874d1613098417f8a4a960f2c1c3d44b0389da2c0a583c4730e7d2c1623987429607156c29d4b01832a0aba20dc3f9092a123406a840309790fe620d83f908692bfe17b8495091a035420384bc95fb01dc2304afb81ba0bea57cc2b7025605b257bc1df0bc92bd61e183c508020e4a579c5950b1626fa4e2c1dd004d1ce623987388027085400949418ad6271249ac25b126905162cd81448bc708344a045e18bc200942f14af18c260392577c21501c9004e309801290a309cc42847bf86da1efa522c26b1489276621689d891b713d446d4a4f8ab6293a4edc50913b52a6e2868a9a94b3174c52c4651841219424ffc50113fd28f60ea8a3c94ef049453b44a78066129a576c3c3083a0f1a465c8cb004d29460198a5095d7012c01c4ae9850a2652573c27b063e092a572c28b132923de12b88f695c7083c2fa4ae184120ca41254adf840201e413e824e956b001402d494b8402252c55a800515392216161888495bb0b0c3014adb841222fa56cc5630a9d2b5e096816a95ab04940a84ad385be1842568c05704612b3e163865f0e36180a566c00700b52b2e2ab88b6959313b429e4ac784021852562c59709de203428a82b9026e08aa561c12302a110ee13b843a8dd30c1c276855b02ba1ba429e4ac1898a230a55fc1f104311efe1c487be957b0a2c48f49f9849a27e41284abb80c6224a55cc2bd0c052ade1f3848c956b08bc016894a95670dc41d84ab181760ad2557c5970a292ab61638218955728741a24aa989ca1182553c36d07252a9605d8492946f1ab434e883e93eb10fc4fa8a368c8725bc0b541ff8c8607fa551c09f013a00b40434aa180ae114254fc3c50cf60f1a4b2c2df12c92a761278a2504992a6e0cd8590952b08bc11580dd15292a66101822b05bb0b6c16e801c952f0814281822f045614c429980dd08122a560df801c9527083c548c21100152a3e19585db0c492a3614580108e5719943954a8b8a0614d250cc40b01c200724f8c4431431120e10186968193120c23d80ed019227c22f6c6df0d2a17b428b4a898a02140c0054419840a081c00540e78c32106407381c5101d2a1e0288059017d1b26364848e950b07c412b82368307037402d4067830608dc11c815d00ce1cfa0c1c7b903061dfa541c0e101aa0aca540c3fb07d129e606980bc94ef06bc0ce4a7381aa02fa536c1510461296e21a83be94b314142aa4a57858e1822365c8650d96295a0e5c15b039614f252bc13b1051219e09e81f5043504460888866910314142eb888094a303f40414a478bf60f1a522c2bb03e61b12521c07f04a529062e08618946f133c30d4a2f891a10b42c540e98bb2135c31240e781ce03a430d4a27850201e444b4a2583b6) (q (ReplayFast.packedGroup 6 0xdb42fa440d97ca212430d8729113e17e45e1434b869e0d2c17b8be30772206c19e833917f20fdc013848d12760a0c5ef820108192fe617b849290370bdc40d802697d303943be4bd994f218421a5c02105ee124c1a5848d0c4600941d984e708c62c34069861086970bdc1a78493091a12fc17e83770aae188c5f4831b069615945f9434b897e15a43f589bf03b6077c1d9834b0aa90fde0178bd886970c6c1dc82f705fa0ddc2ab84eb0be6141c553800b003600bc0a883f7069610321fbc3f70c361ca436f889f0a262f143e84be985ee12343118632939b26fc30149c788e21ec2424c9c70fe50be600c801b05f10d3e1a78b29004e21245fc8be913992fe6281852b17f12736424834f1652009c1958b9f0542184449f848d097e083c14a8325062a0bf41bb8bfd10aa2ffc2ab8bbd139a186c5f087290dbe2f1a4e6c7d50ec21de43ef87a1139a07c412c82c70d892ffe2fd89a897fb21245cf82a10c220d3c594802706560c543184849869e2ca40138be910912fee18d863290932124010800508a22f645cf4be98a1a2faa424c34f10922fa4281852b17ee2fe401380b9020e124449f819b0b1a158c2f44bf9841e076c0ca813497ef0cac196802697d321241a782fd06ee155c17b8a9b07661234083885b004e0cac19289db17d22fd625f8bf392861fb45f0861b0e521b7c2898bf1937e1faa5f4c6110542124a5f3c7d50fce1fc42778be697c31f2c3e6876d148229ee473892a887710ec3c8484980120014424851f07260bdc00c8a7b091921261a783b30aae2f8429585630ace2fa449f8beb004e041c5f58027020621225f7c0e5178a1e225f6c3530c352fae0ef81d70b192fa617e848d097e041c01388a103ae04d40f7820504162fa45f5861b0e52227c5e28af10f112fae3f8876104e61f7c3f888270ef12fa626987f697c300241c982f717c600645f04be7897e145c36d88730c3603aa3edc7db0fe12f9636d864b10e61c3430d85f90fe12f8e08380ff09212f8600289a097bf03943c34bdd88da1dfa5edc20b17a201640a3801c97b3034405e483b8a0620ea5e6c0e50f1120ee10585f4869f20ec1a78023000a1b2405e80d108a12ed62aa812d0be920ee5da85030a562f342118425008620ea5ebc09b013a035c02f4bd5863e18da5e6cbb50a56140c021834f103624ec5e64bd385da18425e8c2e5179f09ec1154bcd8046001424880bd01a618443174bcb8766117a5e4c7ef08ea1d1a5dac34f004a008c004800505fa0ddc2ab839305ee006400d80bd17960ce45e48565092212fc268842d167a250c31687eb137e2ed430d87290e4e1b7c38b87a78a26180425187a697930d3c01182f7000a00241c98019017a2f225e5c4d709212f2649d8490978f250c3acc5171282050c3ac4bc58f9217e25e1c7e30fa2270c3f74bc18a122b8a470c2870d2d1f6e3f187d10fb61fbc52088b31281214630c87cd0b821f2a28dc0970e490fde3f987f10faa27344288760869f083c28d83f70d920a8405982ab000a238426883bb071611441a7801c977f057432448e1841e146c1fb86c9054202cc1558005091a0f5c211801d08be0eec228834f91c20d3a5dec7d30fba1ddc3af80f183e203c25ddc7f309921f024c9c4c90f710d4e3f684c90f790d3e0128023038207ac1a783530626264c551805a87ef146c2b383f69773027c39c4bb18fda1f6432487e082e305c409a43f78a360fdc004839305ee006420083bb076615945dc8bb09287250c3e684f50f952ee6268820f09260a8447080050c221ce4012802317720cec4d68993051a017c04d4bb9862618ca5dacbb50f852ede3d187ac8a372eac28d4bb588d21eca5d8ca9b0bc210ba5d5c50315c5146e36482ab0542146c211848b07ae02cc00e845f0776109c1078bab0ad12ebe3f687bd09922eba5d5c5090e4a2eac0918554975714240128023038204d40f5834f06a6059c5514a498fc21f3c3f4875b09de214228dcbab0d920a8430880b305560fdc01283771536123426883bb071600743f5820f0ad226fc25f82fd0aae1c945d881371492186c39486df0a362ece3db87d0949329243f84bb18a12001409a81c102ce07ac1a78353135a02725d7c7ed0fc21f3c277861b1166144a5d6c61105b218d25d5c2f7091a24ee26887f68f4711a43de43f789ae2eac49d856709ae2eac18c820f000a1b2415582a1016612342fa83d702520fda39cc73908d211bc39b47398e721e8a5d5cbab07ae2d6a5d5c491054218425d4c20310492e9e05980dd056905860b08236964b0b745924ba5820603f415b4ba381fa00cc0434ba1895e11424ebc20313ad2e7e364893f09252e7620382e4971f174c3124b8d883217d25c5c5f3045d029e03b80268147028c0534b8793d2204a5b8c07300712cc61068b9c93cf13f42b18b3a930f040410482b7034e06c40cf454b8a96256e26d86230c3e279c26e84db12b605a44c385f304162e2a4c3c16904a62e3422e89da92b7083401381691661152e4ad8b870a960cbc1988a328a972e1c10686250a962cc24adc9870c4a2e3c4ad8b9108cd261e19783310c42261c519800b0a0e2dc4124855485330afc14c4b9d8416002a5cdc36d089d2e661978b978662009a5cac453132e016a4bbc13312ed2dc601383a916e12d462ee8b50972710a43124b91875a) (ReplayFast.packedGroup 6 0x2fac2358b3d07ca212c2c84b3d97d617a459e481b85fa2e343f48bc50e0a21cc238881a97df101c54c8bd186a218d25c6c3130c6927663fb84d3179511ae242858b085a17a219ec00707ce30ba042c08507060cf21a5c10709a2228401381df0aa90cf6042838f067a0214295851f0086188c08384bf05fa155c5c6834b17d22f345f7846b0bf203ac4f78c211829206e3d5881b0f652626483875a903729043d447db81be0384118433d810a0e3c19e4631895a18c219ec0850a56147c0218c1e857f08045e84297826a002a137c621085d021601b87db010a041c242826f052e30ac40442978fb600dc042848504de041c14b8b4d1312206c20382bf09ce0ce4005842d0b1e29dc60c8bde857f041c60b4297880e2334553800913b2009a042c81b0fb600dc1d983bb077230d4257844d095a2d341c08297057e2fec04280230042040c07f8c031452002c01c820717bd021619a8b4d067a077c5148085051a0d5c5514bfb97f6040c6084bfb867a2fac2828568857f0afc317856517f6077c601833913120f945988283144a1254586824e97f726045fd8026857f29ac15f49898322009c2868988810b021419e4c078402301a15fc10301fe002c1068038852f00dc3ed8c35070211341dc83bb10360ecc14b8323064230ca14bcc39187e18845a684ad095e125c17e8a290bf6310408180ff001600e437e85f303de16340bf87eb0eb61e1c1618907057e0a5a620c1190666027c042cbeb04de002c04285f3091200e261fc4ad0c6d30f616182bd0e9d30ee01c800a98730cc41978c33986617640134c339302009a608c0f90a3524c63c088910f29206e3ed80371796041c24284d104de009a3edc931097e206c01b87db095a125c17e83770aae2fc43f586010e361c5436f88730c362122604c23317c7051c005493197c600dc20387db103611343c380e518660b946088c09126130ce593833898232c9c19e4be3806e009449f8c33006e1f6c40d8b4d095a2fec19a81d303ae0d341a881c117be051c37e800a9037188c40d493b89d615544a1481b806e206c003836b185d206e3ed8b27006e2d34256844d095e0ddc1dd83b308be206c5f1893b0aca18ac199811903d6304459885f50a1e238c09781330252020c0e0886b05e924ee22f84970aae24ec18f87b709d6250c2ee8be68f6f2fc43f487b70a26192c38e860114b930de5f8879c97cf2ed4187493b92760cca5f1c027164f008c07f893f092924ee198831f02323044392481b806e1f6c25684af004a0084190893f092a02f447885650c6d1f6e01b840706ee0bdc1d988cd154e001c1a787db092a041c311881b1276139c012862d067124ee23185f5048e18b419a481b8c46041c40d88370aae12fc3d681df03b615544a181d303ae0bf449d833505da070409b8be70c361ca436f851708e21f4249dc107004a139c2fa824708c51f6e01b840707762a9c46683b305ee125c17e83770aae2c9c61b81070fb6009c49d85650fd62fc442847db892e155c3ed85650fd62fc45f147db83b6077c25f82fd0aae155425e80df01b61f6c2068255013e18c418d89e0986f00dc61ac2f7119a30ce0038c2f869e12525f1c2fd10a3250c300871b0e2a1b7c43988490a262142593c007069e188c24a479d8e2e18043f5434f81aa03fc05e4037806e1e7428f8beb164e0d3c617810718460e0c0054b3d8b1a0a9c45f48ab85ba08c23cec79d16522c9c61788ab069e0e04611800a915730bc25f879d164e0a5401b834f05fa0ddc0ef83150656075c1928beb11022cf45f185f301760f7c15a82dd08a2013c00e82e1177a1fb430d87730f3622ac3ad4c318dc2002a617c34f006e2c9c616c6e1156e002a3cec79d164d30ae2168026980715942f44be38b1e0aac2494b3d83be20240054b27806e2cf428f8beb069e2c9c4ec8107004d2c9e01b8b3d0a3e2fac593898b9316009a59ecbe3069e00dc59e8b29004e300c3644c299806123a5f1c34f006e2cf4594802503be202400583b308a20fdc016848f08c6188c2734b3d85ee2f8c1378027091a27642168aa700362cf2137c1df13d62cf201bc26f006e147c5e18b9e984f026c39c4c258dc230342464c23804e1094552403784de0e3c01b4c1985ca23d610388f48adf15bc14b403784de159c01b4c138fca1ddc49587dc86971c14439861b0fd900de60c8c2304de0d3c17e8037069612fc2ab8bcd178a1c1407288730c361e321a5cc191826308c19e8025127e0d2c137852b069a0d4411983f7092500de28f8036984709bc2b3834b1826307c3fb8c21863628d260fcbcb0fed30765e8827b07f6302c1fb849098330d2c137834f0642147c60c4c1b85ca08c260ccc13006e305e26b80268697304c137851f06960cd419c8025127e305c308849301a6287c05e4c17869618ca60ac77f00261d421a5c6230695304e011893f17c5304604b8245013d303e0128332869709bc28f834f006f17d4247848d006e3032137c34b069e09bc5cf4c0d86d6002a605c201045d2c4e589874c981309ec5ef4c0784f61bea602c03301050d2e1a58b9f01fe300e1fb84509803027c3924bfd89262fe605d800a97cb1c9c30d4bc3855217d240dc93b004d0d2e1a5879d85ee0d3c249826f81760aa440d800a84c7098c3ba82570f39098e131826e8fe31ecc23887f09037)))) (q (q (ReplayFast.packedGroup 6 0x8c1fb490398820a5c481441183a231442b2841098a3189c0e8441183a218ac0e88c51185210423abc7cb0f2e1bcc3ab441198aa0ddc3c387d90f9e1e6c3ad814308221bca62ac7eb0f0e315424b844d18b21f643cd8773007b251c01e889098b3080413f8c0b0bea315e09486fa98ab1f442288c53936e2522628c3b3167a2eda627c77d0eff11a43bf4c45988a1eb2614c56703a11ea661487a8988b128c3f54c2989461f724efc23104560a2c02e49db89261f1449241d18aae074428f852b13be30a41d9856313b61fa42568c45189b11c45f44c45896620dc256840705de18d43fb8419189a08ac12a828700ba00b423284d109aa12140138c4101d712fc62280ea96372c6c4484c4d8832306a4a3c15d128d2576382887312ba1e1a4efc1d113b630a44ef8610989729fc3cd49df871a0bb431a48e79826239c4ef4c498402282c4a54c47849602441294c4584de2482578caf10f0d28e6019800a8f1b28e43c643018f060c043cb4a3b820a03f42484a2f94761eca14bc3e5145d07a60f481c0832f065c14b4c2993b618ba14bc58d138a0a5a4edc1d1071e27623dbc79b05fe1dca3c2c7850ecd175e01389db001507460e888bb0bae008c3e2893f07be1844176863503a222ec2eb87c5004624fc1d980370f6e15a2185c30b0bf1175e2eb85688fc72d4c392478585fe1e3a2ebc7e303a222ec01b89830f0a30a41d985d70f6e139a621c2930df51f8e3f181d09883162c0ec859098071dcc4de8786833b23341c982f70032006c24987c5161a272400284631376139c2c7802503392f9e2ed89ea96ab12341f284511852300c52cc0210bd124ee4c487869167176c0c6858c90a302dc00541d183a200dc2b483b310a21ede3db8b8e90a315a42828bdf0fde1fc648c800a8f6f14144c184d90c3e29642c681d5004d175e282898308be135401385d70b1a15540c68a3c8f0b14144c188cd07260bdc00d85910f8a065c59f440d8c4a146c246435d91661e120e8c03706ee0ecc0e8840d0fa2125c5ef85570fd221242b487ef0f6e117c231800b097e01f4039835c8f6f1edc00584eb12311fbe10288548fa321445cf8bfb08a1146e213893e836306c4118440d8ad20ddc2ab88cd07260bdc00c801b091a124c61087c5097e27245868925000a1fbc0a887f10fa22d54206435d93c210320e8c3b3077615a41bb8557167a27646208497095e11345a687b709d617d40e885df0bba2d1c49f8495161a249407b851a83a31edc27585f516622ed449d8be7001618dc0ea81d1040e00d40a981c106ba146a620c851173e114426c83f6987f1dec1838762987301ec3924c3598421142619c463185f00b40054c2b8a1a065c2c64b17815a02dc58b801c9337118c2fa807d133530862468bfb0925300e24787f5005e2c5e514800a928b251458b4bc38496002c0b180268fc722ec3f183b311762f0c5cf80c517f704041fb4bc391760e4c17b801909262c3423187f6975f00bc06247ef8bea150c12947e3891a214417b47d18f121f443f187ef0eea165c4de88b31381103620685f9175e1c1c36e87848f5f134426a85e3004e069400547458e8a11cc3d74baf8f160c243bb478593860c243c248498faa1f9c3f98849101624ca4efc78b0fba1f943bb85c1102d1e163c287809387277c3b6478593861e124efc77113be27025c6cbdb1293014400547958f020c043ca493182861d7a45dc4ad119921462468c290697008c49f429185fe1e52021c9310c0a24cc4a4403780860e0c01b426f8fb217043f04085851208b201bc08500860d2c593836d06d609bc01b840706ee15942ab800911760a4424b82fd125e2e343f68bf110a230dc3738c12971b24bc31682e10676074c44a85f485230bf441b801d0166038424a829117e922ee5e18bae808709bc0218b8d006e101c1378085052a125c17e837707660e4c2568b4d077215940c98bfb109617cc28688bb07ca1214244845f056a0ae416e8c03064f0c9c192802698072ef43f688ff17d922ee2c781df180610b445d800a97f70cac19689819302009a5c6c26f171a010e28f852b00852e3601b840704de021414a849706ee155c1d98393089a12b45a6856517e22fec5c68329177a180460cc9430e361b7c60bc5130f9d2fee10188ab028e1aea5c6cbf1052a0bf461b872717f60c945c68bed10a21fca5fdc851177922561018bfa83a7075c0e981c085230c94104889484df0214148834b070209ba1a5c36d06d616445f58809055612540838c2a84df0ee4148836d06d20dac0428b27069609bc2f087f70c6a0c5401384d1085d09be195802709ae09ba1a5c7f70696117a5e1c32b182d2ebe5e1849490371db412e87548c63064c2c8429190360e3c14880850c6200dc40d8317062a12b417e83770aae15a451a8baf1306009a5d7cbf1175d28d651a8812982b0cec593c107164d304654985f49803147c2fa4631806e0a44318881a97f7083c0a94bef8be6143461d4b8d864e28d422f4291806e206c0428319095e0cb408c8329169a113420383b307762cf45c681bb035e0a44101822d056a0a4c5d18096971b2cf44558b8c9303135c2ec8980971b0c6419482918522300259ec4d308bd22ae10188aa903700dc0428557119a147c295856313b2206a425cbeb032616342c883e50bd1206e4668bef1036) (q (ReplayFast.packedGroup 6 0x1e543d684690f75017e33c88990412017c4d685fb184d1e9e51d8087097e101c01b8a9105ca239c1c98aa7097a00242b28017137611ac0cf8a830f4d2d5e2fd836094a7021c243803714a52a462b38a3a94a7202c0ce4a3b91ce294a42bc2e110ad239e1c088e69387197c38d48e7810e00dc0ce840711ce0e4c5498c0091cf121c5a6880b86ba2a4433c435d841e063c15b4087810e001c1b5836d06fe0d74246437f8c22124c3e285f5054629e21aec08706ba134c1c08bb686bb0dfc25f808706d60db40c1880b06d20024003803706ee155c4e1802500421f4427383830aca118c3f6835d00f22f7c3198201050628ec00b805d0df50d765f988e706ba31b24e1c4bf070e1f443d3c0090f4e15940b68ac717bd216626884d5004d0e1e21685e686ff021c1b5849301661f141b68183101600dc1c386af10b2135c269802707020e0c00383770aae0eec1bf8565003a2f840c582b9055e19441018ba300be025c39c4859870e021c1b5849301660db40c1880b006e270c1c183770aae0dfc2b2801d17c2062c15c82af041221624e1c4bf06d61f14013842d07020db449787a6870f202c315808706d6124c05987c506da060c405803713862d5c1c3836d0bea22541bf81e896af12fc013842d00121e9c1048283049615940b647a786da0da4004830f0fda0ddc2ab8c6d0e521c9c36f88e50e2e304c1c18bf112861e9a4e1c381010d216645d8bf4870f14ac1c381e996ba07a400e46c583e21b12405c08710160dac246480b810e0dac00388591016124c3e28bd885230a443c04859810e0dac249880b06da184415185f48e2318441c287109017021c31784d303a11f9e16e82ae854b0b540f442979176186a0f4c18b03d107461c087f6832f128c58e41838f8a0a5c620802682e311a43d64087833a0a540e8803706ee155c0cb8b570572021c370848d091e30946338859127e0a9442a82e1037600943f382f717e211440b88183025e311c5de8c1913991f9e28f8170810f2d5c0cb880b033a074401b866b154a124c3e280b305460a943f3862d05c2189c2fd85f50016215409785e10496021c268802703da0782043c2e1003a021c1c5805f0776309a3f3c19d16ae065c3358493054a0a8c05987c5154a202c0e8803718c221543f384d7004e30042fa812f052a270c5c583929387250c15c83770aae0e2c228801d030606dc62381e1177a16fc4e687cb8e361b7c47287cb11d6270a5c5c01b0c560bea3f3c19d16ae065c335849305460ae46308855097e0ddc2ab8c010fce09bc30b87270e2e2e2a0b8c92f02e12d5e0cb819d006e317c6128c67041e2d5a62fcc61041e0abc5e3c1330be9065e0ce8bc718be1b84246848f02e6216405c81bb07ca002c286819698bf00dc0ce8c6f17fa00dc0ce8c6f124e317a5e3c19d006e259c5e38c3098130ab42c84bc7806e06744b38c7117f9202e632819d006e202c6378c0918e631a41fd8bc6981300dc0ce8c65101631bc6048c73924e2ff2604cc0918ca202c14b8c731372187c2c54c7398ca00dc0ce880b18de31c62458a91056131be54d848b0f5d249e2f9848b124d259e1078966978f31a424587af15220adc0c98199003a03740058bc7184531a624982a50b211ebe10787ae978f041401c480b98d20674632817303261b8401b880b165e0aba405cc65033a216445f47e78faa1f9c40587f28f971f745e387ca98db09bc30b4c6b825e17d2632cc6518d330242b44c67891a123c1fd80b300391dc63b883070f3131960ce851f15c606746128c618cd62ff2604c19d006e30244c1888118c2083c0cd8c63804e02e415b4c61981206742828c5f8016315e10885f49813067401b8b9f017202ec6048bad0c5d3126214842d0aa9302620684d70766009c2ef85d696330b84308496b965e17d24a7c26f11f922ee5a28772901b1e5c183876e8f5f066c15b41d1833a00dc10181d10f5e101c2268b4d05ba25ac45547af833a074401b845100b201441c5820305ba00743d782ae83a30674101803703a2101c46682dd0a560abc4808231017622ea0e8c19d006e07445528ad306ee155c4a78393003220342b2800b15362c6415c8be192862fc43e785130c961c745c5c9cd0fd52c6610182af024a277a3d5c4a30f5520360ce8ad313b218ba405c941101620323ddc7b90f221eec58c8768929f067401b81d1154a253a5aaca9b001526e62c58c410bd1253e2958203071a0b7445582af120222ee3fa87af831e002a0e8c20307f60bdc16e852b055e240445580bb0fea063c606419d806e0ddc0e88411185206742ff88bb0c2217ec31689b9129e0e4c06287d10aca308406e8b55084a00743d7875b01ca1e043c180f10ec51ebe3d789bb09ce28a45988105153926e60ce8c291176074430882f10d120fec4ed85fb0bea308462b8b8a8f2b1e545f0419d83a215940ce42e5804a26e20cec41117be317c0ce838b03a230a414482e50dfa31242268c09169931260ce84511892315262fc4110c6531260ce838b08a2016400e8051076610445aa8c49136e30ca624c00b137628a260ec169049527266178a9c833b07446148565072600641d982f7119a10442468493033a23c44e44a3b85120bdc44982010c2a28ec0ab8ac3183a312425f89bb0b162ec262ec8e91509316e475874a98ab30845cf893f18a3) (ReplayFast.packedGroup 6 0xad2577c1d7056119660f9865895ab062c15745f183f217c2225c6dd0d26112c356494191c6315a495c837090a121c3ddc2e1032618c42f982b48f2b08241898b5d0f751b2e0258b708d8f00242858b808b2f142c1f386d289531e0c4488796887b08443ca8b21004d10ce1018b2500390dee363843286f3165c276892b0dce1b7438b843d12820dec499837909521b2a558c0bb04221e5444682b7154f13540cc80268b6f143410785b6952b08443ca43998b960e6429d4a53936e002a219c80f0866042c2744a2d969a05ca3eac50b07ce1f524e7c05908a1257650a8bc490eb1a2430847bb85620abc05987ba90bb117c40bc27b04020e8c1cf8b850bc62f0a36cc50b0db117360ad85cd15911eee0c9801c8f1306bc56a437b86f6168428946c1806e113a1bec6c106f91be60a18aae8a531bb438b89330f76217227dc07d14590d7e00d8a9481d703ac3f6426780a211520a7c26709f503ae3178877029e03ac27f85a70a6a0d7c3c486350a5203921afc8770c5e03ac2d384ff0a6a053c31a835f0a530ba427dc14d106e29521afc5a709fe1b342c883df17a612b462642678376169c27f814b0d120f7c59f40eb84ce18bc075863506be053c5e6426781d618bc133863506bf080413d82e9045614a40a688370c210d06256844e84cf053c31780ab189903ae3f484fb029e18bc43b855701d6087429485b305e2202c1a087870bf221d4133434184aa294c4f0426784de205c1a040eb84de03ac30882e912ba1dcc13385f881d712c441b84ad0d12053429a86350be614042818c1b0456002c12a835f005e07040d0802507d603ac24a46b38f0e205c3b944fb829e09bc2ab8bc50f0e1c1443989ce829f18bc0a7821d0b6214a405984fb15322f4444c44fb8c5e053c10e82e3096602cc2d385570fd209bc27d82090d660ac44f782fd0df113ee3e4826f09f62482548c49501aa16a2547c7f710061c924e4c2010a6a08bc280850313910d061a0876694a7014c1194a3b89ee14ea517c2670ee5276627f89229017016440549cf902e2bbc3a548778a4e036a425c25d0eed1a361048b888ccf2d34247442f87d62a920e7cc230dc1067615483e10929053e01b862f029e13fc29a8849033a20dc52a82e3003a0f7c5528b54833b13fc0dd884b039e29520a7c7ed0fd2053c29085030a0217cc3178557175a20dc1708635085e002c0ce8666885f09bc21782fd062621dc5e2442f8be610bc544414f8c5e00dc29a814f029220dc5d6414f8a6a239c2f086350d9a053c0dd8981073a1a344ddc31713730c54013484d82ba24ac0f8884d10f90ee610782b703c20ee24c0c2111561239e569814d106d1a360a781bb036a1b341578087041202e4346484987ce0dd42c5842b1371202e5a684548fab0e7c1ba47cb891e123405983db00391eee24b83c909191e5605d86e10cf20ac424a8b4d01c20ff425e46db969a113a346c16f03c2009a1cec39d0015021e3668087029d151654184bc8a5719e45a641e78cba1a340f3451f87c2009a217c0bb0561104600d8b0e83a3240415a81d7033d067605d83510cf1021e0dd82b280bf0a2437d403781b6159401b80db00be021c5c786250a3617742a28b2b0726067434181d0877302e40134393804e02e424a4087810e18bc256842e81b70ee428f86270772147c316805f0822021c20380db07262f2c17b8495096620dc0048007154e00dc1bb85570a562c3405e8023004226e40f581a117be1a2444985f5038207bc09b87951286145c36d86590f7628ba3cac7950fa914ae02f8411010e101c06d851f17960ee431682f7092a12cc1dd8aa7017224bc08c8ba30bf6027439c451f882210be02f8c1e8773104406d805f15fd036e06d8383185107a64e7878c81b7159c06d841113b1036e2b3852b0a3e017c0438407006e10bc41b84b30c6a07a41d983b90706073c2f080db07062444405442f80be021c20380370f96007405980e10562083c1088c0d0929036e217848901b5202e01380b906ba002a3e5c411010e101c58746af82ba1d9a208c6af0822239c02f8087080e26ec1d9845f0d5e00dc31285bf0c5617ec2568b4d089a12bc24b83770aae0a543f383bb07720e0440580bb0172046404f8849180a2fc459785f50a1e063c15782b9049a250c5de87cb0c11212605c8a8f13011abe357838103391abe02f808713760ecc22f84ad092e00dc1bb85570d5e212461b872706a631b2357cb4d0d5e064c41549bb8ace239a3f3c8ab040606bc3f348e7810e12b45a6805f080e00dc1c0819d01b602ec005820f031e0abc5ae863690af1e9c31b46af969a073c2f9850d17f219e20e7c6310912202a06dc49506ba19e41088c0c80bf28ec0438487090a12fc203803706ee155c02f84d309a2135447385670aca2a9c01389b901b617d45ef82011359036e06d8857106d036e24b8557097a036c0708a830d5e073c5ab49ad8fb21dcc0ae8bb084e31fac3e787870eb61d0c0a1827102211e9e5ae82b280bf017c5db46af8f9e2fc44a185130c961c7414a82b1040608245f08bbd0eb60b1c499879880bf017c0438b4d006e121c357841187021042357c67907022a4a02fca3b010e121c20380370f4e20dc25984ad14a60b94003800906da0eec2b2846b00be068431686af03d62f7c34485fb0bea07041128bb88f77))) (q (ReplayFast.packedGroup 6 0x1f3c3ad879b0b821b32363c8f10d83001c46e849480bf016c2b3805e8d6701f454e41ed90ee07b202fc05f17bd14765f480e50efd017e3ec805b019e18b402f85570f0e1fb43d6879b0fc209bc48b872911ca236c1ca845f0f45017e02f8bb683db09fc28e8922819f1f6402d85670fd61f3c067805b03da2f7c3c3875b0c56050c3cd826b148a044424b85950d8107b6067805b03da18ac3f586158a421f3a2e0c8830de514863c38c450eb61e6c1a7c14304d6044219ac3a3073e0fac29f431d80462962110c40b0b7907b65ef80cf819e159c02d416f8a06138a067c31d02de016c06781ed044216d401b880b1006113c2298011092e12ac028862b066a0ae41a78bff00150d3e1f08435077e2acc1b785f5092a0d3c49286990c490cd65f887eb0c0e1c6c34f86cd0f0d08862ab89b7044200dc1c583810b7a06fc0de822391ea002a110c9b7089e114c028800b136a0cf436c81ef0c4a0e542df862b0f0e1f3c3b9879b0f6e13b449b40cf82de0c742ab80cf0fda09bc19a40cf819e00dc1c583810b7a06fc0de88f514a5033e401845300a2113c5a689b70016142c4da833d07ce21241108223092a06e4067835f86c218ca18ec16f00b609fc100831d10ee14741af86da8a3b148428e89c8863b080402d827f02de0c740f685f50eba16d4471803710161704287812f025221ac30a8c0b0662015c04145c1840217d41f08373173214fc449431d840209fc3ae85b5006e200c22784530dfa12ac3198bdb153a0c7442e8082863b0804010831d02da18521bcc0d512490cd63f0877314f61aca0b7c05b0ace1fac5db81ed02de1f3a0f6c05b08c2117c590853f07460e7c2fa862b0bf606d428686c717fd06d661786fa82df2edc02f855702de1f843f687ad06f21dca0b7c05f00b6155c2e087ec80bf016c22f839f07462c842308bcb0eba26dc2fa853f113a05bc61785850b12017c19a81e103da06d40db82308b8317043f047f78246002a3aec27f136e080462c85f5153a142c61745c18b82080429486e70e4e235c520815705fa1852341c2590eb9016e02d87e88a7f123429f8494886f2adc428848e8533128c21b424783f20af455c82ff053106862d981490a69016e34182470d32068402d856910ee26143fb848d084e258c24741a181d6016c341856910ee091c34c89850341237621383ea90031f64366c79b128e1dca123c6cd00b61a0c2b4824710011b3602d86830ad22434123c0eb0c52045c36688dd091e1234230824712ba258a46ec0eb0d9a045c31484b1096611845868495048e257446e4247822e24a403e82470a3e214c0054985895a2e720d0c4b109661fdc0d088dc92c71184586801908be0e7c1f5495d8046303a494c32f0c491b36591811687c3008c00383e1017a1252341c05b0ad2169c27f88770a6a053c366859107be1a0c52a848f0376034c00e468380b615a407584ff0b4e1a0c43b8535029e1b342c685db095a20dc0a487f7113b118444e889f80f6009a44ec7d50015209e3cd82bb0eb51b1e17c83ea8d33008c01085e48d0717644c241a188561a6202dc1a10fee068402d86830ad221dc2ab846109222a242fa88270e0e1b1c4e3482792c22c844ae46c78e2e31143638963001512460198929092a0ff424741a18342016c34185e503ba008457b856910ee03ac2ab8b9d095610d45e9849107d614041b78a5d104e1c6c44f89890bf2227412a8453077e023c1284683834215a407580230856109c34184910fed1b1e30085950a6a052c49d449190ee12541fb845280b7016c2b481a101d6176c2ec88770fee13fc3ea84610bea009c07e807b00161254093857b0a69016e2b481a101d6176c2ec84ff10ee016c52e80eb0ad221dc27f81a10bb2176c02d85570bb2176c01386c709fe17d459889890e0e1c5c2488535024e002c01884528d8f1b1c2d58a23035e20aa02dc7d508c217d422989970832009c03b803500b512462ca85a90af61804056849709211b1e1f38ab715221b1a0d0c7eb03422f4451787f697a303ac0d087f707462cf2517c0eb145e18da0d0c637034203ac5e88624904f125c4138b4c97a30c8c1908026945f2f4408b41a181d615a443b8023173a2d3424b8bd50aae18dc4bf81a10e36227c4c4ca8f1789068601281a10c49209e30085950a6a053449d435587ca1b4a0d0c2fd06aa0d343008595145e1dcc0d0814d13122514413878297ab2f5431241a1944614d40d081c08e270f943894be181f2040c04e40a7814e11825ecc5e50c492f4e25584af11bb118459e8b0d073e23725e8c3211646009a5e6c40b09192f0e1968a95001527b61fe84948d5f1df435789ed0ecd2e765ce848e8343140c0d04b2f842214aa3f2c3e5165d14ae243852a8f571eac3f24b2389a62c8a5dcc32b0b6e002a5d1cc3d0c052e761fb8454971700bc22941838a160f9c0c1480b802e202a5c4c07300152e06228844f104a2e7a4b0c47112c12dc61fc84350842162a5abc193130111d623a874296ab0f7c4af40eb81d615a24bec0b312fa10ca59fc201142a2b7c50584d109aa2282597c6d314591b2e05d82110d9525ee4bd8b4c8f7311b43dc40db9542015c40180db1699238640188e107021062470c80315422e744704b2587161b6a09ac19b0269036606b80d904592c864b1841881b725ec06d4b0f841e) (q (ReplayFast.packedGroup 6 0x142c1f387d50c7e066462082030b260ddc3d685950b7e2ef40cb87ec887b117c23083a3073e1e640058c2f15620c5421e474189aa13444dc8ab08c9318b403045e380c20c4c1048283176e282c008898502ae178c4978a89025e002c4da83710f5a13ec21984bf0aae11cc3a487410c921cfa4b4caef0569252e230845f00e60e7c544896a925701fc013488d801602044164799841e29a2200c45f08c227641d1879883db0f141e18401086901863f681ed00c200f425f8c030e521a7c400c8010f0d1d9e3c7873704c21d9a0f6c061176e1f7c5ef820104fe252c0f685f50d6631640948b788fbf01e414285fd129a1f7a426c84d10d507b613f81ed0bf91f7e3ef8079050a1acc5eb484d9142224a030c0610c6520360cf82b28f33129c3b8c495162a123a030c0610dd11876137861d0e521c264728b030fb11ba658287ac88670f0c1b68af480c322340308bb70fda24ac3cd87cf04de1dcc37487d886ff095c384406186fe140c28085f3086622345db800b0176213426884d5004e01843cc85010a06002c05d884d09a2135401385f300e600e44ca8567012a1dc4552893f07f20f1a030c0bb125601f41928039056203740304771906e183c0c589808c3b1874406861d12d21dc2426c45f08c2124421184948f330a3c4ca437f976e223421985f5041e08444fd84bf09a20dfc259821d0016159c1c1898686ff17d4108820f001624bc219837f043a02cc249893f141a155c3f687730f321f643ad884d0fc11e663cb8bbf0f310dfe1bf861107b6257a4fdc00b08be0da44fbca0d0bf626524ecc45f08c20dbc2538494911b22343d649c983760552446c88d138f17fc3194993837e0bea446cbb7111a1faa495c209142a0a1450584d1064d239e285800a911b2c1447385f5136a14340058073017624ac230888d154e2602495c60f12be0f7c55249039142093a473c20f0422002c1f388e7103e182c34248e7830624ac4844489891218c2022c0450c0923563c482ae90930f94249463f851a26521bdc63f06f521063e5800a8c3b09bc30e406f809201bc01c45ad85be16b45ab800a88d70f9c4818849188211ac57f45ad906e2b4c2d688d48fbb13645e146698032005c2dd443384060b7c31389930fba10cc30584b1096620dc47389df153202ec4c085fb1132062c60a853688670b7c569821d0b6216cc0598433113219a40ca884106751f764c982df040609fc0f687dd0456239c10e80b30cd1264e27f85a711ce14d401b853081d31ea40748963004d122624482b2931319e40cf4987966e14bc29b81bb035e0684280898100152616104824a872f0e5c51d497d91c6287a48ac32d12c51ea63d48211017624524b1c0b90f5e251e01084d917860e4e1f383928f53176c0cc87a90a1624de1f3859284431044110492984122be412949238c36185c17e85bf0b6d245e0fc89f6921b27643ae40e38162038a36dc6db189519b612b88f7043204f433648df880a10d246dc6530c7200fc135821891af184c5f6488580fe2dfa061c00501851ace00286b290e3041c44242e785ce21c23ddc5af0f7506a62858bee82c3053c0d4406b847201ac03481608fa31f4422748d592fa007244ec613052d10f605d843c81872d6406140ef954203ba359c20d0d652136135884c83a3080c0e848918a122ed2442c021130d21c600b88708cd3080c33445cd8ab617323f3c01b0fcd220e2268c5490ef00245a1485d83e62212428c4af008d1f7e13e8b3e8f53176c5dc433d867a2ada0d4c1bf03511dfe28488de87ab13f456c41e9852a07a219ac33f0f51068628181a084c7085413142f787e20f52120c36b1501053e0df8a188197169c51f403d80b600f4065824110a2053c23085fd0a7e2a341fc82f7078d090602d877f0fbe14720a7c4ff0b4e053c29840cb8fbe016c06585fd05162f7a065c33500b6217439c848f019611840198a890bea09042fe485d866a214439c848f0db23164065433580b62144460833489f7118427d845e90a31f7c5ef4335807a12c439c8461066a117a3efc62700791abe508869b126900f6357803d051218ac5ef403d8d5e2edc01e805b0fbe2a34230845f083614fc1e38b21074622fc49f47df8d5e09545db803d00b6118422f806307460e7c319853f0fbe13fc2fa81ef048200d400581270a6216542bd862505fa1fac3c38ba30e361a7c11c87728fbf124449f83eb15120ffc29747dd82962a5a3d9c4070a5d1ea602f82610e5d1e8e024822c8f07310453b85908eff230439c476f84fe265230ac995050a1ce2254c95d0c49128e280852e838f1cd417f8730819f1a6c0fc826111a9017e12b825b0e6900f601e862b0fd618543578a8d00b62bfc20d83c6807b1abc180803d038e017a01ec7eb06021e1c5ef825504fe0a2c01e80ce86030a245ef41c784aa1f743ef87a9060212a40e38717142a0a2c4a28a1b0edd032e2538460807b128c06587a1007a1de2065c4a30196224438d87210d3e193452689470e61032e239873480830104065405f8f52017a36dc9fb0e4d1b6601780d100b91abe02d85fc838f1e0c3ee87df0f2e0c0439f84a9143a292a067c7b10f661e1439b878f0d5e1a6c0e3405f8f061f743ef899316361e5a02dc0cf00b612b4228848f089e034401b881f18a9016e02d80cf0c4e017a2e0c7870fb2) (ReplayFast.packedGroup 6 0x18ac313843287af1e2c3bb82ff07ad033e3a187730f7a1e1c0678b0888671fac3cd87430ee61e1c400869b161110be4528b0a87af1e2c3cf87770e8e1d7c35787c087570eac3bd885d0e9d0eae1d589450e361c8434a864d155a2c2a1d5cba314ae1d321c3c4d71115077e2ea8712839f0f9c58841a5892a123406a83e082cb00f40b9816509b20cb43158b8f0c4e2f0405c832d09b200843a48203091e0694208880c82cb0594315817282cb00f42b28173039e135c269803d02ca0e1c00382110176009c4b487a90c4e077c55e873882cb1424107802717ee177c0b2438782e6073c26b803d004e0d6e2ef800b074226aa0e7c173007a0b941ad8565039d036606c811886b700f40b982e5000a02ec3708027092a0f941eb862709790b961958b2a839f073c013803d0a1205cc2ee88ca839f05cc01e8b7b0016073c2108b2b004d073e2ee83ab0a9905ce01e817306b6141c2848505039e02e4083854483bf06744c7842e812713f41d3843308c617f40498010839f00f42b28387007a0d6c28285090a0e17cc0b981cf09a2077c0058a33017612442fe41cf870e00f41ad85050a12141c2f9817305ca002c05d81cf0e9218b41a684110c910e1e01e8565070d0dfe34f837e870f00f40b9838708520e9c2734387807a0d6c28285090a0e17cc0b981df004a10b400580bb0e92179c19d41df870e22840ef8552870f0e1c0138553001607542994387870e0764299800a8a8b008400582110e910eb647f861686b705cc1d6803d06b613542a243ad807a05cc2b284890e82139c1d68c108dcb122c1ed87a689631e7c1838776891310a4216854c86b700f45e0803d0c66315c3728173096202e4083800b091215941ad44898912226a1adc6e5007a315c1ad800a896300f40b98c570962139c5c887408e93262415b46e582e600f40128c490bea24bc56b4649833e2602321c7c30ec21de449a87488a3f02ec28f86e0834b263c247419d803226320b9c03d034a00940ce85070a12141400580bb0dc212541fe8173097b104425e819f01c226020b9c1a5033a00f42848507001602ec24a8423084e009401181730c5a0cec2b285e78aa6090c2fe454583021ce20cec19d041e215401e42a5831e0ad20cec173034a315c2fa819d0015069601e81a50a0a0a9443b80bb0a3f27b448841a5807a15940b981a5007a1084259c3170c6512c62b2803c88431d0445088610a9d069601e84b102e600f45e081a483bf077c2f341a598ae17d449782a9091e125425981a500160dbc41881df03b615520d2c7ab001505ce01e84210c5a2a541528173034a147c2a286430aca255a321c009119a25bc5ae84030c7f0e943724545854a00f40058aff0756204228fc025082215844ab851f087a14c42978123080e067c2a2451f8baa16dc50183ab00150a965be803c834b05cc01e84210c5a2a540d2851f0aca083c01e862d082210f415281650bce27740ec82af05a6055228fc1a5007a10843168a95001615941adc3a110810a962b085310a5e21041b484071526002c5ae8970834b05cc01e84210c5a0a9411081a4854b18b40d285a901662a0c2c1849482e7108401e86e110ee05cc28f800b091a009421383d708461dfc5ae86430aa905ce21086e1007a123424780b902e6009c4b5835b0c5a1f2c1b782d510820abc2b088950b6a0a920b9c4210dc22adc0b982d512ce002a210c03d084217cc2838509001602ec54a86e10cf220da210c7df004a008c31f803d0aca0e944658421111a192454a88b50012233437248b595fe0e72324c88d007a1f7c01285650c92255a446c7df007a1594359848c8a3f0094011851f091906960d28881004d1f7e3ef8632908315442a681dd0bcd1f7e01e88410963141c284850510ee12c43ef4877807a14242838c30908300f449785f5152615941d088769063179c18741658a9e05940958c628fbf244400544898962257c41b84b3103e064c24447ab903e24223a0c551138a153231fc63f0c651ace21384230a991926258895f125e190a31fc03d0ac213f431f883706360e0c608463f891e02cc10e852f175630922f1cbf11286182449687ce8b77108c1de430186021e6a299c211116914a630d88c70c0511ae1298a51056d0d6e3708195031621021acc31b106214ba18dc533037a14ba180c26f1191072e0f882570089069603080b9152a1ebc00540618042008c1c9403d976e0184269803d167a0e541d1839f0c4e065c013832b0f52045c54a85bf0016083c5d581cb17e20ae43e787d916061b9c38b87eb0c1214a43d541978046211c19689630d3101865db8197007a135426884bf00c20d641ad8649004e16d418085fd0aae00dc4d687df0d660c6c00881a500160e7c1df83f9086a100c00c89a086b701840cb835a86b3065c030862d06b61eb41808bdf136e0d644da86fb00160124582435b860226521acc5f3040e002c1f3846b0442276c00c80170b79065e5db835b09aa134425f81970bc601842dd8941004e0c544d685570bfa0d64146888d041e2c022f0c94f0c0116ee4ca8bab0c7e223410880bb004e12461ac896886b72edc0cb85e300c2100422f846100ee0e8c1cf8491004e17840058315032a083c15785f506b604bc1dc443d881616ea0cbcbb700c2192421e874109aa12fc2f182950f32002c4468859136a))))) (q (q (q (ReplayFast.packedGroup 6 0x6c643a89590b7224941d040978c3e025a074c487169a0d74074409789b2135c0138531008606c425684870956125c2698097040a001410380510072154c4ea8449050e30dc3838bb308da10ea2a9cc070c6d08160d884ad012e14c40218bf10b6a2d3424b85530702220c01b800b040a051c220822f0ff609542fc879d0e0d154e298804309a62a3a298c1b1097b12b402183d688832df446743d797e2292204bc0430656025a1d0c8750d122d221bac3a106e90ed627585f483631f4426c84d7004e06c41da83d71282135c26c8b5d032a002c217c381089d0f5e00d8b248363010c0d88636876b06c419584d909ae010c31b83b50d6a0fac5ae83d6876b0e041d085070aaa0dd40ea86e4836306c4308895f05c22c920d8c5b509b2135c0d883b507d6257c1ebcaa5032a002a1dac38b068106c61c08340834b28a401283e5034a002c2c7844100a229dc0d84117822e0c8c31b43ab816e12521c9c4ff06350d662ec83e510be179a1a4cadd120e165424b858b156e123c1ef8b1685ff12b42d78b188293140c0a4853085eb087400e8611037614c20cac20f004e06545fb82ae85cb14fc2304291816e1dc2121c49108c108fe2e98b8f0a0a010c5a684ad06aa04b431b8323004d08e627e86b3127e14bc3348358842327bc18541e38a4e00da0ecc48d004a008449f8b9c825b2cac093c3210c6d03de028820c81d30cac597800a812f2d3425584ad090e062c42b40438086025c2698812812f010c2b28627123e18ac10880e90a0a174c41c854d0a9e0e841d2823f025a002c018803508a611441da86ff171e228407c809681d30844021891f0aca18ac11c80e90bba07645a882430c4903a611c804313ce15943138bf10422247c31582e50702220c3b8849101d202dc01380d70bbe2dac59588a10aa60ed404bc097019d03a62b2891f13ce2fc4172888308a22d3424b83810ee2124449f85b504aa15fc588850910aa04c40748127025a03dc102855105ea0ed40e0809703c612f41eb893b0e421934585842f058e0d2408781c70e6508e602189e70aca189c5f88211123e18ac26b84d90c3e0b941c082390016142442a812d0a9d08e62b2891f13ce2fc4172888308a2121c24b80d7047222dc14282708473114424b837713ce2fc42b2891f04aa0e4c27585f30072018c4ea8abd0fd624ec38d86df0d2a1a7c3cd8239133e1d8a11cc94504720bfc1488b130a310e4e2fa8741123200d41da8097051d0b9612a844f08a6125c255803b086a0f1c5468b6d012a0eac1eb879e8423010c2b28bc10726084417285bb0bba2d445b7816a8b77147c2bfca61089e12ac005843506b70e841de42118726010c5e0856509ae1364311802706b6084405d852b09f72e7c22744918a7e0fac3b8801916190e4e02188390f321ea410885e700162d1c1c9430f821a0d12106c20311560b6c0d782b483bb008431280ff0ee21254004850706de0c3a0ecc5dd0951065e06b8aa281d3082c42a40438c4e065c02184d3142a118403e807f12fe13ec5cc8885004e20ec5358117158e07644a18bf10d36299c5ca86510fd6125c1bb82b90f9e182438d86df0eb2027e2ad87d88087065c31381dd008603a43ae809f050a17ec5b6820d07761c2440e43bb8cf607b2106c197013e2db42fd828503ba010c3ae8a6b02a62e542dd83c3000e274204fc627032e0774021875d14d603a431585fd0c9e1364311861f01ae027c1068381006e002c50f857f0e1230d2106c453172a0834016824c813f11ac1c083bb0016012c04f446b889e114c37f804b11cd07764ca8567071e2db457684908087065c3138043050a09fc0ee838108d6220c2288709892e09c2235c329125e08242878133025e11aa021c6270b6a065c31585fd006e113c32786230d96077402187ea83bb065c4be81dd1729010e5f885fd0b6a00dc227849700861e1c38d86950dbe14cc3e7875711de1d6a365c2090a55193e02d8b6f125e2b840978a208b7719243158627032e03a417a8453172a209450f84950b0a15fc2c4862503820cbc0f540e9865203a2219c5f306e907760cb820104fe17d44718433025e05b40ee8a25153a26cc312443384fe0804435864f0495065e31381970fd50fde3cc84330e8d065e1fb86270c5616ec269845f032e0e543b0840112fe252c1cf85330d96009c5f8800b0f9e0cac0ca820f022e0abc2df82b9033a0fac24684970c121c2438d47618f521e643a3c5e7004d1b1616381ca8b770fdc3628567071e2cec24884d7151202ec24a83f90b751b16315879b07ee189c36283878f320e1a362cbf10e2614cc3ec877304be1f3c3ad82c70d891c4e3a186c188de1ef22f3c4d70bb20f943f284950a162fe21c3c4330f520e1c013850b09ae17643f240d78232035c5a544338046251a1c3c7a90fba002c01380bb070d0fde31585e700b610cc29985fd07ee11840488453071e17021fbc4330c5614cc1fb85c08d5f13fc59d43f78bce016c31587ff071e124459d84ab08a6008c4ae84ff15120fdc36086248d37192400d86990d8e2c4428d8b948c93199c5a68a648427001c00482131369179e31584d309ae10cc29985c10ace12422eac04b08a514ce5508057051625ec1458803006e17f2067c0cf097b29f439a40cf819e1d1c23787c089231ffc1c78b3b09562acc21a83bc8867) (q (ReplayFast.packedGroup 6 0x10dc07140b180f6025c1c5838f006e010c26984d709b202f4002820700a2009c2ed80e30aa603a45a989d50072122c058801d13d603be0df81bd11e903a65a68485036227aa071c051095a18a443a868916a6046c071881e817b00dc04b838114a601ee07480bd006e010c096811712fe118403d80ee822f04b407480bd006e010c093811717aa287c2ec85850756009a08bc043012e03a408b8377071e1fa43fd816b0b7e2f14383870d0dba1bac10687d882d7049c096804301d202f43928037070e010c02586250c6e0c8c1a88357004e02641f2853e824f00dc2ed812d008603a40934117806e08fc5c785050ba620745948116825b03a405e84ad175e123a08bc8a108420ecc2aa40e989a6010c3928043012e0e3c074803709ae02f426c80270bb61ea4269838b06ee21445a9801d090e121437f818d17ce13ac2f985050b2a06e457587fb0fd2018c03889450c6e0c840f0815717ba045c40d85130c961c7438c8add1095045e2fc87070e0a1b74411851304761db2074c04309a602f425687e2817b00dc07480bd06b2081205ec043012e0e3c074812d0ff60e0401b80bd02d6002c53587e903b21c9422f8117072a16fc0e78bc483b300dc04b838102d6002c53580bd122a03a40968043071e1fec1c5837710a200743f48bc50e0e1c3436e87170dd61f640ec85bf041b1f3c2768c5b0286145a0ecc50d145216545a787550f020d243e9416b817a03a401b804301df05ac01340bd8086025c074812d070200dc256848f0c5202f405c80ad0016207c5358611128a0ae453284ad091e0e3c3fd845101de00ec131830b0fd102f607484ad091e025c1c58037017a005c4288648817b007417f80bc825b0e0401b823f171e14142e9881d165210841d985d681d3025c01b838101d204b400584d909ae143401385db0dfd04b60218037012e0ddc1c78381025a076410687fb09b2135c1c5885108a2007401d800b0a1a009c53587e911662f143e485950e0e1b743ec8b4f0eaa1e0442e87d2841b1ea45a341d98086134c04b8725006e0e0426c84d710a2207c30f8c2b001504b626c84d70ba6175c5a3800b0766110204bc097100a04b20d8c14f169104b604b8037025a1f54529412d812e010c5474097812e113c0d8812d03b225fc44f846083b3010c09685d50e4904b60968b94839f1c3437587d90a7613b43e7412d812e113c0d88037047e12b42558b4d0086114c0e7805b0d5e081421a81d915fa04b2102c02307ca2c420ecc7fb00b610d454f83bd011e02541ca83b1156600241f3833d02da1b4c12885bf0fd22f1438687b917661bac58141cf87ee00da0d8c037095a05be021816b8bb6049e0938624825b016c22983bd078e012c04781cf08c20ec204bc44f012e03a602184d30e49025e01b8b470bb61bfc286846a806f08340748097008605bc1c7838b036200dc1eb8037071e0e2c0d8812d095e0f8428d86990d8e2c42096c38f091a123c0ec840d032e23c41998c0d14f20d444d44037871e0e2c0d88037040208142fa403780860e3c1c581b1025a16d401b8381044624fc161816a8447125411180b716fa138c00542239622009c002816b82d62d420d8c883095a123c246834b036105be10680e9012e0d040b7839c840b010c5ea812d0bba141c2a487710922094c07f802682df081402d816f08922d340a6831b0a6e14040a782228893123c0cb8b9c840b081427e816f06ea1fc21cec39d089e12ac021834101d20834405809707c21a643638b11017a0b6c22f8a8e87c3010c312863706a20d3419083231352009c1f0800b0a1e24621cec043041a025c1ce43d797aa25f434c851b162108360218449041a0e3c1eb4449841a03a41f5c8830189083604b820d089e2d34074844900b60c6c281850100162e2c1f544498ac613f418d43eb892a0b6c1fc83bc85b7108c1b78770858700241f588dd08462242106c4bd089d065e34c80ff0c49052e0a58a8a81d303a404b82c307020e2c0cb82db169a113410688ab01762f8a16dc38b0702010c24683eb084e24f20cbc0e905860e2c1c08097008612b42468aa1032e0faa161c0e90406113c5a682db076a0b0c0218097004e25fc54743b586562b521cec813151d03a604b804301d20e3c22784ad076a0e743f443b584120ca42fa8a9515110e7604b80e9071e114c1da839d0176012c24a83f908462d9a1dac0e9071e114c01d8097089e2d3428f83b50b2a1dcc3ad825d03e22a2418d843b8a6a155c09b88790bf10ed604b851f01d20e3c2278a75169a125c5d5800b0a020c6c2ab863b17890e761c78a8915c60e72074c04301d21fa2161c32d017219e20cbc97f0e4903a602180e9095a0f5a074c097091a010c227851b127a010c246844f0a36309449f842311221fec10783b516de0ddc35a862912be1ff430885f90b2a1c1c36e8c16812f010c3f48097071e134c0218a8f09a6010c39280e900860b0c2568497012e0e3c269845300962a2459d8557032e17e41398718832f1c1c38b893b0fd503a6161848709562d3404b838f01d20c643d3852b035e06cc2f9853481d3010c26987250586065c04b84d909ae03a4013419786521b2a074c38f08a6012c24284d909a6010c1958a8901d22cec4ff83b711e6065a161c7ff012d0a1e3f5875b05861e1a102c5630471025e02180970fd1) (ReplayFast.packedGroup 6 0x4a407f801912b20cec2c9802507d1063e0c780d915a616cc2d382df040602dc02986d910a607420c7c20301b22b4c4eb85230be902de06c8ad3016e087402c89d70a5a115a05bc0b701b22b4c10182df031e069400e85b900b2066c53641a580a6102420283410022291c134418f816e036456982df04060ad4092c44f08a210243fa40b781b22b4c313862d00a6080c16f801b002e16bc0d985b3016e259415a8263002209fc2fd80b9094e0d0419d85f5004a2df41dd81ed0f9e11841ca84bf0c3a1fb206cc6270c5a014c10182df0c16037c53980d912a612dc25a81af031e0044115820b001609fc14c85f500460dc452d40d9834a04940d7800b054a036428085f4854b002c02e801d045a29b420385fb0945037e256817281b3005c06f8a6c80a7080c16f828b045a014c24181650092098c1158125035e18b431380d9053200840cf881f0016142c00e802307ba162c2f484990f110a6610180bf12d20cec480426384060b7c13140d985160b7c241862d01b2185416f862d0516036424181650f8e1ef401587ce81b3230406c827980f22532134c20305be08ac11686fd0f120164131cb6112c909761d38565102609464f281ec848f230406c8079076e1192121c8b90b9610542a0423f8b4e13fc538423983e6223a020c30704ae07c40204223850a188c4fc422188a6101c22840f988ba04143a040d98516080447c8a0b01f20362106c5f305ba22ac3fa82b512d216044bb420b880e08c43ed844d0971081e1c48455029e14d2102c4c909821de401b876a83ff005c25d41e990e6230a0efc2b5055e03fc49c41dd8f1a07a461f41d98ed60c1c3c941cf932e00720d8c285142a0f3403c8807041610a419b8902831b113c1d9880682df19e457d82b082b7230c183837f0e5105064af8a93056104ee4b4833a8217083c15240f5829a0072020c2c7008100ae07a87eb0936144401587e104020a1421f84c102160014004850d02e21a9c02b82b9045e18143fb87150496254433e863308f618841e487028217144410082850df6015c0b840f5840205c4052c6a700ae183c34480a38716115a015c02b050a1b742fe855709de042c28a802b0e2e080414286dd0bfa155c56287eb0c4e18b428886a901ea13bc09b8141045602941f786888057056c3f686270fd6126c288856b17e213bc10a8235087e13045658abd0fb225b4378871b0e2a1b7c33e85150a26293c23d847d02760fc41b380a3005607fa0adc7270ad6130455e8c6c81eb127421f84c101e9042e13f82010a2215ac5f885990b3610fc26084ef0d5218b431380a5093a03d6531847d0f0e028416f82b50f1208aa052c79b04fe08042b58653002a2af43f684c118da09bc5d887d90e521cb40ab815902b62394125824f07320e5c17e80630cba190408580a501e9051608280ef89c200dc27340eb8746136c22f40bd806e03aa05bc203045a2a6402c8b38811f023c23240ab8fd229bc05b80ab0fd502ee01b80bc816f1fa43f580b714de1fec25f8037095a1fb43b9826f028a248205bca6f016e12b43e780bb0aae03bc0b5c46d0f7902ee3b984ad097e11b43de84d509a2009c05d85f9028b09a412e874315421d6a05dc1c30fc213bc01b87ed0ee612b423c87070e0a1b7437688731806272c30b8973175a0c542e385950176203c28a89c10eb61a1c35e8145027a0bdc0c2857681df13541d38a35089e23440628381186502ee10188990bea02ec5be40bd89a20e9c42040b7806e18d204bc2790e6900de01b80b7012e02f401e816f0ba605ac50181b101de06320d8c037074a00f20c6c0bd02d600dc01e856102de174c282854f012e2b5c41c416b806e02f40b28097016e00f40b78b8f0ba618ac0b5818d0d7e14142b2854f091e10441108a3d0b19063628280ef07ca260c5e681de82df02dc05e8037007a05ac0b2816f0ac213f411c85f5091a12540c6837881cf039c542418d806e02f401e816b02de158411c84fd016e123424a8411087a02b43d9801c82df00dc05e803d016e204c0c6862102d602f40b7803702ca00f405b8aff083606c401181cf09222c7c3b841b1817a00dc0b5862b02ca06c401e41cf8aca0d6a0c6c0bd02de02dc0c641b18fd6033c3e78abd0a4106963ed89de831b18941988023006e077401e416f82d602f401b803d012e02dc0138aff083618fa0b5c627017904b612d8044824f2e0c521411b81721dc208bc42b08bd03be5cb8b8e81c71fa42af87ce812f02dc01b80bd007a059459585df03ae189c07780e30a0a025c5f585930ac208841ff85bd08c2123c00b8b0c81c702f405b80ef006e00f401085df02ca2cac0ed80e3004a090a077c0b7006e02f401e80ef0aca025a077c025006e02f401e85df016e2cac0ed802102ca038c1ea862717e20cbc19087710142159421084eb189e1eb407787eb048e1dca077c79f0eca07e414c879081d3125416d845e817b1fa423880bc81c7001c283855506de2c4205ec0370f5902de01b84d3176d02c62778658812f00840128b8f0a0a108203dc7f90bf101be0ea82ae80870cac1ae4039865e058c1058252806f00dc0218097071e0e2c03d80b1017a081c02880e3070e03a40778117016e01bc61c8038822f009c4c585d9034a2d32077c097071601ec05e80370162038c0b740e981de16f2071c005095a))) (q (ReplayFast.packedGroup 6 0x200434e8717001a1fb401b87c700061e6c3c382bd10dd014e06d803c801b000c30989c680071e6c03487eb00061ef4006875b1182014c313878705ee1fb43b981f904be029425f84c500b61f1a006c7eb042a189c5ef87eb0c4e1fb400187bd0f3609ac10a806900ea1f1c26280c503de07c43b98079050a2ba4038809b049a093c5eb85fd0f9e0bf40ab800d0aae050c33f861a818b1fac31387ed00d201d43e384c500061ef43cd826b0fb2029403c828515d2082404d824d0bfa1f3c3d682fd0aae13b40a1844b17c902963f687d90ee622ec14b88e91079026e03c82850412201c04d83b70bf901d601e834102d20e2c4af40038fd611643cd80690fb2000c3ad80530f0e189c3f6835308d229fc3d68729014a1a7c10086cc800705c410a845900d2111c03a87cf018a0a142fe86270aae1fb41a98af1041201c4064806b000610fc3e34071800a01c454e40c9841226742fa400382861fb43ec87e104de2ec46368a0702b21ca40fb86df11ca2194355839707ea000c1be40c58f361dcc12b81f100d21f6422c80750f9e13b431387ed11760d4c4fa87c7018a0d040b4803b07160ae44af82190f0e1a4406486da80eb1e6c03487d915d2189c3b988bb0fda0d4c0ae8c5d0c3501a603987bd030201d43f584690f5a247c07c82850ee601a43e78175013b0e3c3058a01043901d603a85ff030218ca04dc24d013a026c5f08055023101a603980750f5a039c3f583530f3609ac0a187ed0f7a02240f88b45028a0ae416281690f8e2b044fa815b0e5213c427980690d2a18e4502821a82d301ac25680c500aa297a0a2c14311ee07a434840e7938e01d601b87c700e61ef431586270f361fac24d80e702d20a145708209065201d424c85430a8e09342ab87cf0c4a00ac0a2875b084a234c57989c282d31dcc3e387eb093605a4131871b0d2a2af43ad82c7039623dc01d81430c8a1f3a131c8d30c0a1d6c15c828b090508a616381f1120905a60398bb680eb2b84104832902d20934038807516e6009c5be8b930a99039e31387eb0c561e6c3c380370f8e126c07c81f311a61c6c39086950d3e193411487cf0932095414287730f6e039a114c0370f8e189c3f5862b0f36126c3c3834f01f32af43ad40738aca21a407c807316f9085e4578216840b0ca450541bb969a113c2288b9f07161fd20d8c8bb04c614a202fc05f0e621d2c136876482e708143b44093812612546068b9481f303e445140f180d602ee01b86328127001c011829080d701ac049873900d600f401b8173157a1474049c06b007a159440980930175037e06e81bb04520bca035c06b07d60d02035c62d0f361f8406f8339066a1f3c01b87ed01be1d6c25685ff089e0314025806b01e2002c612836d06d212fc49784630ee6018c0ad40f1889e0ddc14a8bc103621f64078877280d70cd43e780370fda037c3ad84ad06a601ac5e08c6d0fb21ca436f86b512be18442ca88ee80d700dc3f687bd06a612b42278b9f0172031402a804b06ee037c3ad83350f9e18b40058c2506c60db438880ef125e1654207889d0ee622ec394825703e21b7c34f89c100d6155c24487d8866b12b419d844f018a015419a433b81be0ce62568b80866b0e4410e8b5a866717642ed802680bf0cd402f874e86630f4432a432393e2005207cc565074e204c21680f886431c5c354860508fa0ae405082b284a30044128845e8417082c30841e583ca0e9c2ee81ec862b0a2c40a42ff8a4a115217bc201050a282c56f88b1048d0b061608600816f008c05b42db84060ad2161c2dd044e0882152c40708a50a6619286a484d3008c012833884cf131458e404f809e002a131c2c70f350836100827f153a0084081816d158d07ee0cd8b0e83bf0e041de40f988c603e422f41d193ce25843a241a789fa158c2448740831f0c5c15740f78812102c22740ad815a124a06ccc211752124a066c27d141503264398823137a116c504405d83f607f432083d30191014620380e10975000609e800110ce085c0668572809b1e8401b87928067185c0e6861a805b0b7c101862d0c4e0174002804d0a72063c06c802d00a200cc1168a6d04fe2a342fd801b08a603dc05a83bb016f009419d402d831e036402e86270c5a014c10182df03be1b6401689690e7202dc19d81a708c102de029805d01be01340c781df000a1b6405b85390eb9063e02982df040600440c780df00ba00142fa88bf016e02bc017821d045a275c56985fb0a4a12e420183c6816f080c16f82b503a2005c106404d80a6080c2fa804d031e13f4583404d816e080c02e85f501be001402982df0066077c36c804d056a08340e88505160d083600d81b309722b4a0efc0df00ba001410182df14da006c00b84b9074100ce06c805d01be189c316820305be014447a833718b21e2419d82b5004a00cc55440b7816e1ef20d2c27f0459063e02e82df00a223d40a6895308a102de02980b681bf017400380050c4e05cc06f86e1154a099c2d6866a81b30174002820305be226401787e714d902de237874280bb189c316805304060b7c06c8ad3016e063c0d2822d00ba1b644ac82b512d224042c0892f0676069c08184610e7106960c780b702ca036456986270c5a080c16f827f034a277c00c8017041a17d20d2c20305be06f43c4815112ca0ad40ef82630012) (q (ReplayFast.packedGroup 6 0x1fac01b87c70936159c3f080c70f9e2fc42ab862b0f361804567810f04ea1c6c390875b0dbe19c4326820104fe2abc09b8c0b045600ec15c86d1068a05dc17e8abb0115003602980bf095a12ac3f587950019014e06386c100a6125c2568b4d01b229ac000807d0222118421484d5109a09c206cc7eb006e1fb44da83e70b2e08042df8287075a12fc172835280a7000402989b507ce276c06c8ba080a7014c01b87ed0eba2bc205fc209136a24bc5358c2d17f202fc24986c9004e2ca449341f783ee25a42478493084a009a0fbc0b91085050e0a1851883eb20940b74045818e1e1c0f9879b08e61eb416382150bfe000412a87c7093601143398270829b07d40a6847708a608b41c4841883eb08bc0fa8232809b1304264804c828b0e3c2b3814483cb15840f241a5840206920fac5f3040e10620f4c1e90343254c17781a083d307a410e805905e211542968389027107a60f4844e827f140c09f41e9872221d20d0c4b712a608740a681a1046217cc20c83890a6906864a9814d096e087422681a083cf080c0f38953095a182c0a6820b0462068629a81a1027d079e1018ad3043a16c402c88ab05fe17d20d3c86900ee069c22f41df88e6031a0c7c301031e1c9a068c0d1000d072e0d982b2836b1a7c41e41978a0a24ba0c7c6dd0e2e144c30083770bd5029e4f4897f014d06361cf81de82fb09f434b417b955618120bac4a112e905c605c881882d31dfc03e82490a0e155207ec56d08f5001e00380fd0009001e51c80fd000d05960a3823082c70e9c12840538a0a014a0acc283123d05161e383c3083a0e3c46f8435115a14dc00d8b34827f14044a44139883208c208fc01104b9046610a821082232cc44cd410d8202065a07cc4190369033605a8544817f082414c40af84020332005c0af001502d605a800a80fb01f4005404b8096002a018c031001500d601a800a805f00bc0054007800e02fa002c005017d020600280808107001404140798402033403c832f13d21182079c55d0bf1039e000871281b72a4c45f40c998961e1a063c0010e85031625887f2814b17f43158001051d026e237872e80eb159c357407193461cd4132876480d31fac3c387430f361edc5b487c680bb1ec43d2877d0e6e2da43c7405b899e1da4183879080a7287c535800a8093014c024816480a700dc2d3862e809316a405985ab169a124c1f3858315260ad45d38476807f11642608353005300dc3e3400f8936099a000c06900060a3400087c7006e00f4299800f0ee617f45ef80290aae0c4c1048353049624bc0388157133a2ec2007c00300021f1c034803d051a26543e785330eb61f64007802b83e213b412c855b142d003e00087c700d200f4299875b03e2000c146806900021f1c4ca87cf006e1fb43ec80890e4e1b9c34e868102ba09642ad80490b9a090c079800e8003000c146829b000618b43f5849b007e022403487d900561dcc31587ed03e20cfc27682590ab6050c10b82cd059e014c36e87170d261ab422583f300020c8a029c55b02ba1a0434e86e70e4e05ec07985cd0486079a024c15d04b2156c0be403f80060a3431587ed0eb600ac3b980690fb226543e784ed098a014c3c3820305a60b9c23c803f0f121e8c0244053922e10e447087ac80930b4c16d818f017d00fe2e4822f0f0e015c48b84390f5900ae001828d00d22ba43e7862b007e1d6c100802b0f7a01e456f8a0b0e462a7201fcae90f9e01a43ec855b042a000c146862d0fd61fb401487bd087e133c5ef849b06260824125807102ae2ec44da800b0256248c190872680530a3403c889717bd00362ff80ba8007000c02d80370f8e126c03487d900521f3c2ad80030f36014c3b9804906060c1417e805b006e1f1c006815d052a00fc3ad828b040601d43d6843900ba127c15c88d50455017627682fd006e1f1c309871b0e2a2394331867d159222a42df84170c4a191c33084bf0dee01742e7403f84be08a2014c79b00a61dcc0248303060a000c02d80370f8e097c006829500d21f64572875b058e07c424d81cb11a6085c01d871b0e2a04fc09c86450d2a19f43d68439111200fc33184f711b6190433a8661079600a2024c00300d21f64029877302ba1e6c12f85ff00921d6c16381f1150a1a7438b869311ee08640a1803b0f9e191462288d28093000c02d80370f8e014c3b9800d0f3601a43ec828b15ca080c2fe87cf0aae126c04d82dd153208b418a80488137080c01b801907de026c15c822d04560126024878916bd026e276815d04be181438d87210dbe23943268a4f11d622a41a28343082e043408f4075851617f42ab820315ca17fc34b805715420ae416e86fb045e102c1fe81371536178a02dc9c70005014e029875b000617fc57487cf050a00343cd80690fb2016c05d87c680b7050c13582c70ab6082424d88d3042e1c6c38a85ef03ea07dc36f86950cbe17b433e8a4f043e168402d84c509821fb410287bc80b711f423d80c706ce20a2029cae90f9e0a1400680030bfe01a445b805b0f7a014c01587c680b7082406683290c650036034800d0fda00dc3e3805b050a2ba43e780750eb6080401587bd00f22b7c123822302c62a7203ac787001a1fb402d8ae90f9e0a1401b87c700061e6c03487d904d608e40a1843f087204443de87ad092e06342fe405b80d2) (ReplayFast.packedGroup 6 0x30c085411b896a254c25681910129044e022814280cb2ba4032410988662a4a077c025004203ba083c2651079041615b81d50e9103f6598807d153903ee4a4820d165903d61c783c3078e10745598b3a81d30a2c07e40df897e117c1a940db909e1392022c145008a0042066c15d010d031600d81fe817308040be40478c16011c40f403f807e1ef2055c1d315a9026e04d8750808b01140a240938a0e0dd2043cac111d221f2030c0f5057d013606f85348093041443d4041804202e4043800900c201041018749020e12541b985f4808301840438009017201042ff84ad00d6123c43880aa8083018404980870012012405c8021006e02f402084bf020e21c43a481ef019a1c9c38b80db092e02b41c080c48083008405c8061017a00dc0498049010e008c2478495092e24fc1b9892f0bea07bc0628037015a1c5443987ed08a600ec0668173009a231402040cd806e22743f640c58fda2eec3af80c50f3e1ddc3e9861b04ae1ca42298695007624c410d40bd90b203a2030c08700c20f9c28587c5169a064c31881bf109d024e043800901720c5c0b880bd019a03ec089809281f70c5c0b880b9019a123c25587a70cce06b405e8023092a24fc16a8087001204241b080930122114a066c0bd010e002405c80cd01b706d422740cd810e0c5c05c8171095a2d3425784ab05aa1e9c0d680fb06c2086414681e4817b0c5c04380b907ce1f145a08b4d03261e9a056c9bf0c01021e05c8087091e12b43338037152612cc33c4087815a2a4c08381050a56021c3e240ad9526008c08d81070a5602e427d404981b602f402480cc810f02e4158867907be1ebc056801c8093021c024882b0306064c5a640878712140400480db017a02e401087490406021c333800900422d340cf87c508aa213c1ed895f01ba2d7417d40db817200845d58149169a199c3e281070396115406683db07ce00740cf80dd109d03365d580db0199072e1c480db173d052605c814907122a4c06d8b270cf105265d580b9029219e42f98203010f021c29a81bf039505260838567047102f605e84530172041c333810303c62c9c1c480491526052461d40bd8172041c2478667089a02f411cc02306360e4c280811a84671f243418774845f014c0a1422b858a0c3a114c751087e1d4a020c7c100821d42026c04d0f21088e4708a6e843f001c2314219806e18ba0c0c41900ae243a0b1c5650302058a10bcb3b071e04fc22942118a0614040bb420b8aae14bc3fd41a7874e069a09cc1a108aa0e441c486890271081e10482ea840b080457340d7942a23e407d80d683fb004c1398b6283ef2524228417983ee0f9c549401380261c5c3f6803702f21f1a0f2c381159a114a0ecc9b51291071601b87ec836b309433584928103204c4348105010105ee1008bce821f200c2278453132e00444a4801d073e043a05ec563017902b607080dd015a0f9c61d41778096114a04ac0090a1a02520a6cbf909262d540fb405b8c2e186402d81d88287077c3d640cb89fe032c2d387830a5e09041c68383004a29dc04a410f88060efa07ec057029900ae01586e68153012c22840a581fe001204ac58d0b22109c1f4405380a62654319828900cb00440a240538ace05da022c567071e17f404a8452803f081402985bf018e1fb401b87c70c4e1fac24d801f0eb60194315879b11a61c6c38f86df0dae11cc3d685fd008a2db45b7892f097e13ac4e98431078e05141bb8bf102861f3a032c053040a1fb4052801f80a622dc02982050fda18ac2df87e10c4e1fac01b87c70936031c103878708de1ef4423801f05fa189425f84db00ca1b5438b86a912661f3c05487ad0c0210e407e40a9840617f42fa82c30421019610180c70c561e6c4e98473086217f43d6818d151a17d4161825d032a0844287401f818e08143f680370f8e1f8431387eb093618ac3cd877308de1ef41038261021e000400f85ef03fa02a42ce859f17e215b40bd82cb0ca600440f287d90b8617140ae865d00ca131c11e847b0cca1a8a054c10f09361804390864d068a0d1c16482cb038a02a426183d1058102a624d86010e3e1b5c38a867d0152131c16083cf06f502a632b83310cee02a4240401f818e08143f680370f8e014c3f086270fd6126c315879b0ee611bc3de82070f0e080c130810f04160d1415c801f087217d43d685fd04222a345f8860104ba1c6c0da87d8803f08143f6862b0f36031c08787e10c4e1fac3b9826104160d1c0e2834505960b2401b87c70936085c26184c70cba007c32986f50b3a174427a86f0842f031c10287ed006e1f1c3f086270fd6126c31582070f0e080c2fa84eb0cc61bc436780fc842304fc22985250461082e06387e1040a1fb431387eb006e1f1c24d862b0ee61e6c13080010d721adc34f8717107e24cc3de87cf002220f40f287d8840f1dcc3cd81f90f6e0af458486b70e2e1a3c2b78606840b031c000826f08de047c3de41778bfa0a3431940d98a0e14244a4405380a61594137408b887e096c0f88a3680a71fb43138052808b011413f875a80a7155c2b2856704de250c3f58bf10f9e00043f087ed0fb200442e285c3006e1f1c029877302ba18ac24d80c70f361804087871b0e3e1b7c47286d70a2611bc4548377072a0d941cd83bf0d8610c432384c709d1014e2b2826f0fda)))) (q (q (ReplayFast.packedGroup 6 0x1c17e8a931822013c2c482b5012a017c028819d011e0fa202fc2b900061dcc313895f0c1e1fb41fd80a911ae115402f87290076026c34a8abe812b2a4c608804f0b120ad404a895f0c1e0fec2274095952630440278589056a01bc019800700a2067419589e91666117a027c04f065a0cac013808f81d6039a045c6c50f35013e0458c11152601bc00180b700a21eec4a9808f004e040c0d4804f103e297c14f858e811f075c4b488350b1d01460378003016e2a4c019800705fa1fac0478095066e014204ac7c7007e060c24d809b11a61e6a047ca930006012c0548c3b018a040c052813a81173044282806f000600e4196831c80df022c1a6806e81170c643f6862d0fd626ec00387c7136a142c1f182a70b2616442df8595001d01be001877306321fb4003862d137600cc17e8a9318220ad4275819300de30ec0318221003a022c3ad8743145607c412d891281170a342fe8115134a2662037c7c705fa30bc025806f085230cc26f406f88c21d6c3a1808b0f7900ce10189b500660b4c62980848067080c4da80030f32246c48e8c531876040c019803900de064c14f8a6c80df0b6c2c7870105b900e619989388067162416d82dd07fa0fec22a4007800e26ec42483e509562d3424a8b5d0326216c15a85f306a9001e01b8799011e18ca001c143000600dc00380bf095a12ac3ca8632800f001c5b68285050609fc001806b0412050c2fa81bb002e0794019850309fa19142b38bf903ea03d419280bc8067001c01985fb007100ce001806b0fd600dc003814304fe0a140dd801700662ad410485f508a2125c056871d0dde114c1bb8133025e2f0408e89bf034613ac3f68041052a0adc2958253055e294422f82b9036e25fc1ca83b9004e16fc0e183ad099a132c4078687030a15d43eb87cd0ab61ac201cc00300d61fac01b8007028609fc14281bb002e00cc55a8451092e02b438a887316da1fb417e8327048a279423088d68067001c13f82850286000c0dd801703ca2db410485f50082143c5fc85650cf20c94122802718761b242268aec800f000c0358209028617d401b891f0376006c3198313040e2d7403740038006189c019803900060ca43158209018a025407080a5158e224c00382b703aa05b441c8748812b0ca41048651114e0354003825303aa05b441c819e806700e400183290c56050c10480c3018a02545e08033014a229c08680d50009029607082fa8067000c1948209158e00cc449409592ce14340cd88628073000c194862b0412189c01c80a501b6259c3d7819b0666034c5d2889313260252052c1430006082401c89b50c4e0ca431580a9107222fc3ae81688073000c1948143041200e42fa80a501562e6c03e40ab81562e6c51c40ab856e19e43a4895501a1029600181430412189c194862b1126093414281688073000c194820917820294129803912de24a4069810d000902960018627065218ac0a1820900662b84563828503ea1142019c12b016625ba001c003032e031c10480a50bea141c23787bd00fa11842318871141d000e01987eb014a044c0a182090bea18b4016815303a602ac287800303c502ae17085af0326070405581ea822700cc08987ea814b08244298bc10fda1f1c26280330fd618b43cd815900661fac3f6817f014a07a40b840a58e4e1bb40a18209018600b430880a50b5e14340aa813483d3082417182a1000e094a0bfc92318d905c60ac80330fd600b40b8850d03f6272409a417180661fac01687ed041231b4393872d0dda193405282b902e20adc17e875b1322031a0b8c209178d02964a181430412030c3088959014905661048c6a820b027c3e74033938e00cc56d8283112e081c189820902b217d42808a3902090566095896f056e2e9416b80048067271c141889702b21f1c3f68a2b093600cc0b889bf0bc105c610489b50f3201f2019c283112e0c4c19f87ed041208d414a87bd02e210fc4da80330e2a181415c896714721a320acc159138d044e0168112814b007c03582090c221654052817f0aea1f82052c0a5055d078e5cd85f4800718b4104802d096e030c2fa850f0006079209fc13f0271074e4a9814c8273115409c83910a5a21d20e5c319171d07263288b6f033227a2061c4b7018506d64f4816a835b055c521414d885e05320d2c42f03ed02ce05982b68323152c0b54135841e04d20c1c71b0e2a1a7c439861b0c85053622784510716013c00e408f895a023c549814c828b07a40a2408f895a023c306818282fb15c4228844f009601541c8850305e9025e13b809682f3176c4f4417383e207220b4c1f508a205a42294051804e139423082d1094e1144229805112d105a620384bb01aa211204ac19b12ce067404a40a5814a0ad2076c3af02d2119a04cc03701321e6a019c8730cfa186c30b803308f611f40768413062105c600f88fd0159058e60187ec8293058c319406f825e01bc0b6402b89da00ac475412387d2163a085c4bb08a103be091816c81b70ca42db40d181de1892059c0d3000d026615c82bd034a1e1c19488a701a2224a047c4ad14be02cc0bc8684808f011c314862d02922eb416c8953096a12b408d8193011e2a4c0258b89055e0d5c1a88098811f0e041cf850b0216114c5b880db011e0efa0a4cb650f0d042e1d48832818712d44a984ad12be) (q (ReplayFast.packedGroup 6 0x18b40a440098c560006004800f006e189c000802c8013077c3d68009003e00ac00187eb17be00dc3e3849b04e2039c0c3827901ad00ae0048064803f189c007c00b00130004004876f0022002400781450285003e0388003045e00dc0344009801200cc3ec400980121f1c0ef800e80130024078400f806600244a1800308f200ac3d688b70aae003c31387eb17e2126c04c86070e361b7c3e785150a2604dc1bb88d905f22662007c009003e09fc23c80331286000c3f684c501921ca4472853d0a76055c1ca886b158e09a408184e508be020c007402b80061e1c3db807100061e1c3b981f9001200cc41e86a10dd6250c00f810511d5002600487ad009200cc004803d0002010401580450ee6000c3c387c7087211cc39f873d038e13b42f8404980020104038402b8056077c3b340458006159c065404180662432004c04500020104024800100e2010401980030c4e1fb40ee800911ad012600180ce808301d4020804580ea00cc3ae404180020104017c41916420e7c0174041936e06944da8c530082011405d80c4808b000c4d38a6c8083000c3c3877303f200040388033095a189c3e387ed0fb203343cd400991d2002201cc22503b100be0248462805b01c400180688057077c00187870f0a0172007c2010df603ec54e400b80062f7a004c0030f0e1dcc0fc8066800f11bc063400381ce050c0078007003e002401c80030ee600bc3f58105005a0104005879700561d3a005c041000e003c01787eb005a01ac3e3803900061dcc00587ed098a1d6c30e886d02b5002e017800a808300243e7402f80121f3c00380390012250c0a1809f137e010401b87c70bfe003c0018773093625b438d86df0a260ddc2278453018a00ec04580eb17ee1d6c01b82030bea043c099802e8083001c00489bf0286003c01c894300061dcc3f687cf013e063a007c62d03be1eb4004862b001e1f1c0008041000e000c02284010376134442c82d5031626ec157404580062a4c43d882c805f0adc0868a86801f001c00f87eb137e003a004c143005e00242808389008a03a44fb4045805e0e2422989970a02246c566402f975600bc6178644805f00bc5498c3b12920112017cbab005e191201fc1f10cd9003e00787ec8073039c039811e80672af408f87128017189c3f54007828600e401985bf000e1e64025803f152630440058bf9016a161c19982af009e125c15c87ed0f6a014425a83ad0fd501464af84ba809f1e64025805b007f012c00389b50a160ab401f859106d6013c541873a809f012c4da82ad0a1600fc2c8836b07ba0f243cc804f0142113c3e38039006616fc24b84bb0c4e1fb43da847f0e56185a01fc007009626d4156842f1506207c2058595007200cc2df87eb092e00fc25d8b1d0389012e0198007011e012c2be82b3037e053c41a844f070a0e242de404b800e00cc04789b5009601442298385010e0072028c0070066023c02589b504060004566404f80a220aa025c007006601bc04740398066001c3cc803900de002c047403980961e64019800700720074110804f011a023e54988ed1821023601c801d136a0e141ee808c809f00bc4da850b07ba302201cc04b0f32001c0c98039089e114402780878be62a4c1b586308073001c025805f05c2064c00d80390cf22a4c41584ba8073001c025805f05c2064c00d8799054600e425d405f83260abc15985f3152618c4415836f043d012e01980070af203dc2be857b02c217d448d8c110566012c00e881f0372017c043808d873e0422043c36908be121c062405f889e11441b4882508c6117c048808d02f20d7a025c01715060492019c0330326012c2f98a9300be03dc00e806f8702265a02fc58b10120f740e7404b800e16dc0198193029a001c02f82b10066064c070801d080e114c01980070b6e064c4a987eb00be0ac424b82b9136a000c3b9803b18a6012c3ad874303e204b202fc033000e16dc4da8193001600bc00e82a5000e16dc4da805b805e1142028c199032601045168b4d004e10943648bfd055a26d2019c0070b6e00cc01c85f3126e2a4a01cc9b517f20ada019c0070b6e00cc01c804f936a00bc15b4039807217cc54988210b2500e60198007150600e4027881f0975013e2db88bd0b1a0b744af8b5d0be6142c017816e80671144019803988160ff42c74033800e1144541803318221b8c3df84528067001c00e85f312f2042a003c003000e0aa415580ff136a1e645fc802f001600cc01c8451009e189c40f84b5016e048a027c00705561e6415489b5005e000c07f8033007211440058bf9009e12ec1ec87010b1d013e0198003000e0aac15489b50f322fe4017800b01fe00e43f582a117ee1fb4027858f0b2a1c0400e81bd04621d6c51581b0809f0fa412083fd08a900ce00382a90f3226d45fc800b005e18b422882210975001e3cc8007000601bc02789b50a160a9c01983370072164c1b783e308be2fdc2724033809e26d4153829d03de142c0378033000e1f1c17e80030ee6014431387b50fda02dc30d87270d52016c24b860b17d616342c885e907920dbc23d843f04521e4412b808702ae15942a8405b94be005c0e94051809e26d4153850b00de001c3e380030fd601442c985910b7e00e42ca832d0fda016c5bb872680a3013c00383dd06d62662027c06f0066) (ReplayFast.packedGroup 6 0x1c5c00987870df2126c4b687e111a616543cd8881036a072a004c0030fd5001601b8003803e000c31487ed08ea0064537800b00ce001400e847500d6019c004401d80ce000c52a82ed0722019411f400b94de11d4015800b000603940138273003a1d32015c0010016009e23a800513ce02741c7826f0422013c0184021970a022a002c003000a11d401082e9017229ba010c003000a11d4578801d944e05aa002c00308ea088c0028bde8017002c23a400588ea000c111801d0ee6000c16c8475000229bc3ad87e10f9e014c02480050b2a023a002c4c503e213bc04485f912421c1c38285c714261ab44398823087e11144b98005027a20ba00ec4750006088c23a800302d6011c53740198446000a005c0910005001e3b9875b0fb207c44f940058c7a19bc407806d02e5000e00f84710f5a007c3cd8007000600143ad89e70f0e1f640f982bb0aba19cc08c4003800a27bc003800313ce169c27f838f009e27f409b875b0bf21c1c34988bf03de19cc10d4003800e00f400289ef0032254c25b84b50c1e05ac3ad864501d601145fb81ef0006002a00cc7ff000f007c3e7879b003a001400389ef0eb601ec38386930de61e1a003c03d0322001c002801d007a084c282816b0bea006401a8868803320e428285d3005204c444886e30b2600642118074800f001400e803d02d6152c3e789ef0eb600a401084450886111c3cd8007011900863ad80210e0a0232003c7070d261c3c32687870ee6001c413822b132200fa010c78701621f8200ec03d00420154075801d12be2fdc3cc81d3002e16bc02f401d80aa257c0758029003a020c0168044804305ac00f400b904a2b340a04009889e05f41c8852716b500160218004800f1edc3c34005803e00140038057007a00a40048953096a182c229838102d603ac053807517cd001e002800912a612d40d0860b0016080441c8011000e00842fa8033009a06bc01583c51566108c013402b886a0fe4013c5d90b1d001e00480050016182c003400b801206844a98051000a0024305811b1292142c389802f0be9002602c8005803e00ec002805703022b440048953028e114c1c0816b0bea002c28740098302015c0158611010e16e2002c03d00760024100800512a612d40134009801200ec020895300a3014401787128083184422a838b070216e420c8050801300f401d800512a612d4226805b00820024389405b840217d400880d900b5010601480d90fde17d44a4820300ba024a002c03d007618443898005008101760418425084e12a202dc0330e150146118814700a100ae02b80a28043080441c8021005501664e78a5e800f046c03384b70e2608044da8c53022201f41d18007187601bc23040278bea1c4c05c8011040203ac013843500661c2c1e0844d02ca143a002c20100aa03ac2fa85b9173211440d281b303720014097861f03c227a2026c9b518a608c2005c00b10d1011607583b517ee27a45c38bd8808701543444041834a01044d4400b81b2002a01dc1a100ba04fc02d8059043a21d43088391009900c6262892080130024002401d8b720072004c0eb00aa10d43148033008a06340048031007606fc30780948077137407581950b8100264a486891351001600f846108be0e7c61780550c52001410a8b210d12051c0128008800b118422f839f185e005c01d80290eb627bc186809900ee029c00280430f0d02660f98053104e0c2a04ac0550c521ffc228861110ea00ec15c895f0eb6007c4f7878703e6014c185403180621aea00ec01d12a6114406e861081270e040494091808e05aa047c0670c21022e60e892b049901ce1cf8176804f02440134071871e113c0a589970342043c00d808480df0404039406b88a201bc035844e80df01bc5fd807080d719ac49f8c5100d500b62f98a93073e242a012c75b005a022c23a801e80430cbc0108025040200a42ed8c2b0bea142c03e80fd04a607544b2858f00ea00641fe80730c22089c61d402d811e1d6c4f4802b005a045c2f2402d93d200b4312402b93d2080453585f50a1600aa047c08f003e05ac048cb990bba256c076408f803e1d6c100816b004f256c2d286251656049c013408d93ce014c5e2408b95be076c057408780360e82042c4790975001623c8004810711e41f6407588f20fa2039c479018101c624987c680df12343e3406b891e1f1a034c4ab0f8d019e25687c680cb0f7c3e3402f830200ba02ec1a10271016e16f81e680ab12d435a4001800208ca029c00101c501460008c42809f0004105404b80020742024c0011491011600088f280830004149403d800218d201bc0010c5d00ce0008568805b25fc5cc402b80fa118200fc0010fd1003e0008bc8801b000431b400b8002114c116823106da04a45c4807d0525002600085f6800f24bc104800718762fe405a8aa8800f0824097832704a5000e01d8055043a18442268211087614ba000c1430002001c00487bd001e002c144862d11c2014c2fe80110aae000c0158ac71126055c03f881708be037c5d8800d003d00ae100800111c200445c2834d12fe0e8c20f8085136226bc5c6401f89ca009420f80ef13620afa001c00f0fb21fb400187870ee60c240fc800100160a242fe85570c5a014c47087430f9e057408386a10d3e1bac39488a902c60e5406f400f8002))) (q (ReplayFast.packedGroup 4 0x8140b3820104f62dd443f805300522e1c41c80f901262cb4011808300362b0c0098006802f088c025400f892e02b2003c5f9110e2732001c0030056003a001c02b0dd2000c00b80070e0d005e2fc85570031001e000800500521c5c4b6859500e205aa001c02b0dd2001408285f90e0e1c5c0038029093621bc05682b902d60004014802f009a26dc0d2803908a605441c580170005001e003846d004a1ef2015c00d004f088c000401d82d601e40004019842e000200ac0010ffe102c0384013857205ea005c0690d69001e10a8001801a007c0038013002a0004025800a802b001c0c880048027001c00a80010016069c0b5400788ea002400a875b0002001c3ec8773002603cc0f8815d0e0a208c11d806302d611c43d68463071e2eac0394015800a05ac18f82811461004e3ec87870aba07f2001c0030109003e001800e800f1f3c00587d90012156400585f90e0e001401480270ad61d6c01485590bf21c1c38b817509da1b7400c80130e0a208c38686eb0936007449d8605002a196c23682b90d161ef401580070ee617bc4f8813d02be13e411b8121039a0622015c209039216fc19981ad1591009e38b89bf12d900762d084a511f500662d1860303561452005c00b0f9d0036001800c8017014c00480050eb600a42fc87070dba) (q (ReplayFast.packedGroup 2 0x9c12a89e1000a08044f18061001205aa002c0010006009c00289e110fe004412a816b00fe205c0758007006607b2004c0150015001e00082010041000e004800d0002001c00b8002800f000411186e90002000c00280070446014c2fc87070e2e05ac000802f0102069441c800e800f00743748001003a) (ReplayFast.packedGroup 0 0x7c00180010056025a000c001004e1ba2000c0010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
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
  intro h44 h56 h58 h59 h61 h84 h100 h105 h112 h120 h122 h123 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u20 := (R (R (R Z4044 u56 56) u84 84) u120 120)
  have u48 := (R (R (R Z4143 u56 56) u112 112) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z1246 121),(R u70 Z1944 70),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R Z521 u67 67),Z1407,(R Z2301 u61 61),Z3509⟩,⟨(R u71 Z727 71),Z1538,(R u121 Z2522 121),Z3841⟩,⟨Z1013,(R u100 Z1721 100),Z2733,Z4083⟩⟩,⟨⟨(R u71 Z311 71),Z1298,(R u71 Z1994 71),(R u128 Z3246 128)⟩,⟨Z580,Z1457,Z2339,Z3577⟩,⟨Z814,Z1569,Z2571,Z3879⟩,⟨(R Z1056 u69 69),(R u100 Z1775 100),Z2770,Z4101⟩⟩,⟨⟨Z433,Z1351,(R u57 Z2078 57),Z3321⟩,⟨(R Z630 u69 69),Z1487,(R u48 Z2383 48),Z3641⟩,⟨(R u20 Z858 20),Z1589,(R Z2619 u59 59),Z4027⟩,⟨Z1105,(R u100 Z1848 100),Z2817,Z4130⟩⟩,⟨⟨(R Z473 u66 66),Z1381,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3385⟩,⟨(R u70 Z679 70),Z1516,(R Z2430 u112 112),Z3780⟩,⟨Z916,Z1634,Z2675,Z4062⟩,⟨Z1158,Z1889,(R Z2853 u120 120),(R (R Z4158 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z1255 121),(R u70 Z1950 70),(R (R Z3184 u58 58) u64 64)⟩,⟨Z527,Z1414,Z2311,Z3522⟩,⟨Z735,Z1547,(R u121 Z2529 121),Z3860⟩,⟨(R Z1028 u5 5),Z1727,Z2745,Z4087⟩⟩,⟨⟨(R u1 Z373 1),Z1312,(R u71 Z2002 71),(R u128 Z3294 128)⟩,⟨(R Z601 u5 5),Z1466,Z2348,Z3591⟩,⟨(R u65 Z828 65),Z1573,Z2580,Z3883⟩,⟨(R u6 Z1073 6),Z1783,Z2785,Z4117⟩⟩,⟨⟨Z450,Z1365,(R u44 Z2121 44),Z3333⟩,⟨(R u6 Z642 6),Z1496,(R u48 Z2388 48),Z3732⟩,⟨Z878,(R Z1613 u64 64),Z2633,Z4031⟩,⟨(R u7 Z1127 7),Z1852,Z2821,Z4139⟩⟩,⟨⟨Z490,Z1385,(R u48 (R u44 Z2224 44) 48),Z3412⟩,⟨(R u7 Z695 7),Z1520,(R (R u48 Z2459 48) u64 64),Z3787⟩,⟨Z942,(R u65 Z1670 65),(R (R Z2695 u84 84) u120 120),Z4067⟩,⟨Z1191,(R Z1900 u69 69),(R Z2857 u120 120),(R (R Z4162 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R u121 Z1261 121),(R u7 Z1968 7),(R (R Z3209 u122 122) u125 125)⟩,⟨Z556,(R Z1423 u84 84),(R Z2326 u125 125),Z3563⟩,⟨(R Z760 u8 8),Z1555,Z2541,Z3866⟩,⟨Z1037,Z1736,(R Z2751 u125 125),Z4092⟩⟩,⟨⟨(R u65 Z402 65),(R Z1320 u122 122),Z2011,(R u128 (R Z3313 u112 112) 128)⟩,⟨Z613,(R Z1477 u125 125),Z2363,Z3610⟩,⟨(R u65 Z835 65),Z1579,(R Z2589 u122 122),Z4017⟩,⟨(R u70 Z1091 70),(R Z1798 u67 67),Z2796,Z4121⟩⟩,⟨⟨Z457,(R Z1373 u123 123),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3351⟩,⟨(R u70 Z664 70),Z1505,Z2419,Z3739⟩,⟨(R (R Z894 u66 66) u84 84),(R u128 Z1620 128),(R Z2644 u123 123),Z4053⟩,⟨(R u71 Z1142 71),Z1866,(R Z2831 u56 56),Z4150⟩⟩,⟨⟨Z503,(R u20 Z1389 20),(R u48 (R u44 Z2235 44) 48),Z3434⟩,⟨(R u7 Z703 7),Z1526,(R u57 Z2496 57),Z3816⟩,⟨(R (R Z949 u67 67) u84 84),(R u65 Z1682 65),Z2713,Z4072⟩,⟨(R u57 Z1220 57),(R u6 Z1912 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4166⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z1292 u58 58),(R u7 Z1978 7),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R Z576 u108 108),(R Z1451 u61 61),(R u48 Z2330 48),Z3570⟩,⟨(R (R Z789 u72 72) u112 112),Z1564,(R Z2566 u58 58),Z3875⟩,⟨Z1045,Z1763,Z2759,Z4097⟩⟩,⟨⟨(R Z417 u105 105),(R Z1345 u59 59),(R u57 Z2070 57),Z3317⟩,⟨Z622,Z1481,(R Z2377 u112 112),Z3616⟩,⟨(R u20 Z847 20),Z1584,Z2594,Z4022⟩,⟨(R u70 Z1099 70),(R u100 Z1837 100),(R Z2802 u120 120),Z4126⟩⟩,⟨⟨Z466,(R u20 Z1377 20),Z2170,Z3376⟩,⟨(R u70 Z673 70),Z1511,Z2424,Z3763⟩,⟨(R u20 Z902 20),(R u128 Z1626 128),Z2649,Z4058⟩,⟨(R u71 Z1152 71),Z1881,Z2846,(R (R Z4154 u56 56) u120 120)⟩⟩,⟨⟨Z510,(R u20 Z1395 20),Z2276,Z3467⟩,⟨(R u71 Z720 71),Z1531,(R u57 Z2503 57),Z3830⟩,⟨(R u20 Z966 20),Z1701,Z2727,Z4076⟩,⟨(R u57 Z1229 57),(R u70 Z1935 70),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u57 Z1229 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u121 Z1249 121),(R u70 Z1946 70),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R Z522 u67 67),Z1408,(R Z2302 u61 61),Z3515⟩,⟨(R u71 Z729 71),Z1539,(R u121 Z2523 121),Z3854⟩,⟨Z1022,(R u100 Z1722 100),Z2736,Z4084⟩⟩,⟨⟨(R u71 Z312 71),Z1301,(R u71 Z1997 71),(R u128 Z3247 128)⟩,⟨Z590,Z1460,(R u48 Z2341 48),Z3578⟩,⟨(R u65 Z821 65),Z1570,Z2574,Z3880⟩,⟨Z1057,(R u100 Z1777 100),Z2771,Z4113⟩⟩,⟨⟨Z437,Z1353,(R u57 Z2081 57),Z3323⟩,⟨(R Z631 u69 69),Z1488,(R u48 Z2384 48),Z3651⟩,⟨(R u20 Z860 20),(R Z1609 u64 64),Z2624,(R (R Z4028 u56 56) u120 120)⟩,⟨Z1110,(R (R u100 Z1849 100) u108 108),Z2818,Z4131⟩⟩,⟨⟨Z474,Z1382,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3386⟩,⟨Z682,Z1517,(R Z2431 u112 112),Z3783⟩,⟨Z935,Z1640,(R u100 Z2676 100),Z4063⟩,⟨Z1163,Z1890,(R Z2854 u120 120),Z4159⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u121 Z1257 121),(R u70 Z1951 70),(R u128 Z3198 128)⟩,⟨Z548,Z1417,Z2317,Z3524⟩,⟨(R u48 Z749 48),Z1549,(R u121 Z2531 121),Z3861⟩,⟨Z1032,(R u100 Z1730 100),(R Z2747 u125 125),Z4088⟩⟩,⟨⟨(R u1 Z385 1),(R Z1317 u122 122),(R u71 Z2003 71),(R u128 Z3297 128)⟩,⟨(R Z602 u5 5),Z1468,Z2360,Z3593⟩,⟨(R u65 Z830 65),Z1575,Z2583,Z3885⟩,⟨(R u6 Z1074 6),Z1784,Z2786,Z4118⟩⟩,⟨⟨Z451,(R Z1370 u123 123),Z2126,Z3335⟩,⟨(R u6 Z648 6),Z1497,(R u48 Z2390 48),Z3733⟩,⟨Z880,Z1614,Z2639,Z4048⟩,⟨(R u7 Z1129 7),Z1854,Z2823,Z4147⟩⟩,⟨⟨Z493,(R u20 Z1386 20),(R u44 Z2226 44),Z3415⟩,⟨(R u7 Z697 7),Z1522,Z2488,Z3789⟩,⟨(R (R Z945 u67 67) u84 84),(R u65 Z1673 65),Z2700,Z4068⟩,⟨(R (R (R Z1214 u72 72) u84 84) u120 120),(R Z1901 u69 69),(R u57 Z2926 57),(R (R Z4163 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),Z1263,(R u7 Z1974 7),Z3211⟩,⟨Z561,(R Z1426 u84 84),(R (R Z2327 u105 105) u125 125),Z3564⟩,⟨Z771,Z1561,(R Z2562 u58 58),Z3868⟩,⟨Z1039,(R Z1744 u66 66),(R Z2752 u125 125),Z4093⟩⟩,⟨⟨(R u65 Z405 65),(R Z1321 u122 122),(R (R (R Z2034 u8 8) u36 36) u56 56),(R u128 (R (R Z3314 u112 112) u120 120) 128)⟩,⟨Z616,(R Z1478 u125 125),Z2365,Z3613⟩,⟨(R u65 Z837 65),Z1581,(R Z2591 u122 122),Z4018⟩,⟨(R u70 Z1093 70),(R u100 Z1828 100),Z2797,Z4122⟩⟩,⟨⟨Z459,(R Z1374 u123 123),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3372⟩,⟨(R u70 Z667 70),Z1508,Z2420,Z3756⟩,⟨(R (R Z895 u66 66) u84 84),Z1621,(R Z2645 u123 123),Z4054⟩,⟨(R u71 Z1144 71),Z1869,Z2843,Z4151⟩⟩,⟨⟨Z504,(R u20 Z1390 20),(R u48 (R u44 Z2236 44) 48),Z3443⟩,⟨(R u7 Z704 7),Z1528,(R u57 Z2497 57),Z3823⟩,⟨(R u20 Z952 20),(R u65 Z1685 65),(R Z2721 u61 61),(R (R Z4073 u56 56) u120 120)⟩,⟨(R u57 Z1223 57),(R u6 Z1923 6),(R u121 Z2943 121),Z4167⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z1293 u58 58),(R u71 Z1988 71),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R Z577 u108 108),(R Z1453 u61 61),(R u48 Z2332 48),Z3572⟩,⟨(R (R Z790 u72 72) u112 112),Z1565,(R Z2567 u58 58),Z3876⟩,⟨Z1048,(R (R Z1768 u3 3) u36 36),Z2760,(R (R Z4098 u56 56) u120 120)⟩⟩,⟨⟨Z421,(R Z1346 u59 59),(R u57 Z2072 57),Z3318⟩,⟨Z625,Z1482,(R Z2379 u112 112),Z3619⟩,⟨(R u20 Z849 20),Z1585,(R Z2615 u59 59),Z4023⟩,⟨(R u70 Z1100 70),(R u100 Z1841 100),(R Z2803 u120 120),Z4127⟩⟩,⟨⟨(R Z468 u66 66),Z1378,Z2183,Z3378⟩,⟨(R u70 Z674 70),Z1512,Z2425,Z3775⟩,⟨(R u20 Z905 20),(R u128 Z1628 128),(R u20 Z2651 20),(R (R Z4059 u56 56) u120 120)⟩,⟨(R u71 Z1153 71),Z1883,Z2847,Z4155⟩⟩,⟨⟨Z513,Z1402,(R Z2297 u61 61),Z3470⟩,⟨(R u71 Z721 71),Z1533,(R u57 Z2505 57),Z3833⟩,⟨(R u20 Z973 20),Z1710,Z2729,Z4077⟩,⟨(R u57 Z1231 57),(R u70 Z1938 70),(R u128 Z3096 128),(R u57 Z1231 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z1251 121),(R u70 Z1947 70),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R Z525 u67 67),Z1411,Z2304,Z3517⟩,⟨(R u71 Z730 71),Z1540,(R u121 Z2525 121),Z3858⟩,⟨(R Z1025 u5 5),Z1724,Z2738,Z4085⟩⟩,⟨⟨(R u71 Z313 71),Z1303,(R u71 Z1999 71),(R (R Z3263 u123 123) u125 125)⟩,⟨Z593,Z1462,(R u48 Z2343 48),Z3579⟩,⟨(R u65 Z824 65),Z1571,Z2577,Z3881⟩,⟨(R u6 Z1067 6),(R u100 Z1778 100),(R Z2776 u56 56),Z4114⟩⟩,⟨⟨Z440,Z1354,(R u57 Z2083 57),Z3327⟩,⟨(R u6 Z635 6),Z1493,(R u48 Z2385 48),Z3663⟩,⟨Z863,(R Z1610 u64 64),Z2626,Z4029⟩,⟨(R u7 Z1120 7),(R (R u100 Z1850 100) u108 108),Z2819,Z4134⟩⟩,⟨⟨Z480,(R u20 Z1383 20),(R (R Z2221 u108 108) u123 123),Z3388⟩,⟨(R u7 Z688 7),Z1518,(R Z2432 u112 112),Z3784⟩,⟨Z937,(R u1 Z1644 1),(R u100 Z2681 100),Z4064⟩,⟨(R u20 Z1168 20),Z1892,(R Z2855 u120 120),Z4160⟩⟩⟩,⟨⟨⟨Z141,(R u121 Z1258 121),Z1952,(R u128 Z3199 128)⟩,⟨Z554,Z1420,(R (R Z2323 u105 105) u125 125),Z3545⟩,⟨(R u48 Z755 48),Z1550,(R u121 Z2532 121),Z3862⟩,⟨Z1034,(R u100 Z1731 100),(R Z2748 u125 125),Z4089⟩⟩,⟨⟨(R u65 Z396 65),(R Z1318 u122 122),(R u71 Z2004 71),(R u128 Z3303 128)⟩,⟨Z610,Z1471,Z2361,Z3596⟩,⟨(R u65 Z832 65),Z1576,Z2586,Z3886⟩,⟨(R u70 Z1086 70),Z1786,Z2787,(R (R Z4119 u56 56) u120 120)⟩⟩,⟨⟨Z453,(R Z1371 u123 123),Z2161,Z3339⟩,⟨(R u6 Z650 6),Z1499,(R u48 Z2392 48),Z3735⟩,⟨Z889,(R u128 Z1617 128),(R Z2641 u123 123),Z4049⟩,⟨(R u7 Z1130 7),Z1858,Z2824,Z4148⟩⟩,⟨⟨(R Z496 u3 3),Z1387,(R u48 (R u44 Z2229 44) 48),Z3417⟩,⟨(R u7 Z700 7),Z1523,(R u57 Z2490 57),Z3803⟩,⟨(R (R Z947 u67 67) u84 84),(R u65 Z1676 65),Z2703,Z4070⟩,⟨(R (R (R Z1215 u72 72) u84 84) u120 120),(R Z1902 u69 69),(R u57 Z2927 57),(R (R Z4164 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1269,(R u7 Z1976 7),Z3231⟩,⟨Z567,Z1428,(R (R Z2328 u105 105) u125 125),Z3566⟩,⟨Z777,Z1562,(R Z2563 u58 58),Z3873⟩,⟨Z1041,Z1746,Z2753,Z4095⟩⟩,⟨⟨(R u65 Z408 65),Z1322,(R (R (R Z2061 u72 72) u112 112) u120 120),(R u128 (R (R Z3315 u112 112) u120 120) 128)⟩,⟨Z618,(R Z1479 u125 125),Z2372,Z3614⟩,⟨Z840,Z1582,(R Z2592 u122 122),Z4019⟩,⟨(R u70 Z1095 70),(R u100 Z1829 100),(R Z2800 u120 120),Z4123⟩⟩,⟨⟨Z460,Z1375,(R (R Z2168 u105 105) u122 122),Z3373⟩,⟨(R u70 Z668 70),Z1509,Z2421,Z3759⟩,⟨(R (R Z897 u66 66) u84 84),(R u128 Z1622 128),(R Z2646 u123 123),Z4056⟩,⟨(R u71 Z1148 71),(R Z1874 u5 5),Z2844,Z4152⟩⟩,⟨⟨Z506,(R u20 Z1392 20),(R u48 (R u44 Z2242 44) 48),Z3445⟩,⟨Z709,Z1529,(R u57 Z2499 57),Z3824⟩,⟨(R u20 Z953 20),(R Z1687 u105 105),(R Z2722 u61 61),Z4074⟩,⟨(R u57 Z1225 57),(R u6 Z1924 6),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u57 Z1225 57)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1294 u58 58),(R u71 Z1991 71),(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z578 u108 108),Z1455,(R u48 Z2333 48),Z3574⟩,⟨Z792,Z1566,Z2568,Z3877⟩,⟨(R Z1051 u69 69),(R u100 Z1773 100),Z2761,Z4099⟩⟩,⟨⟨Z424,(R Z1347 u59 59),(R u57 Z2074 57),Z3319⟩,⟨(R Z627 u69 69),Z1485,(R Z2381 u112 112),Z3620⟩,⟨Z854,Z1586,(R Z2616 u59 59),Z4025⟩,⟨(R u70 Z1102 70),(R (R u100 Z1846 100) u108 108),(R Z2805 u120 120),(R (R Z4128 u56 56) u120 120)⟩⟩,⟨⟨(R Z469 u66 66),Z1379,Z2214,Z3382⟩,⟨(R u70 Z676 70),Z1513,Z2427,Z3776⟩,⟨(R u20 Z907 20),(R u128 Z1629 128),(R u20 Z2656 20),Z4060⟩,⟨(R u71 Z1155 71),Z1884,Z2849,Z4156⟩⟩,⟨⟨Z516,Z1404,(R Z2299 u61 61),Z3479⟩,⟨(R u71 Z723 71),Z1534,(R u121 Z2516 121),Z3835⟩,⟨(R u20 Z975 20),(R (R Z1715 u2 2) u36 36),Z2730,Z4079⟩,⟨(R u57 Z1232 57),(R u70 Z1940 70),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u57 Z1232 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z1252 121),(R u70 Z1949 70),(R (R Z3182 u61 61) u64 64)⟩,⟨(R Z526 u67 67),Z1413,Z2306,Z3519⟩,⟨(R u71 Z732 71),Z1541,(R u121 Z2528 121),Z3859⟩,⟨(R Z1027 u5 5),Z1725,Z2739,(R (R Z4086 u56 56) u120 120)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1307,(R u71 Z2000 71),(R u128 Z3291 128)⟩,⟨Z599,Z1465,(R u48 Z2345 48),Z3589⟩,⟨(R u65 Z826 65),Z1572,Z2579,Z3882⟩,⟨(R u6 Z1071 6),(R u100 Z1780 100),Z2784,Z4116⟩⟩,⟨⟨(R Z443 u2 2),Z1360,Z2117,Z3328⟩,⟨(R u6 Z638 6),Z1494,(R u48 Z2386 48),Z3690⟩,⟨Z876,(R Z1612 u64 64),Z2627,Z4030⟩,⟨(R u7 Z1126 7),(R (R u100 Z1851 100) u108 108),Z2820,(R (R Z4136 u56 56) u120 120)⟩⟩,⟨⟨Z484,(R u20 Z1384 20),(R (R Z2222 u105 105) u123 123),Z3390⟩,⟨(R u7 Z694 7),Z1519,(R Z2433 u112 112),Z3786⟩,⟨Z939,(R u1 Z1647 1),(R u100 Z2687 100),Z4066⟩,⟨(R (R Z1187 u8 8) u56 56),Z1895,(R Z2856 u120 120),Z4161⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R u121 Z1260 121),Z1958,(R u128 Z3200 128)⟩,⟨Z555,(R Z1422 u84 84),(R (R Z2325 u105 105) u125 125),Z3559⟩,⟨(R u48 Z758 48),Z1553,Z2537,Z3864⟩,⟨Z1035,(R u100 Z1733 100),(R Z2750 u125 125),Z4091⟩⟩,⟨⟨(R u65 Z399 65),(R Z1319 u122 122),Z2005,(R u128 (R (R Z3311 u112 112) u120 120) 128)⟩,⟨Z612,(R Z1476 u125 125),Z2362,Z3598⟩,⟨(R u65 Z834 65),Z1578,(R Z2588 u122 122),Z4016⟩,⟨(R u70 Z1089 70),Z1789,Z2788,Z4120⟩⟩,⟨⟨Z454,(R Z1372 u123 123),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3341⟩,⟨(R u70 Z661 70),Z1500,Z2394,Z3737⟩,⟨(R (R Z892 u66 66) u84 84),Z1618,(R Z2642 u123 123),Z4050⟩,⟨(R u71 Z1139 71),Z1860,(R Z2830 u56 56),(R (R Z4149 u56 56) u120 120)⟩⟩,⟨⟨Z501,Z1388,(R u48 (R u44 Z2230 44) 48),Z3424⟩,⟨(R u7 Z701 7),Z1525,(R u57 Z2493 57),Z3806⟩,⟨(R (R Z948 u67 67) u84 84),(R u65 Z1679 65),Z2704,Z4071⟩,⟨Z1216,Z1905,(R u57 Z2928 57),Z4165⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z1291 u58 58),(R u7 Z1977 7),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R Z575 u108 108),(R Z1450 u61 61),Z2329,Z3568⟩,⟨(R (R Z787 u72 72) u112 112),Z1563,(R Z2565 u58 58),Z3874⟩,⟨Z1043,Z1760,Z2758,Z4096⟩⟩,⟨⟨(R u65 Z411 65),(R Z1344 u59 59),(R u57 Z2067 57),(R u128 (R (R Z3316 u112 112) u120 120) 128)⟩,⟨Z619,(R Z1480 u125 125),Z2374,Z3615⟩,⟨Z845,Z1583,(R Z2593 u122 122),Z4021⟩,⟨(R u70 Z1097 70),(R u100 Z1835 100),(R Z2801 u120 120),Z4125⟩⟩,⟨⟨Z463,Z1376,(R (R Z2169 u108 108) u122 122),Z3375⟩,⟨(R u70 Z670 70),Z1510,Z2422,Z3762⟩,⟨Z898,(R u128 Z1623 128),Z2647,Z4057⟩,⟨(R u71 Z1150 71),Z1880,Z2845,Z4153⟩⟩,⟨⟨Z507,(R u20 Z1393 20),(R u44 (R Z2247 u36 36) 44),Z3446⟩,⟨(R u71 Z714 71),Z1530,(R u57 Z2502 57),Z3825⟩,⟨(R u20 Z963 20),Z1693,(R Z2725 u61 61),Z4075⟩,⟨(R u57 Z1226 57),(R u6 Z1925 6),Z3052,(R u57 Z1226 57)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1295 u58 58),(R u71 Z1993 71),(R u128 Z3245 128)⟩,⟨(R Z579 u108 108),Z1456,Z2335,Z3575⟩,⟨(R u1 Z811 1),Z1567,Z2570,Z3878⟩,⟨(R Z1053 u69 69),(R u100 Z1774 100),Z2762,Z4100⟩⟩,⟨⟨Z431,Z1350,(R u57 Z2076 57),Z3320⟩,⟨(R Z628 u69 69),Z1486,Z2382,Z3633⟩,⟨(R u20 Z856 20),Z1587,(R Z2618 u59 59),Z4026⟩,⟨(R u70 Z1103 70),(R (R u100 Z1847 100) u108 108),Z2806,Z4129⟩⟩,⟨⟨(R Z472 u66 66),(R u20 Z1380 20),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3384⟩,⟨(R u70 Z677 70),Z1514,(R Z2429 u112 112),Z3778⟩,⟨Z913,(R u128 Z1631 128),(R u20 Z2662 20),Z4061⟩,⟨(R u71 Z1156 71),Z1886,Z2850,Z4157⟩⟩,⟨⟨Z519,Z1405,(R Z2300 u61 61),Z3508⟩,⟨(R u71 Z726 71),Z1535,(R u121 Z2519 121),Z3837⟩,⟨Z1004,(R u100 Z1720 100),Z2732,Z4080⟩,⟨Z1237,(R u70 Z1941 70),Z3158,Z1237⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
