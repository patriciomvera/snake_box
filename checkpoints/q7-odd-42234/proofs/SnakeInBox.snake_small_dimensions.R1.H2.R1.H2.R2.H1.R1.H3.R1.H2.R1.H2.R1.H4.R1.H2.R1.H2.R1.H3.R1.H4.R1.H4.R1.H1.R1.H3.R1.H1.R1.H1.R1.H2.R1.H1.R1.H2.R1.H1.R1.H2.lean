import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2455142 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16040960233) (lf 286725) (lf 286725)) (node (lf 125906229436579) (lf 3539327) (lf 125906229436579) (lf 125906229436579)) (lf 11584834533905444192282) (lf 120960574849172)) (node (node (lf 1302663) (lf 140203773386943) (lf 1302663) (lf 1302663)) (node (lf 96218878664867) (lf 15435874311) (lf 96218878664867) (lf 96218878664867)) (lf 69823216705591) (lf 16980353181)) (node (node (lf 711652314142883974) (lf 3375401) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106114751783081) (lf 126455112319016) (lf 106114751783081) (lf 106114751783081)) (lf 13624729795) (lf 130307497681093)) (node (node (lf 2214846487) (lf 3359067) (lf 2214846487) (lf 2214846487)) (node (lf 135802505322647) (lf 128657088397396) (lf 135802505322647) (lf 135802505322647)) (lf 14027432139) (lf 13355938164155175485482))) (node (node (node (lf 1089541) (lf 811059) (lf 1089541) (lf 1089541)) (node (lf 56628540137507) (lf 12214902838) (lf 56628540137507) (lf 56628540137507)) (lf 35738222026805) (lf 8120770585)) (node (node (lf 1204243) (lf 3260675) (lf 1204243) (lf 1204243)) (node (lf 4094009387) (lf 12214255633) (lf 4094009387) (lf 4094009387)) (lf 105015911309471) (lf 17114587343)) (node (node (lf 720660063086346376) (lf 3473717) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3959840803) (lf 138550545711156) (lf 3959840803) (lf 3959840803)) (lf 125908377182403) (lf 13208364209916567371846)) (node (node (lf 12819095703) (lf 3506533) (lf 12819095703) (lf 12819095703)) (node (lf 31339772715033) (lf 139652607492186) (lf 31339772715033) (lf 31339772715033)) (lf 7449731143) (lf 68726792478765))) (node (node (node (lf 1368199) (lf 1144050661371723958) (lf 1368199) (lf 1368199)) (node (lf 8486285992611741450374) (lf 15436128358) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115557187765) (lf 122610379350171)) (node (node (lf 1220629) (lf 3326221) (lf 1220629) (lf 1220629)) (node (lf 15906218149) (lf 15436226662) (lf 15906218149) (lf 15906218149)) (lf 96716463925156082222497824) (lf 6913040483)) (node (node (lf 102814874558611) (lf 3195197) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464596172608782372) (lf 116560715481146) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 126457663250566) (lf 57731273498697)) (node (node (lf 7084274890716363292816) (lf 3342701) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 101717107974297) (lf 1712333) (lf 15906676909))) (node (node (node (lf 1286277) (lf 1711436585126035516) (lf 1286277) (lf 1286277)) (node (lf 128105521160359) (lf 12214255623) (lf 128105521160359) (lf 128105521160359)) (lf 9298023808194401697964) (lf 68725718556701)) (node (node (lf 117110136348821) (lf 3195163) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 119856968712216) (lf 12819243183) (lf 12819243183)) (lf 7121298999747529801888) (lf 15504007331)) (node (node (lf 4093878293) (lf 3424585) (lf 4093878293) (lf 4093878293)) (node (lf 1499191) (lf 136352327729216) (lf 1499191) (lf 1499191)) (lf 129206375243971) (lf 16712016101)) (node (node (lf 8338730055520019054755) (lf 3473785) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 136902151184537) (lf 1744981) (lf 17114718443)))) (node (node (node (node (lf 548899) (lf 16040730801) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 1089543) (lf 125906229502117) (lf 125906229502117)) (lf 103916399648923) (lf 52232641470487)) (node (node (lf 1695903) (lf 140203706269886) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 16643981319) (lf 129204227498147) (lf 129204227498147)) (lf 69823216672799) (lf 1826911)) (node (node (lf 1253401) (lf 3522857) (lf 1253401) (lf 1253401)) (node (lf 11879686313) (lf 139649252048936) (lf 11879686313) (lf 11879686313)) (lf 15235375299) (lf 128108474179749)) (node (node (lf 4228112411) (lf 3178845) (lf 4228112411) (lf 4228112411)) (node (lf 9076653869361651925142) (lf 14630469718) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14027432133) (lf 131407411765419))) (node (node (node (lf 565253) (lf 2023635) (lf 565253) (lf 565253)) (node (lf 88859811120685952352403462) (lf 12885991488) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 68723570860085) (lf 52233044189259)) (node (node (lf 5570207763) (lf 3449251) (lf 5570207763) (lf 5570207763)) (node (lf 7315267629) (lf 12886089792) (lf 7315267629) (lf 7315267629)) (lf 140200551833775) (lf 1144036915530023070)) (node (node (lf 828750302635262088) (lf 3408183) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12148170915) (lf 12214403126) (lf 12148170915) (lf 12148170915)) (lf 1026937276495052932) (lf 13208364209366475784230)) (node (node (lf 1318945) (lf 3424615) (lf 1318945) (lf 1318945)) (node (lf 35737953542169) (lf 138553766936676) (lf 35737953542169) (lf 35737953542169)) (lf 14966989007) (lf 13429788191944845393964))) (node (node (node (lf 79791760533807327459983364) (lf 16712122600) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 16644087928) (lf 1384489) (lf 1384489)) (lf 103916399665325) (lf 122610245001371)) (node (node (lf 46732801155093) (lf 3260687) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 16912449553) (lf 3288719403) (lf 3288719403)) (lf 96718788228421268019740704) (lf 7181492323)) (node (node (lf 120407194820755) (lf 3350935) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608667668) (lf 126456320278586) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1663051) (lf 57731273269289)) (node (node (lf 6644080675) (lf 3482023) (lf 6644080675) (lf 6644080675)) (lf 136902151184567) (lf 5704933443) (lf 139104127590573))) (node (node (node (lf 1679517) (lf 139104060407996) (lf 1679517) (lf 1679517)) (node (lf 6789194545579406164104) (lf 12885426183) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9298023808193998979228) (lf 14832853197)) (node (node (lf 1237015) (lf 3211553) (lf 1237015) (lf 1237015)) (node (lf 16040452267) (lf 136349643374616) (lf 16040452267) (lf 16040452267)) (lf 869299194036617376) (lf 1876069)) (node (node (lf 10537361557) (lf 3293515) (lf 10537361557) (lf 10537361557)) (node (lf 30239992635415) (lf 704584) (lf 30239992635415) (lf 30239992635415)) (lf 129207314800843) (lf 1117020816129425576)) (node (node (lf 55528894275619) (lf 3375485) (lf 55528894275619) (lf 55528894275619)) (lf 9150449853405433594008) (lf 6241820741) (lf 16040911055)))) (node (node (node (node (lf 1597573) (lf 15638077617) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 1187973) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 105015911211163) (lf 8120885333)) (node (node (lf 139273) (lf 70927023808577) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 17046683655) (lf 129205167055019) (lf 129205167055019)) (lf 106115691405471) (lf 69825364451407)) (node (node (lf 2214797335) (lf 3309867) (lf 2214797335) (lf 2214797335)) (node (lf 1466419) (lf 12080185396) (lf 1466419) (lf 1466419)) (lf 55531042021443) (lf 1062975421309026468)) (node (node (lf 6375858207) (lf 3318163) (lf 6375858207) (lf 6375858207)) (node (lf 1515577) (lf 16643981398) (lf 1515577) (lf 1515577)) (lf 15906480325) (lf 1071986469458493610))) (node (node (node (lf 1613957) (lf 1728691) (lf 1613957) (lf 1613957)) (node (lf 100617059377319) (lf 14228168788) (lf 100617059377319) (lf 100617059377319)) (lf 35738221977629) (lf 52232909905947)) (node (node (lf 82814444134824463330082835) (lf 3383707) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686315) (lf 14228267092) (lf 11879686315) (lf 11879686315)) (lf 9371810785588751548574) (lf 14832771233)) (node (node (lf 50031738724379) (lf 3178809) (lf 50031738724379) (lf 50031738724379)) (node (lf 12282388627) (lf 125356540198966) (lf 12282388627) (lf 12282388627)) (lf 56629748359235) (lf 9076870068535266394310)) (node (node (lf 10805829789) (lf 3178857) (lf 10805829789) (lf 10805829789)) (node (lf 66524279119897) (lf 138553901154406) (lf 66524279119897) (lf 66524279119897)) (lf 16040714443) (lf 15906726061))) (node (node (node (lf 368657) (lf 16712007864) (lf 368657) (lf 368657)) (node (lf 89464347826477860678582308) (lf 17046741118) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 139100906021021) (lf 990912328639266970)) (node (node (lf 99516071190675) (lf 3522835) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 92369177608216) (lf 3154468903) (lf 3154468903)) (lf 106115691421857) (lf 7181459491)) (node (node (lf 981871590655615122) (lf 3522881) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447573) (lf 139650460008506) (lf 103916265447573) (lf 103916265447573)) (lf 58829979607107) (lf 66527500509225)) (node (node (lf 6644129827) (lf 3473779) (lf 6644129827) (lf 6644129827)) (lf 106115288703145) (lf 5839151123) (lf 61030076833871))) (node (node (node (lf 385041) (lf 70927023726655) (lf 385041) (lf 385041)) (node (lf 8560118009301034123400) (lf 14227767303) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 69823350956091) (lf 139103053766869)) (node (node (lf 47832447000599) (lf 3457315) (lf 47832447000599) (lf 47832447000599)) (node (lf 8781505959783715651750) (lf 100066832859176) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5570601027) (lf 59930430971941)) (node (node (lf 12684894365) (lf 3490133) (lf 12684894365) (lf 12684894365)) (node (lf 11437260579666835849238) (lf 15704342600) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1053962173398212802) (lf 61030211084331)) (node (node (lf 55528894341157) (lf 3473789) (lf 55528894341157) (lf 55528894341157)) (lf 1531963) (lf 121510330785989) (lf 140203773485287)))) (node (node (node (node (lf 1335443) (lf 130857723101360) (lf 1335443) (lf 1335443)) (node (lf 56627600613411) (lf 11275378728) (lf 56627600613411) (lf 56627600613411)) (lf 855787295844155546) (lf 8120885273)) (node (node (lf 1187977) (lf 3187075) (lf 1187977) (lf 1187977)) (node (lf 1053944579064422562) (lf 11274616849) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 140200686117047) (lf 12913148743045081579550)) (node (node (lf 88520954929289) (lf 3309873) (lf 88520954929289) (lf 88520954929289)) (node (lf 3557187603) (lf 125356405981236) (lf 3557187603) (lf 3557187603)) (lf 97926090784102505085681668) (lf 57731273482279)) (node (node (lf 14966595743) (lf 3375461) (lf 14966595743) (lf 14966595743)) (node (lf 66524279136309) (lf 126458467762266) (lf 66524279136309) (lf 66524279136309)) (lf 5302214727) (lf 68726792478821))) (node (node (node (lf 319495) (lf 16712130743) (lf 319495) (lf 319495)) (node (lf 127005338427555) (lf 14630821978) (lf 127005338427555) (lf 127005338427555)) (lf 68723570810925) (lf 12765561280206010400794)) (node (node (lf 10403111059) (lf 3195149) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 14630920282) (lf 11879686309) (lf 11879686309)) (lf 1581121) (lf 122060556337312)) (node (node (lf 10404368998033204142098) (lf 3440955) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1482805) (lf 138550679928886) (lf 1482805) (lf 1482805)) (lf 56630687948871) (lf 9076870068535266164902)) (node (node (lf 106113677893785) (lf 3457387) (lf 106113677893785) (lf 106113677893785)) (node (lf 66524279021593) (lf 139653681234026) (lf 66524279021593) (lf 66524279021593)) (lf 8781650092566125297862) (lf 139104127639757))) (node (node (node (lf 368669) (lf 68726792364093) (lf 368669) (lf 368669)) (node (lf 97318121824421) (lf 11274616839) (lf 97318121824421) (lf 97318121824421)) (lf 139101174472861) (lf 68725718605909)) (node (node (lf 117110136283283) (lf 3277077) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 105563317338136) (lf 7449468967) (lf 7449468967)) (lf 106115557171377) (lf 15369789635)) (node (node (lf 4093878299) (lf 3195205) (lf 4093878299) (lf 4093878299)) (node (lf 846777897163571348) (lf 119859653066816) (lf 846777897163571348) (lf 846777897163571348)) (lf 113813212455107) (lf 128108608659625)) (node (node (lf 15235063971) (lf 3375481) (lf 15235063971) (lf 15235063971)) (lf 136901614280873) (lf 14295916739) (lf 69826438291535))) (node (node (node (lf 647199) (lf 1720445434923302974) (lf 647199) (lf 647199)) (node (lf 58827831894059) (lf 14630469639) (lf 58827831894059) (lf 58827831894059)) (lf 69823350956079) (lf 14832804045)) (node (node (lf 87421443301523) (lf 3162407) (lf 87421443301523) (lf 87421443301523)) (node (lf 11215841098488869093392) (lf 116559507521576) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 13356277955) (lf 13134568224772871192612)) (node (node (lf 14832607389) (lf 3473751) (lf 14832607389) (lf 14832607389)) (node (lf 135802102669479) (lf 14227783764) (lf 135802102669479) (lf 135802102669479)) (lf 7315497035) (lf 61030076604459)) (node (node (lf 99517145063587) (lf 3408255) (lf 99517145063587) (lf 99517145063587)) (lf 11584834534455804051498) (lf 120960574963908) (lf 140203773485231))))) (node (node (node (node (node (lf 286727) (lf 16040960209) (lf 286727) (lf 286727)) (node (lf 99517413531813) (lf 3178881) (lf 99517413531813) (lf 99517413531813)) (lf 105016045559979) (lf 6376054807)) (node (node (lf 1433735) (lf 140204243271902) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 15436144742) (lf 102816082665643) (lf 102816082665643)) (lf 69823216705583) (lf 139103053717709)) (node (node (lf 819738705199775878) (lf 3408169) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11879702697) (lf 128654135607336) (lf 11879702697) (lf 11879702697)) (lf 14161600707) (lf 125909316706469)) (node (node (lf 4228128799) (lf 3391835) (lf 4228128799) (lf 4228128799)) (node (lf 135801968320663) (lf 136353669906516) (lf 135801968320663) (lf 135801968320663)) (lf 13758980293) (lf 131407546245291))) (node (node (node (lf 73733) (lf 679987) (lf 73733) (lf 73733)) (node (lf 56628540203047) (lf 12482723845) (lf 56628540203047) (lf 56628540203047)) (lf 68723839311931) (lf 1549285556453179416)) (node (node (lf 1543675923) (lf 3293443) (lf 1543675923) (lf 1543675923)) (node (lf 7315234859) (lf 12215001142) (lf 7315234859) (lf 7315234859)) (lf 140200551866551) (lf 17114587295)) (node (node (lf 828750302635278484) (lf 3506485) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3959840787) (lf 139650057355316) (lf 3959840787) (lf 3959840787)) (lf 125908377247941) (lf 13208364209916567371814)) (node (node (lf 14966579351) (lf 3539301) (lf 14966579351) (lf 14966579351)) (node (lf 66524279136297) (lf 126459138850916) (lf 66524279136297) (lf 66524279136297)) (lf 7449862223) (lf 68726792429645))) (node (node (node (lf 1630343) (lf 2039929) (lf 1630343) (lf 1630343)) (node (lf 8486322021408760414342) (lf 15704342533) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 106115557187757) (lf 121510733439131)) (node (node (lf 29138736029715) (lf 3162383) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906349229) (lf 15704342545) (lf 15906349229) (lf 15906349229)) (lf 96718788228421268288241712) (lf 7181475939)) (node (node (lf 120407060603027) (lf 3277117) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608782356) (lf 12482953274) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 40136939708425) (lf 57731273498665)) (node (node (lf 1335331) (lf 3285391) (lf 1335331) (lf 1335331)) (lf 136901614297269) (lf 1728595) (lf 16980484301))) (node (node (node (lf 1417349) (lf 16980476124) (lf 1417349) (lf 1417349)) (node (lf 128104447402121) (lf 12214919222) (lf 128104447402121) (lf 128104447402121)) (lf 9298023808194401697948) (lf 12839352759550854397980)) (node (node (lf 6641530511650192507012) (lf 3244315) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 125354526933016) (lf 16040468655) (lf 16040468655)) (lf 869299194305118384) (lf 15772442819)) (node (node (lf 6241361941) (lf 3457353) (lf 6241361941) (lf 6241361941)) (node (lf 31339772796951) (lf 138551351017536) (lf 31339772796951) (lf 31339772796951)) (lf 129207314784459) (lf 15638241449)) (node (node (lf 1351717) (lf 3539321) (lf 1351717) (lf 1351717)) (lf 136901614182553) (lf 51132995625029) (lf 16040943823)))) (node (node (node (node (lf 9518817198302440767492) (lf 15906709713) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6641602578041397330052) (lf 1106053) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 103916399583387) (lf 47834326425623)) (node (node (lf 1695919) (lf 1148553160883421374) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 16644104312) (lf 129205167038635) (lf 129205167038635)) (lf 96111964126363120197550110) (lf 52232909938767)) (node (node (lf 18143619768341) (lf 3162411) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953460909) (lf 100067638165556) (lf 12953460909) (lf 12953460909)) (lf 8338874188302428700867) (lf 1062977070778040516)) (node (node (lf 6375596059) (lf 3277149) (lf 6375596059) (lf 6375596059)) (node (lf 9076626847213796245654) (lf 15301640278) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14832771277) (lf 129207851638955))) (node (node (node (lf 1122437) (lf 2023603) (lf 1122437) (lf 1122437)) (node (lf 96218610196643) (lf 589829) (lf 96218610196643) (lf 96218610196643)) (lf 68723570860077) (lf 52233044189211)) (node (node (lf 1812127763) (lf 3482023) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 589841) (lf 4094009381) (lf 4094009381)) (lf 140200551833759) (lf 14967087313)) (node (node (lf 1269787) (lf 3424567) (lf 1269787) (lf 1269787)) (node (lf 12148170899) (lf 116560447045686) (lf 12148170899) (lf 12148170899)) (lf 8412670172895966150788) (lf 135805726957799)) (node (node (lf 35736342749209) (lf 3457383) (lf 35736342749209) (lf 35736342749209)) (node (lf 66524816023605) (lf 139653278580836) (lf 66524816023605) (lf 66524816023605)) (lf 16040730831) (lf 15906726117))) (node (node (node (lf 684626317392527492) (lf 136905708339384) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26940786663461) (lf 16912449541) (lf 26940786663461) (lf 26940786663461)) (lf 103916399665309) (lf 999920078253867210)) (node (node (lf 46732801187861) (lf 3293455) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 16912621692) (lf 3288719399) (lf 3288719399)) (lf 96718788228420168508112928) (lf 6913024067)) (node (node (lf 120409073901723) (lf 3375425) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916265447603) (lf 128655343566906) (lf 103916265447603) (lf 103916265447603)) (lf 58829979623499) (lf 66527500738633)) (node (node (lf 2886000675) (lf 3359091) (lf 2886000675) (lf 2886000675)) (lf 101717107875993) (lf 5704933395) (lf 9298226494919463764140))) (node (node (node (lf 1679533) (lf 139104060407996) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123428) (lf 12886007872) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1564735) (lf 16980353243)) (node (node (lf 30238247673875) (lf 3277089) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226791) (lf 138548666662936) (lf 12819226791) (lf 12819226791)) (lf 869298094524989600) (lf 59930430972003)) (node (node (lf 12684861595) (lf 3342667) (lf 12684861595) (lf 12684861595)) (node (lf 11437260579666835947558) (lf 14630469704) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 129207314768067) (lf 1925227)) (node (node (lf 29140078370853) (lf 3391869) (lf 29140078370853) (lf 29140078370853)) (lf 9150418326558640242840) (lf 6241820693) (lf 16040911023)))) (node (node (node (node (lf 1204359) (lf 130857723298000) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855876) (lf 10200743941) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 102816351084699) (lf 5839167513)) (node (node (lf 270353) (lf 70926889590849) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 17046757502) (lf 129205167022243) (lf 129205167022243)) (lf 140200686117051) (lf 69825364451359)) (node (node (lf 2214797333) (lf 3178801) (lf 2214797333) (lf 2214797333)) (node (lf 3691421747) (lf 116560312827956) (lf 3691421747) (lf 3691421747)) (lf 55530505183301) (lf 1062977070777794724)) (node (node (lf 10805829787) (lf 3342687) (lf 10805829787) (lf 10805829787)) (node (lf 35737953558581) (lf 16912449622) (lf 35737953558581) (lf 35737953558581)) (lf 15906611405) (lf 1062978719843958954))) (node (node (node (lf 1105927) (lf 135255098540210) (lf 1105927) (lf 1105927)) (node (lf 127005338443943) (lf 704517) (lf 127005338443943) (lf 127005338443943)) (lf 68723839311925) (lf 12765570287955625001034)) (node (node (lf 10134659219) (lf 3178761) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 704529) (lf 11611234469) (lf 11611234469)) (lf 9371810785588751483038) (lf 14899970256)) (node (node (lf 50031738740763) (lf 3211577) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550824099) (lf 126456051843126) (lf 12550824099) (lf 12550824099)) (lf 56630151028807) (lf 9076870068535266394278)) (node (node (lf 106113677910169) (lf 3359083) (lf 106113677910169) (lf 106113677910169)) (node (lf 35737953443865) (lf 139653412798566) (lf 35737953443865) (lf 35737953443865)) (lf 14966972615) (lf 139104127639781))) (node (node (node (lf 630801) (lf 2072701) (lf 630801) (lf 630801)) (node (lf 89464347826474012186542088) (lf 1105937) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115557138605) (lf 999919527894007962)) (node (node (lf 117108257235091) (lf 3178773) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 98966247473176) (lf 4228243499) (lf 4228243499)) (lf 106115691389105) (lf 106993846205060452603936802)) (node (node (lf 1286173) (lf 3547567) (lf 1286173) (lf 1286173)) (node (lf 101716973625493) (lf 12885491776) (lf 101716973625493) (lf 101716973625493)) (lf 12175256455500821782594) (lf 13282196222757367775272)) (node (node (lf 87650737709102135901454371) (lf 3506547) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115288703129) (lf 6107586627) (lf 61030076833839))) (node (node (node (lf 647185) (lf 69826438225983) (lf 647185) (lf 647185)) (node (lf 8560118009301034107016) (lf 14228185172) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738356211759) (lf 121510733455517)) (node (node (lf 47832446984211) (lf 3178789) (lf 47832446984211) (lf 47832446984211)) (node (lf 1450033) (lf 102265856147496) (lf 1450033) (lf 1450033)) (lf 5033746499) (lf 13134568226422340206660)) (node (node (lf 14832378013) (lf 3359063) (lf 14832378013) (lf 14832378013)) (node (lf 11437260579116744491030) (lf 16643981384) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1679437) (lf 59930565173323)) (node (node (lf 88253503491431971867082756) (lf 3539325) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 34638710399019) (lf 121510330785941) (lf 131407411994831)))) (node (node (node (node (lf 1597587) (lf 130857454665904) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 12080021509) (lf 30239724216359) (lf 30239724216359)) (lf 846779546229620890) (lf 8120868937)) (node (node (lf 1319057) (lf 3195139) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 11275477032) (lf 1417261) (lf 1417261)) (lf 140200686117039) (lf 14967070927)) (node (node (lf 101715631349911) (lf 3375413) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959873587) (lf 126455917625396) (lf 3959873587) (lf 3959873587)) (lf 97926681079912863791333380) (lf 61029942616103)) (node (node (lf 10671579287) (lf 3391845) (lf 10671579287) (lf 10671579287)) (node (lf 35737953558569) (lf 128657491050586) (lf 35737953558569) (lf 35737953558569)) (lf 6375989323) (lf 59930565189709))) (node (node (node (lf 581639) (lf 17114783975) (lf 581639) (lf 581639)) (node (lf 127005875298467) (lf 15301640197) (lf 127005875298467) (lf 127005875298467)) (lf 68723570810909) (lf 12765570287405265141786)) (node (node (lf 14161207443) (lf 3244301) (lf 14161207443) (lf 14161207443)) (node (lf 12685025453) (lf 15301640209) (lf 12685025453) (lf 12685025453)) (lf 35738356260913) (lf 14899871904)) (node (node (lf 87421711769747) (lf 3506491) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538661834789) (lf 139650191573046) (lf 33538661834789) (lf 33538661834789)) (lf 127007486173379) (lf 9076870067985174806694)) (node (node (lf 10805813401) (lf 3178861) (lf 10805813401) (lf 10805813401)) (node (lf 94300641436780481776779288) (lf 138555109113976) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 1712209) (lf 139104127639725))) (node (node (node (lf 630813) (lf 1711438235534458972) (lf 630813) (lf 630813)) (node (lf 101716168335525) (lf 11275395112) (lf 101716168335525) (lf 101716168335525)) (lf 139100905971885) (lf 68725718605901)) (node (node (lf 99516339658901) (lf 3227927) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449600047) (lf 10201137176) (lf 7449600047) (lf 7449600047)) (lf 106115557171361) (lf 15369789603)) (node (node (lf 6241361947) (lf 3227973) (lf 6241361947) (lf 6241361947)) (node (lf 828761849185206420) (lf 125357211287616) (lf 828761849185206420) (lf 828761849185206420)) (lf 120410416455883) (lf 16712016103)) (node (node (lf 11476983971) (lf 3408249) (lf 11476983971) (lf 11476983971)) (lf 136901614280857) (lf 14295916691) (lf 69826438291503))) (node (node (node (lf 9961593105864873607174) (lf 1720444884026638398) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831861283) (lf 14630838362) (lf 58827831861283) (lf 58827831861283)) (lf 69823350956063) (lf 16980353237)) (node (node (lf 100615582834835) (lf 3211559) (lf 100615582834835) (lf 100615582834835)) (node (lf 11215908654132681342992) (lf 11274993704) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 13624713411) (lf 13134568226422339960868)) (node (node (lf 8117414157133615939732) (lf 3490135) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 135802102669463) (lf 119860995244116) (lf 135802102669463) (lf 135802102669463)) (lf 6241755205) (lf 13355938164705535475786)) (node (node (lf 125905424130211) (lf 3441023) (lf 125905424130211) (lf 125905424130211)) (lf 11584834534455804051482) (lf 120960574963860) (lf 140203773452495))))) (node (node (node (node (node (lf 286739) (lf 16040927441) (lf 286739) (lf 286739)) (node (lf 125905692598437) (lf 3244417) (lf 125905692598437) (lf 125905692598437)) (lf 105016045559963) (lf 5839052823)) (node (node (lf 1695879) (lf 140204243271870) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 15704342535) (lf 129204361732267) (lf 129204361732267)) (lf 69823216705567) (lf 139103053717661)) (node (node (lf 819742003801809030) (lf 3424553) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12953460911) (lf 136350717116456) (lf 12953460911) (lf 12953460911)) (lf 15235342531) (lf 130307766132933)) (node (node (lf 6375612447) (lf 3440987) (lf 6375612447) (lf 6375612447)) (node (lf 7010591510958326464662) (lf 138552693194836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14832738507) (lf 130307900137643))) (node (node (node (lf 172037) (lf 203416228479026) (lf 172037) (lf 172037)) (node (lf 88858040197222780681601030) (lf 12483338298) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 33539064504365) (lf 1794139)) (node (node (lf 1812111379) (lf 3350935) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 12482723857) (lf 3288703013) (lf 3288703013)) (lf 140200551866543) (lf 140202699612367)) (node (node (lf 828746454143238280) (lf 3522869) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12282405043) (lf 102266795671606) (lf 12282405043) (lf 12282405043)) (lf 954875284410613892) (lf 13208337187768711561254)) (node (node (lf 14966841503) (lf 3359079) (lf 14966841503) (lf 14966841503)) (node (lf 66524279136281) (lf 128658162139236) (lf 66524279136281) (lf 66524279136281)) (lf 14027448523) (lf 68726792429613))) (node (node (node (lf 1122313) (lf 1693423836756508728) (lf 1122313) (lf 1122313)) (node (lf 8486322024707362447494) (lf 15704563818) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115557187741) (lf 121510733373595)) (node (node (lf 46732801122323) (lf 3211535) (lf 46732801122323) (lf 46732801122323)) (node (lf 8707709976289488486564) (lf 16643981329) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 96718788228421268288241696) (lf 6778806339)) (node (node (lf 120409073885339) (lf 3309885) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363446580124630417428) (lf 119859250413626) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 4899512329) (lf 66527500755017)) (node (node (lf 2617548835) (lf 3309935) (lf 2617548835) (lf 2617548835)) (lf 106115288719529) (lf 5839167571) (lf 16980484269))) (node (node (node (lf 1679493) (lf 16980476092) (lf 1679493) (lf 1679493)) (node (lf 101716705222821) (lf 12482723847) (lf 101716705222821) (lf 101716705222821)) (lf 9298023808194401632412) (lf 12839492372788570325020)) (node (node (lf 7822122132367603810436) (lf 3277083) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 126454038577176) (lf 11745452199) (lf 11745452199)) (lf 869299194305118368) (lf 15772442787)) (node (node (lf 6241624093) (lf 3162443) (lf 6241624093) (lf 6241624093)) (node (lf 31339772698647) (lf 139650862661696) (lf 31339772698647) (lf 31339772698647)) (lf 120410416439491) (lf 136904835899561)) (node (node (lf 29139809902627) (lf 3187075) (lf 29139809902627) (lf 29139809902627)) (lf 7084382990303170461848) (lf 51132995624981) (lf 16040943791)))) (node (node (node (node (lf 1204357) (lf 15906709681) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 1187845) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 105015911276715) (lf 12617996332616565440534)) (node (node (lf 927837191354318982) (lf 70927023841401) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 16912449543) (lf 102816082649251) (lf 102816082649251)) (lf 106115691405495) (lf 69825364451415)) (node (node (lf 13745439023113) (lf 3195179) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953460905) (lf 102266661453876) (lf 12953460905) (lf 12953460905)) (lf 1613893) (lf 1062977070778040484)) (node (node (lf 4228112407) (lf 3342685) (lf 4228112407) (lf 4228112407)) (node (lf 9076653869361651826838) (lf 15435874390) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15906513101) (lf 1071986469458690250))) (node (node (node (lf 1220741) (lf 1859795) (lf 1220741) (lf 1220741)) (node (lf 100616656707747) (lf 1089608) (lf 100616656707747) (lf 100616656707747)) (lf 68723570860061) (lf 51133398278171)) (node (node (lf 5570224147) (lf 3514795) (lf 5570224147) (lf 5570224147)) (node (lf 7315234853) (lf 1187912) (lf 7315234853) (lf 7315234853)) (lf 7084410014100092207262) (lf 14967087265)) (node (node (lf 32437673631771) (lf 3473719) (lf 32437673631771) (lf 32437673631771)) (node (lf 12550856883) (lf 12214517814) (lf 12550856883) (lf 12550856883)) (lf 1026937276964839556) (lf 135805324288167)) (node (node (lf 35736342732825) (lf 3506535) (lf 35736342732825) (lf 35736342732825)) (node (lf 31339638497305) (lf 128658296356966) (lf 31339638497305) (lf 31339638497305)) (lf 13893198023) (lf 16980484331))) (node (node (node (lf 756683911430455428) (lf 16712122552) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 57727649128485) (lf 16912523388) (lf 57727649128485) (lf 57727649128485)) (lf 139100906021045) (lf 999920078253867162)) (node (node (lf 83417800140907063963435012) (lf 3326223) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 17046683665) (lf 4228259887) (lf 4228259887)) (lf 106115691421881) (lf 6913024035)) (node (node (lf 120409073868947) (lf 3408193) (lf 120409073868947) (lf 120409073868947)) (node (lf 99517816152213) (lf 136351925076026) (lf 99517816152213) (lf 99517816152213)) (lf 50033081278531) (lf 66527500738601)) (node (node (lf 3422871587) (lf 3391859) (lf 3422871587) (lf 3422871587)) (lf 136901614297257) (lf 6107619411) (lf 1957999))) (node (node (node (lf 918828892453732484) (lf 2089087) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560081976655523119240) (lf 589831) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356244535) (lf 14832853149)) (node (node (lf 47830433718291) (lf 3293473) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452263) (lf 139648178307096) (lf 16040452263) (lf 16040452263)) (lf 1597507) (lf 57731139264549)) (node (node (lf 14832345243) (lf 3391829) (lf 14832345243) (lf 14832345243)) (node (lf 11437260579666835947542) (lf 15301640264) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 981897982156300482) (lf 61030211084387)) (node (node (lf 55528357437477) (lf 3416479) (lf 55528357437477) (lf 55528357437477)) (lf 9150449853405433495704) (lf 51132995510293) (lf 17114718415)))) (node (node (node (node (lf 1335431) (lf 130857723297968) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 10201636888) (lf 1368103) (lf 1368103)) (lf 855787295844221098) (lf 8120885321)) (node (node (lf 401425) (lf 1729453183866961984) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 10200743953) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691372719) (lf 69825364418639)) (node (node (lf 3825410069) (lf 3211569) (lf 3825410069) (lf 3825410069)) (node (lf 3959857203) (lf 12080300084) (lf 3959857203) (lf 3959857203)) (lf 55531042054213) (lf 1892455)) (node (node (lf 10805829783) (lf 3514795) (lf 10805829783) (lf 10805829783)) (node (lf 31339772813353) (lf 17046683734) (lf 31339772813353) (lf 31339772813353)) (lf 8707854109071898132676) (lf 1071985919098699946))) (node (node (node (lf 73735) (lf 17114800375) (lf 73735) (lf 73735)) (node (lf 127005875314855) (lf 1089622) (lf 127005875314855) (lf 127005875314855)) (lf 68723839311917) (lf 12765570287955625000986)) (node (node (lf 10403094675) (lf 3211529) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 1187926) (lf 12684992683) (lf 12684992683)) (lf 9371810785588483047582) (lf 122060556337312)) (node (node (lf 50031738707987) (lf 3359035) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550824083) (lf 128655075131446) (lf 12550824083) (lf 12550824083)) (lf 56630687899719) (lf 8781695141208057757862)) (node (node (lf 10805829785) (lf 3391851) (lf 10805829785) (lf 10805829785)) (node (lf 66524816023593) (lf 136355146301546) (lf 66524816023593) (lf 66524816023593)) (lf 16040714439) (lf 130307900350669))) (node (node (node (lf 368645) (lf 70926889492573) (lf 368645) (lf 368645)) (node (lf 89464347826477860678582280) (lf 10200743943) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115557138589) (lf 1810525)) (node (node (lf 99516339626131) (lf 3195157) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 100065759117336) (lf 7449468971) (lf 7449468971)) (lf 106115691389089) (lf 15504023779)) (node (node (lf 2214830107) (lf 3391811) (lf 2214830107) (lf 2214830107)) (node (lf 103915996881045) (lf 116561118134336) (lf 103915996881045) (lf 103915996881045)) (lf 12175328513094859710530) (lf 15638257893)) (node (node (lf 11208532131) (lf 3539315) (lf 11208532131) (lf 11208532131)) (lf 136902151184565) (lf 6107586579) (lf 69826438324303))) (node (node (node (lf 253959) (lf 1720445434923434078) (lf 253959) (lf 253959)) (node (lf 1400875) (lf 704519) (lf 1400875) (lf 1400875)) (lf 35738356211743) (lf 139103053766861)) (node (node (lf 47832447049751) (lf 3227941) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737416622121) (lf 105564391079976) (lf 35737416622121) (lf 35737416622121)) (lf 6644392003) (lf 13134568226422340206628)) (node (node (lf 12684861589) (lf 3408215) (lf 12684861589) (lf 12684861589)) (node (lf 135802505339063) (lf 16912449608) (lf 135802505339063) (lf 135802505339063)) (lf 5167996997) (lf 59930565173291)) (node (node (lf 88255274378863047984037892) (lf 3359103) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 34638710399003) (lf 117112149942421) (lf 131407411994799)))) (node (node (node (node (lf 1597603) (lf 129757943038128) (lf 1597603) (lf 1597603)) (node (lf 56628003282983) (lf 12080685108) (lf 56628003282983) (lf 56628003282983)) (lf 855786745484361882) (lf 5704851481)) (node (node (lf 1450129) (lf 3219847) (lf 1450129) (lf 1450129)) (node (lf 3288703019) (lf 12080021521) (lf 3288703019) (lf 3288703019)) (lf 140200686117023) (lf 17114587355)) (node (node (lf 88520954912905) (lf 3391797) (lf 88520954912905) (lf 88520954912905)) (node (lf 3691405347) (lf 128654940913716) (lf 3691405347) (lf 3691405347)) (lf 117111747289283) (lf 61029808365607)) (node (node (lf 12819095707) (lf 3424613) (lf 12819095707) (lf 12819095707)) (node (lf 35737953558553) (lf 136354072559706) (lf 35737953558553) (lf 35737953558553)) (lf 7449731147) (lf 59930565189677))) (node (node (node (lf 1122439) (lf 17114783927) (lf 1122439) (lf 1122439)) (node (lf 127005875364007) (lf 15301910628) (lf 127005875364007) (lf 127005875364007)) (lf 95507501207548606221221916) (lf 122610379350227)) (node (node (lf 12013756563) (lf 3260685) (lf 12013756563) (lf 12013756563)) (node (lf 15906250925) (lf 15302008932) (lf 15906250925) (lf 15906250925)) (lf 70922862583865) (lf 14765654176)) (node (node (lf 102815008792731) (lf 3522875) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661834773) (lf 105565599039546) (lf 33538661834773) (lf 33538661834773)) (lf 113263053914246) (lf 1908841)) (node (node (lf 12953329821) (lf 3195245) (lf 12953329821) (lf 12953329821)) (node (lf 106115288719541) (lf 139654620758136) (lf 106115288719541) (lf 106115288719541)) (lf 14027448525) (lf 16980484325))) (node (node (node (lf 630829) (lf 1711438235534458940) (lf 630829) (lf 630829)) (node (lf 128104447402149) (lf 12080021511) (lf 128104447402149) (lf 128104447402149)) (lf 139100905971869) (lf 68725718605853)) (node (node (lf 117108525703317) (lf 3424537) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 116558433779736) (lf 11879702699) (lf 11879702699)) (lf 106115557105825) (lf 15772475619)) (node (node (lf 2214830101) (lf 3342661) (lf 2214830101) (lf 2214830101)) (node (lf 846776247694688404) (lf 126456722931776) (lf 846776247694688404) (lf 846776247694688404)) (lf 129206509478091) (lf 15638257833)) (node (node (lf 12013854883) (lf 3424633) (lf 12013854883) (lf 12013854883)) (lf 106115288604825) (lf 14698569923) (lf 13503516619794991923246))) (node (node (node (lf 1302673) (lf 140204310388927) (lf 1302673) (lf 1302673)) (node (lf 10994520702001000833058) (lf 15301640199) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 34638576148527) (lf 14832803997)) (node (node (lf 100615985504407) (lf 3227943) (lf 100615985504407) (lf 100615985504407)) (node (lf 106114751783085) (lf 119858042454056) (lf 106114751783085) (lf 106114751783085)) (lf 14161584323) (lf 130307766132963)) (node (node (lf 1302559) (lf 3539287) (lf 1302559) (lf 1302559)) (node (lf 105015642742935) (lf 125358553464916) (lf 105015642742935) (lf 105015642742935)) (lf 7315497029) (lf 13355938164705535475754)) (node (node (lf 99517413499043) (lf 3473791) (lf 99517413499043) (lf 99517413499043)) (lf 11584834534455803985946) (lf 117112082825364) (lf 140203773452463))))) (node (node (node (node (node (lf 548883) (lf 16040927409) (lf 548883) (lf 548883)) (node (lf 125906229469349) (lf 1105925) (lf 125906229469349) (lf 125906229469349)) (lf 103916399648939) (lf 52232641470535)) (node (node (lf 1433759) (lf 140204243140798) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 15704580202) (lf 102815948431523) (lf 102815948431523)) (lf 69823216672815) (lf 9298154428528259072156)) (node (node (lf 819742003734659206) (lf 3457321) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106114751766697) (lf 138549740404776) (lf 106114751766697) (lf 106114751766697)) (lf 14161633475) (lf 130307766132901)) (node (node (lf 2080595991) (lf 3490139) (lf 2080595991) (lf 2080595991)) (node (lf 9076653869361651925158) (lf 139652204838996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15906480331) (lf 131407411962027))) (node (node (node (lf 303109) (lf 2023651) (lf 303109) (lf 303109)) (node (lf 88859811084653856798556166) (lf 12885426181) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 33539064504349) (lf 52233044189267)) (node (node (lf 3422724115) (lf 3416479) (lf 3422724115) (lf 3422724115)) (node (lf 4094042157) (lf 12885426193) (lf 4094042157) (lf 4094042157)) (lf 140200551866527) (lf 140202699612319)) (node (node (lf 828750302635278472) (lf 3359031) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12550840499) (lf 105565330604086) (lf 12550840499) (lf 12550840499)) (lf 1026932878448541828) (lf 13208364209916567142438)) (node (node (lf 8191210140627843104918) (lf 3408231) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35737953542185) (lf 136354743648356) (lf 35737953542185) (lf 35737953542185)) (lf 14027448519) (lf 13429720636300764741676))) (node (node (node (lf 40134926082057) (lf 136905775456441) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322024707295297670) (lf 16643981317) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 139101174472891) (lf 122610245066907)) (node (node (lf 29139004497941) (lf 3244303) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 16644186232) (lf 1433647) (lf 1433647)) (lf 96718788228421268288176160) (lf 6778806307)) (node (node (lf 102815008776339) (lf 3277119) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464594523139899412) (lf 125356808634426) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 99135754491495030974873608) (lf 66527500754985)) (node (node (lf 2885984291) (lf 3342703) (lf 2885984291) (lf 2885984291)) (lf 106115288719513) (lf 6107603027) (lf 139104127590605))) (node (node (node (lf 1417373) (lf 16980345020) (lf 1417373) (lf 1417373)) (node (lf 128105521160357) (lf 12483354682) (lf 128105521160357) (lf 128105521160357)) (lf 9298010295745849426076) (lf 14832853205)) (node (node (lf 7822230220957683957892) (lf 3178785) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226795) (lf 128653061865496) (lf 12819226795) (lf 12819226795)) (lf 869299194305052832) (lf 8634112179769926238370)) (node (node (lf 10805813403) (lf 3195211) (lf 10805813403) (lf 10805813403)) (node (lf 34638307680295) (lf 14227767368) (lf 34638307680295) (lf 34638307680295)) (lf 129206509461699) (lf 16712016041)) (node (node (lf 55528088969251) (lf 3219847) (lf 55528088969251) (lf 55528088969251)) (lf 9150449853405433594024) (lf 46734814781461) (lf 17114718439)))) (node (node (node (node (lf 1335429) (lf 15906513073) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 1089553) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 105015911276699) (lf 5839167561)) (node (node (lf 1187857) (lf 70927023841345) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 16912539772) (lf 129204361715875) (lf 129204361715875)) (lf 106115691405487) (lf 52232909938719)) (node (node (lf 1677910037) (lf 3244331) (lf 1677910037) (lf 1677910037)) (node (lf 7084346957107568115856) (lf 105565196386356) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 55530236715075) (lf 1044961022799544484)) (node (node (lf 6375596055) (lf 3277151) (lf 6375596055) (lf 6375596055)) (node (lf 9076653868811560468630) (lf 15704342614) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14832738501) (lf 1071986469458690218))) (node (node (node (lf 1351813) (lf 1859763) (lf 1351813) (lf 1351813)) (node (lf 127004935774371) (lf 14227767301) (lf 127004935774371) (lf 127004935774371)) (lf 35738221977645) (lf 52232909905995)) (node (node (lf 5570256915) (lf 3547567) (lf 5570256915) (lf 5570256915)) (node (lf 7315365933) (lf 14227767313) (lf 7315365933) (lf 7315365933)) (lf 9371810785588751548590) (lf 14966988961)) (node (node (lf 32437539397651) (lf 3522871) (lf 32437539397651) (lf 32437539397651)) (node (lf 12282388643) (lf 119858981978166) (lf 12282388643) (lf 12282388643)) (lf 1630279) (lf 131407143297191)) (node (node (lf 10625473221738958618640) (lf 3539303) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 66524279119913) (lf 136354877866086) (lf 66524279119913) (lf 66524279119913)) (lf 14966972619) (lf 15906726093))) (node (node (node (lf 237585) (lf 136905708339384) (lf 237585) (lf 237585)) (node (lf 89462576903014139050622984) (lf 17046683653) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 139100906021037) (lf 999920078253801626)) (node (node (lf 83418980732527781374738436) (lf 3490067) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 17046839422) (lf 7449485359) (lf 7449485359)) (lf 106115691421873) (lf 7181459523)) (node (node (lf 837756402579759250) (lf 3440961) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916265447589) (lf 138550948364346) (lf 103916265447589) (lf 103916265447589)) (lf 58829979639883) (lf 57731139051561)) (node (node (lf 3422904355) (lf 3424627) (lf 3422904355) (lf 3422904355)) (lf 136901614297241) (lf 5839151171) (lf 69826438324327))) (node (node (node (lf 253969) (lf 70927023726687) (lf 253969) (lf 253969)) (node (lf 8560118005452542083208) (lf 1105992) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738356244511) (lf 121510733455565)) (node (node (lf 30238650343447) (lf 3359011) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040583343) (lf 98967321215016) (lf 16040583343) (lf 16040583343)) (lf 5033730115) (lf 59930162520101)) (node (node (lf 10805813397) (lf 3424597) (lf 10805813397) (lf 10805813397)) (node (lf 11437233557518980268054) (lf 15435874376) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 1053955576194228418) (lf 61030211084363)) (node (node (lf 55528894308389) (lf 3441021) (lf 55528894308389) (lf 55528894308389)) (lf 9150449853405299277976) (lf 12544200348022960848916) (lf 17114718383)))) (node (node (node (node (lf 1597575) (lf 1071986469257216176) (lf 1597575) (lf 1597575)) (node (lf 30239321546787) (lf 11274616837) (lf 30239321546787) (lf 30239321546787)) (lf 855787295844221082) (lf 5839069209)) (node (node (lf 663569) (lf 3162371) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 10201735192) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691372703) (lf 69825364418591)) (node (node (lf 84626873552489231146975240) (lf 3260721) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3557187619) (lf 119858847760436) (lf 3557187619) (lf 3557187619)) (lf 55531042086981) (lf 61029942616163)) (node (node (lf 12819112095) (lf 3260771) (lf 12819112095) (lf 12819112095)) (node (lf 31339772813337) (lf 125358956118106) (lf 31339772813337) (lf 31339772813337)) (lf 1695823) (lf 1941613))) (node (node (node (lf 188423) (lf 16712130791) (lf 188423) (lf 188423)) (node (lf 100617059360931) (lf 14630469637) (lf 100617059360931) (lf 100617059360931)) (lf 68723839311901) (lf 12765570287955624935450)) (node (node (lf 14161191059) (lf 3178765) (lf 14161191059) (lf 14161191059)) (node (lf 15906218155) (lf 14630469649) (lf 15906218155) (lf 15906218155)) (lf 9371806279240076607646) (lf 14899970208)) (node (node (lf 10404224882845128286226) (lf 3391803) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 6863008549520194945170) (lf 136351656640566) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 56630687883331) (lf 9076843046387410583718)) (node (node (lf 12953329823) (lf 3441003) (lf 12953329823) (lf 12953329823)) (node (lf 66524816023577) (lf 138554169589866) (lf 66524816023577) (lf 66524816023577)) (lf 16040845519) (lf 130307900350637))) (node (node (node (lf 630789) (lf 70926889492541) (lf 630789) (lf 630789)) (node (lf 89464347826477860678565896) (lf 10201653272) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 139101174472877) (lf 51133398294605)) (node (node (lf 117108525670547) (lf 3227925) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243495) (lf 102264782405656) (lf 4228243495) (lf 4228243495)) (lf 106115691323553) (lf 15772459235)) (node (node (lf 1946378261) (lf 3457347) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163571364) (lf 12885606464) (lf 846777897163571364) (lf 846777897163571364)) (lf 12175328519692063703115) (lf 136904835916005)) (node (node (lf 11476967587) (lf 3252619) (lf 11476967587) (lf 11476967587)) (lf 101716973658265) (lf 14698586323) (lf 69826438324271))) (node (node (node (lf 385055) (lf 1720445434923434046) (lf 385055) (lf 385055)) (node (lf 58827831877675) (lf 1106006) (lf 58827831877675) (lf 58827831877675)) (lf 69823350956087) (lf 139103053766813)) (node (node (lf 84023517438318590189256710) (lf 3309861) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737416605737) (lf 11274879016) (lf 35737416605737) (lf 35737416605737)) (lf 97322144410151951708749891) (lf 13134550210374361710628)) (node (node (lf 14832345237) (lf 3424599) (lf 14832345237) (lf 14832345237)) (node (lf 101717107859607) (lf 17046683720) (lf 101717107859607) (lf 101717107859607)) (lf 6241755211) (lf 61030076801067)) (node (node (lf 95119098552483) (lf 3383707) (lf 95119098552483) (lf 95119098552483)) (lf 34638576050203) (lf 121510330671253) (lf 140203773485263)))) (node (node (node (node (lf 873787397950718084) (lf 811091) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540153895) (lf 12214255621) (lf 56628540153895) (lf 56628540153895)) (lf 1548349) (lf 8120868889)) (node (node (lf 1712273) (lf 3227907) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 12080783412) (lf 3020251173) (lf 3020251173)) (lf 105015911309487) (lf 14967070879)) (node (node (lf 6789122479188201341064) (lf 3424565) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3691405331) (lf 136351522422836) (lf 3691405331) (lf 3691405331)) (lf 125907840311491) (lf 61029808136231)) (node (node (lf 14966579355) (lf 3457381) (lf 14966579355) (lf 14966579355)) (node (lf 66524816023607) (lf 138553095848026) (lf 66524816023607) (lf 66524816023607)) (lf 6375989319) (lf 68726792478797))) (node (node (node (lf 1237127) (lf 16577781943) (lf 1237127) (lf 1237127)) (node (lf 6715398561535624495238) (lf 15435874309) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 95509714830349899919622172) (lf 122610379350219)) (node (node (lf 7748434236364146507923) (lf 3293453) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992677) (lf 15435874321) (lf 12684992677) (lf 12684992677)) (lf 35738221944865) (lf 1859683)) (node (node (lf 120407194837147) (lf 3178813) (lf 120407194837147) (lf 120407194837147)) (node (lf 29140480991253) (lf 12482838586) (lf 29140480991253) (lf 29140480991253)) (lf 126457193447558) (lf 66527500755045)) (node (node (lf 12953329817) (lf 3309933) (lf 12953329817) (lf 12953329817)) (node (lf 101717107974313) (lf 139654889193596) (lf 101717107974313) (lf 101717107974313)) (lf 1712335) (lf 15906676941))) (node (node (node (lf 9887797121271134814212) (lf 1711438235534327868) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289447) (lf 12080701492) (lf 128104984289447) (lf 128104984289447)) (lf 7084401006900703232156) (lf 68725718556749)) (node (node (lf 117110136316053) (lf 3162395) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 10201251864) (lf 11879702695) (lf 11879702695)) (lf 106115288670369) (lf 15504007363)) (node (node (lf 6241394717) (lf 3408201) (lf 6241394717) (lf 6241394717)) (node (lf 846777897163456660) (lf 128655746220096) (lf 846777897163456660) (lf 846777897163456660)) (lf 120410282221763) (lf 136904835915945)) (node (node (lf 15235080355) (lf 3449251) (lf 15235080355) (lf 15235080355)) (lf 136902151184553) (lf 14698569875) (lf 16040943847))) (node (node (node (lf 1695889) (lf 140204310257855) (lf 1695889) (lf 1695889)) (node (lf 10994736874783114616866) (lf 15301927012) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 34638576148511) (lf 16980353229)) (node (node (lf 100615985488019) (lf 3309863) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702701) (lf 125355600674856) (lf 11879702701) (lf 11879702701)) (lf 15235326147) (lf 128108474425541)) (node (node (lf 2214846491) (lf 3342681) (lf 2214846491) (lf 2214846491)) (node (lf 135802505322663) (lf 126458065109076) (lf 135802505322663) (lf 135802505322663)) (lf 7315628109) (lf 13355929156955920744490)) (node (node (lf 125905692565667) (lf 3506559) (lf 125905692565667) (lf 125905692565667)) (lf 11584825526706189451290) (lf 990909030104334484) (lf 9372022478413690945710))))))
set_option maxRecDepth 524288 in
private def p2455142 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd0a6a3c07b0fba232c4c889c49a8b09dc13d86350c6604c409a85510a962fa26a1cc710de925964f2896488c713ec2c1852a88c3118c033846086ef07541bb835a9a83175c3264c919a7e31d43e18c909a7f219c4328685196d27d636086c3175e1f7c5da48b190be27a445889f517b933562e08cd49a7b08d41384c7588b231d269dc58d0b121c2a69cc7eb04721cca69bc3c5070d34d669a867f0f8e218a69acc991a6134ce0de86810d6d34c643188650d0231d2697cc210ad934b62c9806d0d021f2a695c58f0a4934a63a4874316d9349e2c7852a9a3f1fac40d4d1d9a3a1f1c3e48d1e9a4b1cf40178031145a1d243a78a41147a348e36a870e9a4334743e287c31a3f19dc036845910cd3476431886508ae19da5fec9b316de1d3c58049b38e821d0c57b46778cee2ff2317c86113d222c44d989cb0ef618bc4124d1b8932221a68cc3dd037e049a677c9e1108924964928cef1089345e17188129a2b18445174d13860e09ca4b1c9c912c5343e3f3873299930afc0364a0d88ee21da4cfc3db10992476523891d072232c439e8d0f107220dc50f8a33147e0d945068a1b072a285c3b2899f147528365198cc9141a284a688c8b113ea21ea687c391109932c61c88850990f216c625cc6d13d1267e51586c10a6a319c6818724923b291c6588a1b1992284c01380251896321c41c8837143e28fc1898345123a248445388ab1206267c428873d18ce28ec3b28a2b1a0a285a643ccc9142632c450d884d1897009c01283cf07c20f8c50f8a27142e0c4c1a2891d114e240c6258849106e20d451f8a4f043e11dc6434d0d8fc230a2625c02700461cf46254d0b991221d2684c9f71331341e23b88789a0b009c011821f0e92094a4bbc9df12ed25ce4fb8972996328cc6648a1307b62134506ca0d145e183c5154c4b9962094a506c82b141a008406f8c4b06b20afc1ad4d03934a2662680c73d0eb61d8467fca3f18ce28ea67ec07b091623244e1894699f7209c67cc2070ec61c324a0c9e7128133de3e2845b10c933d629a872099e71b5c4194cf1840e1d8c36b87ab0e1931f61e88c7c99df22bc4f14ced864e11041ab499387a20c3427048cd9326229603d88a5119933ae41c884c99d310a41fd4ce7905e1e3a672c7d910e9338e189834499c30f0c4274cc9999228ca66fc44d10d133763df806c921322bc484490593be241266dcc6d13313366668885e99af246c1a24c678052009c6334cd58f7e2072669c7bd10c932de3e18cb699a32f5448f4ccf8d821c82666c6c10e4932a62468ca8999708d43994cc98c2e28aa663c99b120533163fd888299870bac0464cc18ec2212265fc3c3109932f665c894c927f24fc21f4cbb87aa213265cc9ed1239266e4f6899a996f1f140364cb597c624024eec7cf0e5122a645489dc91bf279446f4cad8d1232b2659c8790b4621da462c07b02722314470c9e711c132c610f875b147d32be6378878995b22c44fa887899570c342744ca9865a0e22653c7ed194b16fc40c4ca38a4601b2650c42310bd327e4908253120f22ac4834c9d904a246c4fb89ca993714742fc4c998f9201b264bc75f192b0f7c4254c938fce2212648c68310c5323e42f8c8d93b627ae4f689ea991721ec644cc6d1235321e013802506260d141b58c8597c6246a641c49317bd320645389a698ff0c941de838898fb0c342754c798bae31e263dc42107f131e6333864c98ef22bc4924c7588ae01b24b8c9db13da24741a248ad915a25c24b6c9ed12d931ce1ec884e98e330244904c6f93b231b64fb89f498d726944ec4c698a661c82633c6c10ded23f64eb88fc98cb0f244254935916224d2631c027004a0d12630c3c91099317e3d9886498bb0f544254c5b8d92209260bcc17123931662e38a2e98af0c9441c83c3071531563ad884898a714e436487d10e41314618a84290681313e4468844989b0c4c1ca821f068a1c9448d89a593ee2692625c82b105217ec2fe835902f2163c0364c498a2a1bda623c6c10de9311641a884c9887114c0364c418b8e2092610c585184130fe18989f513f622c4454891b129624ac1a184c502160db261ec70f0e1a16443e0806c98771c3c38685910a4930ae2da8c2a98730a4c3ca4c37906e20ca61ac88d10ed30ce36187990ef530c63618799184e1dec617c9e9185b27dc4d94c2b85de0232614c8351105309e219888f10b930962c382b700d9308e4fb89009843161c4314c1f906210243264c1d8db620ca60dc7ed110530664cd8c1793da276a60ac0f501e63032609c36b0e4630464968c0f939226aa606c22104462f665ec800a981705343264c099156267a603c0f106d9301610f836a9807105c41588849803229c48e834297ff226c0054bfd8cea01b25fdc4510f712fe63c787950586161c0364bf78f7221925fac7ad10d12fce3f0878e97e308540f181e097df231445cc05f113a22e25f6c89700152fae371856b0f252fa6005805f112e279445b4be786d62f964ec8be393ee249a3dcc7bb0f7201b25f0c5690d4a192a5efc3270882105a5eec48110ed2f6e219885c97b301ec44d89e711892f5e462807a97ab22a44f74bd389fe13ec3c64bd1846a1cda5e7c1f906b52f3606f85fc97970eac5934bc9964e2f1e1da8af0978b2ca430a8b2c97872f0459383ab16152f061cc839f161d) (q (ReplayFast.packedGroup 6 0x38f2722c83f1d41362641f8e449a7320fc6c44d098e86342228dc6e11a7103de01b80f685f7025417d42f9812a0be20d7c093035d033e01280ce83e7009c0f941f5804e07d2113c039044d089601c8224845300e411445198052146a024c0290a31008e0118048819b00940664d2b87aa33b2693c0311a5515060188d268a7b010c29e453f808614fa294c0430a810c3e0188528809b00f402640e3805a038a072c02d01c9039e01680e6813b027418741c181360702025c03d009530ae0218c2a820300fc0804105807e0412081c03f020509160208244847f010411f4107807e041a292c0310a49084e01782128487010412142478082091a120c041048114ae018852a8a4f00c4293452d806214b2108c02f04210836017820c841f00bc107420b805e082a72fc02d1cbd380e2c18e0288c700c423148978d821b2c366800b03ea225c4f288f29d430cb47224e9f80d611a274ec5690c953a6e3b3885098b706fc35e49cd93da273462d4e4f87be393a74cc7ad10c93a5e2db85a910353a5640a85ab10393a4e1cb8c06937327244dc4e91840a09ca64bc837192d3a3e1a0891f93be247a746c68d16f526d64f689b49d17059c2724e89906a2212743c28305e13a160cf84169d0717345bc4e818b821ae273fc7af0f6201b2461c8c300f539f67378b831cf72d9c30a8b789cf30adc14b4dad8a6a36b273bc43b10bd39d616d82d906d539ce0b18342917f017c4c888be9ce320c420b4e6f8ece0f7c4284e6d902a163440d4e6b9cce2b72734c1bd09cd399e30c8b789137226c0054ce799ce10524adc9d712b5399616682cb06d5398e14884149cc3107c20a495993ce256272fc0b502d2039a72ec1dd03b6105272dc0f115b9396615984149caf1f344454e558f9e21d2729c293082939460db814b034d393e3b3884a9c9b1d944254e4b8b9a2dea724c41d082a05ac5fc4cdd8f823372723c6f50df61b1428c4e45846a0e1a721c31b09020fea720cbdd10ee38fe2388b269c7b08ec1c744b18bae19c44338d41095f192c161816b184201b21c6c4b1010e12ba1c2c38d10560e12665c83f199538ee2448e398d2e21e26bec6e1107e35f271bc8211bbe21da71ac53d0b4e16d440b4e3385d20a5a718cc17068138be342868300d938b633f868100d938ae034806b08bd38a639f884518d61c92713cb4b08462d7a61dcc3b00621c3a712c39b1c470c6c236836a98e71d9c6394e21939a209270fc6c9182538760fd870c9c37087c6fa8720998701046614e198fde12944424e1786061fbc40d4e15805a00c42fe4e138ec21c4a708c4cd1099383e18a83131649310628a8c410de630244e84e0583de38146844e0d95160232705c83517213826326864f0a0e15ba703c6c10d862eb2663ccc704a5230e4f288c29c0b31c41a04e0389f615ba700c7211a061bca6ffc02d02ea32da6fec02d006217fa6fdc1750bf537e618a83409bef128c1c74df598220daa6f9c835109137c63cc885a92df277c4b74def8fe2220a6f6c32d106526764ef899c91bb277c46e4ddf9bbe27f26f5c1ef189937a623b8de7862637141c98de09bcb1d84427496193be25826f1c6c90f9e365a6f0c9ef12560db2497c953125d377e60787209bbb1e2c20e4ddb864a20ca6ecc7cd0f1d375e0f783449bab20ec4414dd398de21d26e8cdc310f10cde19b883298ab20dc62a4dcf9b2221d26e6c22f0e65372e64688449b9311ac1c34dc7864e33ca6e2c43310bd370e63788449b830cac4194dbf8ada1e4a6dec07d1b77027c04d86ba9b731b5410387590e1d36de23888769b0b1b0c37a4c1586da30541b548c7918e01ea617c7550e15308e06085fc9583006c0a68d78957330bc3be4ab5879213a24d5c41f10bd22ae214885e914f1d9c424407d956a01f45638615155901f603e8835109a01f441a8d8510922ad434486671572229c55183cf152e185c55648a78b9a1cf43b3875b0ec22a6c5608aad157a087c29a86c10e4a269c4d588a7115627344bc88250c1a0c4c0788a9f133e2a5a03fc82504a6308c4e5407d9b0a01fc03e86670d5135763608d5c9b6b0c9c20b4db381be04a26d8cc4b10bd36be62588749b5b1b243904dab86260d026d4c12b0c69369e19684149b4b11ac4424da38182367a6d0c0d906b90fb61f380df07d9367e28685fc9a1307bc62349279a12249a6cec7870839366e3cb86f29b3303241a24d97843e1c8a640c21f104a1c8c64089cc9b2b0dac6c9c9fb1257277c4954d9193f626a64ef89a89b1f07bc1a08c711891363636e878c9b17006400d86e69b130c9436a88329b0f07bc1a44d859562361455a4cbf907232fa6c2c60f1559360e2ef814e916f017c2a98965116d360660c86f49aff08ec39d4d7d84761cda6bdc66b10cd35e62b7865292a3280426288af915e25426bbc5351aeb1f3c3904d7386360db25eacbd5133935c61e1832506ad35be29a87249adb1f3c3914d6b8f9a1c8a6b4c5130de5359e2e788989acb03c46b1c46d06d935864498d5f8f3221726aec21f0e492ffe2e485cb17d1226e4f3889a913b22742888bfe97df2fbc03d4d5b81e20dba6acc31306d928363e78a0c9aaf10842624d5587560c5421083409aa722dc02f4d5183de31226a7c68910f535363a585150de52fb62358414913322645f64d4b8866224c42f4d498192) (ReplayFast.packedGroup 6 0x380a610c1ef0df52a6e3388867083e218c2eb8dfd062a0fc454d8b05095e3dc44fd8f6f1dce116463a8c210b2219447b385fe9ee319c42eb8dfd153612bc344887908e2348457a4f6f923e3db61a18f6b818217ea462c2d5118912be4338863095e19327b4c5af1c0512c6338886710c60b0c2eb8dfd09623d940ba806d184219447b3c0b51d793d962eb86710bf53d8e1d78f49862a3d227b0c3450bcf207c2f386f697ff07940f58bfe9ebf17242e588989ebb03245684f5b8baa227a6e8c471076a37427acc6f717ae15f445c468594522aa45af886510ce1a143dc47a98f52017c4e04f57957e2a045f74f179e2e2cba7aac1ef1b453d4e3a88b6c9b47266c65c86f71b460d120e9c9db03a627827a8c6cf1e9f174c4c041d3981e0c5436489810baa174c7a687230fa6231c44f827b03ca074a7a6c21d04322f626e9cdd310893d2e387870b0582082a556caad16a53d262128f4783d60d027a2c5551e8725946a94f418daa2cac5aa883f0f7a2054399870d061608ec1054d45927226146a283f89e7f08fc00e81d518753cf636b87b30e1a218c43282bf1c5d3cee3b0870c9e731d5c79bc83710913cd62408c049e673c445964f3187c22142797c8391091319641c8c649e5b235c4714f2b89020db2794c6c90f9e2604793c9f910e93c962da853c955b2dc45168aad1a613c8e36a8757106e1cc2790c5d90a42142a78fc6f517ae1e6c45c4f1d890a120c5f74f1b905e0e2278cc0cf1142236278bcb5918c320e46304f158eb6212a789c31b1ddd3c4641c884d07920f3c56c4f0f90720f3c4264f0d826a2fa2785c7ad10c53c2646b88ba9e0f27143ee4d319dea1a1434187b91a613c1648d8a569e0724bc1b54f01862a260277fc8371dfb0f844264efb906a221a774cee9026d3be61e7884a9def16745eb4ef590c6219c22c87b891b7236c4634ef3865e0902778ceb11ddf26044fc4eed8d822602775c47114ae322443c4ee991c22f5a773cee7076a0eac5774ee795ea0ebc5874ee59dca0e8c1d78b0a9dcb2bbc1cc8af094af108452b4ee386360daa770c2850f213b7e236842309853b761498e489db7038422a83589db33b6457883b915a93b661d283a315a13b5e59a879916613b560cf81509da70ee402382569da32eac3a68b089d9f337403685230e213b3617482ed03c13b2e11c873a9d930a4c73f878e9d8f39fc3c64ec5811616bc761c79514220a526b6c6c91ad93ad671f8eb49d8311c42408b269c7f21e47588e3e9d773aec75fcbb90f322eaa75ec19f029d3aee5dc8eb317553ae67038eb78f321bca75acb3d1a0e2c92759c6c30de53ac624088789d5f2d24599831b09020fe26aecbab16122ecc6ae8b3a9d5b00bc016835a9d571b9419488329d53176437188329d4f068c0804ea58346041a71ec6df0e61026604c804c9c433884578839d15a138861d9839b15a938165988a6716152a4e57080f1165d2a3e2fe81770bf12a2e19585db10652a1e158878e94c700641958a62950701a40a74a7f805e00b41af4a7b8086010439d4a7793021c94305c60b06dd29ce3c78a6f8e22282e0eb8a0a94d72b4c1e78b0a94cf07bc6284a6381b2297e1ad8359057e083252dc5d70ad6158c31f85270bf1295e18a83a714a707bc1a04a458ad6142a508c78d056e1e52505c2b30415281e0f68c4693ef1d0c702401f946a007a4f3ca3113cd279651489e493bf28844ef49d7949a275a4eaca4913a9274e52889d293a329144e849cf945a273a4e5ca1d1395272650a89c8938729044e149bd947a26f24cbca19132d26565128994932328e44c849ed907e38f2046ca110119261e5078986807b00ac01e4033941200ca4a4c02112910136015804c809700ac0254023812200d4011408d9416023200bc0170119005600a808c8027004c046401f94ee007a4f3ca73003d2796535801e93bf298c00f49d7951e007a4eaca8b003d274e549801e93a32a1c00f49cf94de007a4e5ca5f003d272652b801e93872a0c00f49bd94fe007a4cbca5b003d2656533801e932329ec00f498794a6007a041c083003d0206040801e8087010c00f40418082007a01ec03d003d00ce019801e9293281c00f4085810a007a01fc03f003d017e4a4805e80f7264403d400b9322002a4b4c99112d123b64c888ec8da7270c36948bd938622f2451c9c3114522864e188a0922f270c48b489f93ae227a47ac9d711e9236e4eb88da91af275c46b498393ce26f24b3c9e712cd24364f3890c91ab279c46a490b93ca242a47cc9e511f123be4ef88ee930327b471048cb93da232a4bdc9ed130524de4f6893691a327dc46848c993ee23224a9c9f7130102c64a980b0927b254c49e48c1932a23024abc995130d25564ca897a89ef272427b41d39392074a412c9d5104923c64e9882491df273c41248d193962092467c9d110491b4e4cb86d289ef255c27b48cb92aa13da0e9c8f103a5232647781d28163234405848c1919e02c203dc8cb00f522f6464807a80bf230402f48bb9176017a451c8bd00bd002e451800a91432284005489f913e002a61cc6e518713a8e3618c40987f0e5c61f4d8f8e9e363a700c6c11c01303601c8c0c9c6b010c71a4ac18bbe2b0244bc027112d38a63608e2886ef0cbc1bb4ea1912228324eec6c913b9324e41d8c92992b1d9464a4e3d865e))) (q (q (ReplayFast.packedGroup 6 0x31dc43589e30f7a21143a68a3a8d0b2a348168a708c47139c40786bc87eb27ec43a898507ea1094213841f075e11c42418481090a11ac4648f410d0a21143a8874d20c62ab478e88a51fda25fc2e686228d0b11ac2408471083e23247a089fb10ea26141fa8425084e0ebc18a89db1972271c3428fd71e3a23547f685d50ba6033c7ee889a8d0b0ebc3ea859d0c7618dc2e185cd0caa1a140f7905a8d0b2e4c342886b0f7a2af24e3c9db1972266c235848108e2107c4648f4113f621d42128427075e121418a905d1472271c554905f1536293459c49c7883e271a7a0cadd165636ec5aa4a39884a11c4242842713b6266c4fd8875083e0ebc82e8a39155218548324a39947218545ba49c788e22de451c8b92919327ec43a87cd136e26141f983f5084a109c20f83af08e2120c24084851192211430c86210e7a1d1c3a690671e822ab478e88a51fda271c40f9068955b1f545564f41970a2dfc7a08b7ca0cf2de4831d05d20c923264fd8875136e26141f983f5084a109c2418485062a276483190671fae3c7445289c71fda207c2ea85d3113607944648f4d20d31f742a5877f0afe18da833c9fb10ea11c43ea862116ce2ab65568b74a0c7107c30c8b7920c62de482e89db1972107c1d78315068a07bc310906596ea2a6e4358a9b0f7a2e5a831c0c120bd418611482fb04a128e603e8a390d09417e82e903f10ce2e7a82ec67b0cce2e7a82dcf6b0689305e60b8342a0b3071c14f827ea0af07240fa4fb59f6a2f5a82ac15b0da5414e5aa8c611655414636986911e39413649c89fb2099413e0e58250a09b0fe43b888769f53276c4f588ab085221742bf8cb9075e3f8449b8925090a120c78e86911f52001a825c65b0cba3c72824c9e912a618ca823c93d13e5411609a8131019d410e0df86b69a930ea46a450418b8a2be2799c3a7075a0e54799503f8bae199c2fd48cd919a1a6251cca391af62e6a51ccef510ce19ac51c503d8a0216b429e502f8cf2149a77acef50d0240ba81dcc09119d40e601a803914fa40de0f78252a06b2dc430d8b8099331f1c64c50339f2e07bc55d502995ba36ee0df83c709c9027e81486d70f6600bc018871080fb01f46dd409b805a00c4518867b0c0101f604d809f00fa1af2818c6c311a140be77a8bf708ae38b2816c67b10cd22ce46188b3004540ae12b825305960bea7d8c315084e3ec2814cc5f1a63116469a4abd974a28f455e8d30a04f06dc2735025875e0e9c5b05023839609fa78ac8371e294086216885ea03f0ab442e501d85f60aa480dc42b10b9406610f8ee2a02f1b3410c87229feb3fd43c750158bf2404e27d90118b06149a7c0c8271f01403e367889e91d723ac0d74fbf83a23efa806c91f06853ed60f78fb51f45402e4f58928a0131494388500799a222aa802c3ad1a91400e66883429bbf1f642998ddf19c940060128027068d3ffe41b883916653f360608fcc9ffb11c443c4feb9fd6192a7fdc7ab0e153fe664688aa9fef282c3c94ff594161c327f9cbb50d862e9a7f8c32f1fdf1b944194c1d865e30727f6c6350aee18ea554c7d515512936060834503c607bc5268ba89fd7067c32848eb917a23aa7f4c23d0e753f9e0b480b501c53f960b485fe9fc71d1c10f884517ca3b8a7f0c3151fc12aa60f7874d1551231618a834307f60fe4062818b11893f862138e729fbf15fc45c4fdd83ca0d127edc2750f1d3f66215885d05460fe27ebc48509062f5a7eac7a5140d3cae18d8f2a87fb0fe41fe832302713f4e3a3821f17ce313a54fca9f0026005c00a89ca9fa320e4660462b93b6276449b8c6d07f618ac43c4fcf830e02ac09c4fcd8caa17ea7e5c6c10e861bda7e4c3151ed9262648f89388da7198c451898a800f15fc18a84290cc626244c6898b11be017c7a482a30f42246c63b83ff13c604e46278005000e02bc3a386d311a13f1e00a89969f8b00544ea4f099e12033a7e1cbd510b93f063e78bae9f7f1dd413f4fbd97063eee2eb85fa9f7307945f44fb78a4217e27dac0c5068d3ece3bb827e9f63032c1a34faf981e233a7d6c6c11b1d3eae3b08c649f530ebc18a842913b627644f58cb9126e22ac42e8f631bf23df41a1857f03ca03142f28d531176227c46888df12161b3c09c827f07fd3e9e41b873a9f4b219c43287c90ced22767d188d10dee0c8444e4fa38d8e1b1444d4ef990723be27d0c1db05293e7e2e28b949f3b2d942368b3a9f370d143618c9c9f3323444cc86f49f2f024404a82569f2b04ac32648db859e0b6412840f786da39d446d80f69f27170c4684f918f7a2d6a7c7c6c3171d3e367888b269f1731545204f898f7a28f27c3c5c90d9e23ba7c2ccbd06853e0e3728f8185121e3a7bfc0f115a1245e052813911ca245c17c4f7d862a109c7bdc0cb06853de60cc84e69eef005c00980409ee71df42bc87809ecf1b543d58f66949b1f3452687cf1ee62ec406b86d50eaa20fc399870f047614840204f758dae1edc3884f73959629343e78bb119ba3dc636a8f678eaa1c327acc6c30f361df278fc1ef0d8234243ed8f5895531b0c3eb8f1e95372a6c3388867083e218c1f8887908e22aa47b389250f7a175c3388dfd157a3482492c1ef0e9a24946fc4f678bae19c46fe8ac71a412aa6338886710c60b0c2eb8dfd1552117c257816b02ea19442ff85af0f5a) (ReplayFast.packedGroup 6 0x3d661e183869e9300ec45c8e669d870f4c6764e678b3e06445eb4d31846a0f341374d2f81860c641a14cd388660ea448f899d06920d0406380c310420c5c37a86f70f461e942878be8994717ec2fe81791945310e76d8c4295631c1c384859487ef20bc76143f58e9a2112026c015002e00fa003c3f107ee214c003846108521204235807d07ea2ac4492804d166d2ac61fa83f107ee214c003846100fa10a4240846b16620136558804d1a5d2ac669883f587e20fdc429800708c201f4240846b15620fd459b804d15d10fd655883f107ee214c0038461090211ac1fa80990c362ca46698ada87eb0ebc55883f107ee214c00384610852120423583150132399c1fa89ef123e22a41a18f3301822ca44e38ada9e8306fc0944e6788c22cac56e8cd3878e06fc2748129057636ea1fac42910ba1e5c1d783f110a6118424083f518ee278c7998b2915b6334c1e381bf1ee204a415f8dbb82ea119a1fac8ab085221742bf87970caa0ebc18a900118a23d241a18fe103c603047b885fb105a176c386873d189e276463683f51cce06fc35b812902420f1c7524d358d223392003c00708e212042358f411a6a36ec5b04d3588e21204235861b1a6a2d4a7a0c0070c3e18745b94d2f95d22b8c492c3af124910963ef873287eb2aac5368b6f1e3a4144672400787ee10a4238848507ea40945538a6916c2289c4928b5b16a63ccc3a889db13b227ac65c893718da22ac42e8c511e923f84003904b0f2e34bc0f18fa91bbe109278bc1e318a1188e3108b5287eb0fdc2148471090211ac1fa8d310c463c5c4928dba9a630fdc23884831a620eb421483151242246c63b8907126a27cc4f188ab10ba15fc7a08a47158a2dcc5d3804703de357c3a787a504a6095c80e8913122a242c45c815b20460ffa7a0c429124a3ccc5b64d31875a299c5d3861917150fd61fb848108d62ac46988d351e2e36ec79989db13d632e4455865507e936ee59b8dbb15d13cce3a88c4e9e2f0e441d784e5037e2ba21fac315085211ac69983f518a20d0c0f180c10bf620b43868e67037e139c40886bc9ccf2ba430a8ade9a6b2ca46dd8ada9a6700b401886009a6340a45954ab1958e2ac2697c57f117e41444df88750eda1e9a685c5bf0d65335e41f8832958f18845634cd396e62dbc3a38c4e958f185c5c84ab196e6293630c8b6887eb01f466e867d07e90fde04783f709022ce42388c6116c50fde1fb8ab108e2293420f8481062a026c62a9053158e3b045ae88391e2221241d6876116b627dc3cb8862959714342fc4ac780fa3242558c47109022ac41fbc471062a31541fb8ec116ba20e47888849075a03243b08b5b16a607bc28a8abd868a31c47e543f798aa01f42388481062a31845108a61143e2a845998d211dea3c5c59a85c70d921f3c79488d111de1a44346891b130a26dc7eb8f331e923df445c86570a963dcc1fb8638956340b48294aad8a4630ba554c69110e9293633d867f1b7a28c463a8b54813f1a345c5408f88e212042358315011e027c5248ac717762d84526841f18ea19fc2e087c30d661af434484dd037e206457487cd1a164012526cb371b762ba406483ad158e29246908ef5173a2ed42e38cd3174e07bc7cd45e791a2335a22bc61d15d1027e238848108d60fc404f861f08ae2b2c59c8b6315d601360df83c709d20aec2338175009a04a222bc3af083e187c49284710902179c03e8b5b147a2b8c22b8a4d037e38b454dc5c10d79179e03e8315075e107c30f847109020fc43de889d0cfe19ac0bc8a4d16b2117c2e382b5057e3dc45ae8747108a276c2f3898116be1afc7ba87930f1e16c427d8d2e949b31d4015802d144228544e3c1bf078e04a244ec7bd10c5027e1d78471090211ac04f89250c3e271c669862396b62cc46dd8ae28bcf32e44c083410d92078c212cf7116b9027e238848108d6027c30f89c687eb179c66e409f8902120c238842507ea027a2f3c1bd0c450fd61d783150dd207bc3a6884513b627844ec899b1972241c6318345207203142f3889d130223ec48a86c70d82418204fc61119a62e2a047c471011e29245638bbb170632445b0408f88e20ebc047868907ea2e145588a3116aa34cc65b809f124a34d45be41d38b821aca04fcb85075e107c213842507e6027c5be874d108a276c4da847116aa28c45588a2f14e22abc4398d211dea2dec5c086911eb23c7204fc47116aa28c45588a2f14e22abc1d7848508d6027c68e8b8116f621ac3488e2d0616139c358881d0e7a1d5442281d316fd0fd61d7847107ea24945268a9b108a1d445ba4a9b875e0c544ed8cb915360d0a1fac471090211ac1fa4a9b818240fc51ccb9f12ff1a345c943f5883e25fa047c47107ea283c0478ac9155e324455348c993b621121fac3af08e211ac1fa892511922e145588a3116aa2df43de8d3110d638b418584e70d62206440e87cd0e7a374a464c3af124a11c4240846b07e228e45268b3916c6232457581bf078e13a415d84670cfa037435e86b7207e048c2df80fd0d51293633d809b00fa218c6488f90947311c4240846b12ff25fc81689c796722d8c6dd8aea92ff40b4464c62116e91a16185881887eb0ebc238848108d60c5420f868511920fd445488450ea225fc7338f4092ff25fc33d8b7492ff219c5ba48c9875e292c5178c630cf6)) (q (ReplayFast.packedGroup 6 0x3e4c008800f001a265c8628339063600c44248a35104e03c47a5836d147a24a465c8a669f2710a4018802d0022003c006876120ee1d6c51e89e71386299c2fe86c11f26246a864c429006200b4008800f001a214483b89e70bfa20a442650c7805a00ac7a050c5805a00ac1c883971e822852266c35b099a0d722a9c4ef0aa5427e414909ea18724bc1b750b5a16a430c0068011001e431c4ea909f10524312863c835218b221424d849d0d420232861d0b5001e003400890bf110620d44ea909fa13e28d2860c3e1188942fe41488829287228c4a1843ca16b0044007800d216a007a85ecd23148142e6008800f001a209c41d90b9138542ee353864aa16b41ec008800f001a42d44ea849d0d46221c414909f806200b4008800f001a184484f50b9806200bc39e873f216f1c3c51e50b5893a20d4859c6a3110d42b61a5802d005e42b24d5c9ab06b942c642288d113b1304e10f90b1182542be1a58391073242ba858c34b07220e54857cead143942b61ea835aa1570044007800d0d861b044e887f1148142a6119830105e1429e34e8886a14b08c424a8384a14707c42178340a143121c73a8876a13f17f44f3509d85221e3a84dc8932133275c841809aa12f272484ac0f1003d04460d480e9005a00ac08881211429422623b836a86970044007800d10620d2c8445093837e13a26c0c74d03de360442250918d42306a847c6a30119423630f89c886970044007800d06962754845c611003d422670a89e6a10f28c4841c611146941ee3f787ed011937f639b87eb047d361636286c7113129fe1f1884c86970044007800d146a36145189083001e00340088a7f13963614518907b0696275c41583111bfa0f845148433210b212483bc76120ee28f253fc34b005a00ac8428a1514fe0f6c7a050859b0a28c4840c613146941ee1c88dfd905621321a5c82b109a0e44007800d00224204433834b13960c4420f88311bfa28c451a907b147a42144cb88630f2e27dc7c550858022003c00683e32107184c4e450818022003c00689cf0cf628c483fc60f146940267c49008a0fb1ecc804507b905e00c401790798ec21c3a83bc011001e00343ad87671386265c7d68a2c94ff018c030832707b6119453f50758196418628b851117d13fd646889e89e7b16bc3284d85906238523dbc1f11b091ed63db87b500d934fe1ed8cc981be0d62567c06900ce1f2a22ec5370a722f6222dc45b08ba01b2258c83710722e5442383911a7e3fd48308aed07c612c483a8b7691672194431870d02f23322258cbb316762c2410f850d06262b3c52884b1174217344598bab1e7a2ee45bb86c90a6a1d244c09073934e1c92830d0611729416e227845120b541a64978824a0b738bc036859110c512c6258867110ce218c22784510b2201b27facb9520c6209c8348bab108e3fd43cb870d03c62efc41c8b3b06260ce441b8bb310560e441f183e11612282c5b2821f08660d0448d8be306d611ac2368b51083a105415f905aa0e305143284ff5a0d22eac5df883916760c4c19c883717662e544238829104e0e445bb853520e22d9483783e31612087c3a48ff5134e41cc83ac60f170d3fd639387250f9a1b245dc87ab1fe941ce21989eb1972417c7b65071972a0f84837c61715d941b63098aeca0d706ec35e5069872220e441b8b951a7e143445983e320c72bb4830c61716ed417e32a886091672ecc36086e916760c4c5668a911612087c0f787431f9626644d189a517c624246ae872306de094c29a85391cea03d407888b29a7f20e459d8313067220dc5d988471056209c1c88d3f177e418c1f183e116122d9410f905f08660d04490891b120e303c5f1836b08d611b45a8906117561b044fb87430f2e094439182f320cf1f3440a50618e1e3d2c0ff8a0b082a107482dc16b08d134fe41c8b3b062620dc5d98b95108e209c1c8905b1612087c69f8b5120c21e5c3de8bab13ee3424210899916ca2f8c1f0836f01e22bb2830cb0920be2ecc59d831310ca1c2c20f8bab06821d0c4908c0f20c2357269fcacf14a234fc4328863089e38b269fd05b161220e459d8313106e2ecc1c88acf14a21e5c69f841f08a227dc64c8baa9a7f2e545678a5120ce34fc5c3505b90722cec5ca882b10520e441ef83e320b62d92833c60f16ed417e0f181ef20cd416e1898339159e294457680f120b641a45a8906b12520db4235905f20d941ae576905b06722b3c5288cb90686107c432886720d641b63098b86a0d717f47178fe7056e106a834c31308da10841b68c01980224a2833c70f1755418e4148aed20b62e5441c8b3b01e20c4c19c883717660e445df90631236184c5f18b8706de0db42fe8a8f043e11ac7f38b0907be41945b2846d16a141964158417083a0ad4234506390722cec1898847104e0e441a2834303c610cc3878b6517560f7c0f78b08a0c314d45bb505f8bfa17e47f38e2f20bb105c15a841ca0b7030406485fd170d414e0c986b4a0a30b440e5827ca09736d420d82e71cf140ee103870ca07310cc1d381ef2051378623b83131bc2309a814c99d123e408e37a901d90420d02800c5d7207e199c7f3864d14b619427f6c19903813f7625184149f5340ec3794f4592f6260431a863909ea1dcc34885791e893e6e363831711dd3e4621c87a510b93dd636383171301) (ReplayFast.packedGroup 6 0x28841b6802b143a02c4514834b005a00bc1ae841f0221086e0158a1d14420d2c0168011001e0034017835b07b2086c4cb4f47885e3d1a152c42f06820a942614f8b8eba1cca79cc29108393c0e2cf872082230444262402b8022003c006802b003d023610f8f0280cb0bbc25a402ba19e285451083130022003c032800d005e41e486f90dd07c6265c0468a51106a3ed4842802b11063e2c35f90ab1e7228f483e89d08057288418990cf142a437c006808d14a220d44249079146202c45148393005a00ac75281210d5a423483b5085816228a4510834b00c20044007800d08d611b44438885132a1a84351869d21a13e2e41a88490e7a220c3e68c131f153ed6008800f001a275c0588a290866437c0468a51106a41e48428a309f13195435b408d811a0044007800d219e285486f90dd07c6265c83c8a310b8a288418980b114520e4c19c806300c211dc7c489d708d2223c8728877196638ec7da90b706d53ed65078a0917ae260c4478433004224a44f58cb91302309c42f83410eda3ed4156865f0f4d42de008800f001a433c50a90dd07c6265c510821f042e283c50480b11452223c23b90e5196638ec03d89c517ae21dc2198313072600b4015802106da42dc0798121113606a4262894f1f0e1f72872c43308ee0c4c1c989fb1402402648f892b115e0d041b5824b21c53e260588a29144211dc008800f001a433c50a90df21ba0f8c4cb907914621714189839300ca00bc62a89c3043e0dac49489810d7e1b048048a3c8437087c7c5408d8022003c00690cf142a437c86e83e3132e288418980b114520e4c23982f504360dac494892b1972253c0468a5121c6275c87289910cd64234431834103de3e22872c00d001e00440588a2914420e4c23990cf142a43741f189970626086c1b5892b13f61a3443d87db1f15438e219888f0985023651080b1145211cc1c983130022003c00690cf142a437c86e83e3132e086c1b5892b129e0bd4163802d005620d40468121020e3a940d08886811b20d41a5806300c20044007800d035206d4260808d083e10cc21086a113ae26544418d7b0fee0544870c2970835437e83c8a310022003c006861113a911d6189839308ea03d41b64fb983d63ee27bdc4311ef5355e1c9846d1aad436648982f8a16f288418980b114520e4c1a58011001e0034074810703360db40d0846d082e265283cc011001e00342f0809b13ae34cc33389910b9a38548678a1521ba34cc32a80b1145210cc5108313072600c4008800f001a00bc41690b7149243641a083e3132e07bc83c8a3ca1bb00b4015800d024a04a486dc195020d43660188011001e0034017891b123e23444f788610f2e1c4462a8a3d0d82270a86bc75f109d42de4168433006200bc4498d4b13de247c45488ef0682211439e86ed216d435643c8cb31199433e008800f001a433c4ea800d0022003c869c619003d434676a808d05d21072867c00d001e004419c8a35021200c4016861313ce17f441480b1219b2134424876707c9432e42688490eca0f92846c011001e003420f843310ce275a842ca2106260e4c84240b181622924008800f001a4234864c9c9216b28d430b8a2c9f271c3c732c82710912906801885c81633e4c1a5802d005e02c450e844106b902c67c98a21216a2944008800f001a42b44cb80b1147a399452089d6a17b1f544614a41806200bc85e8a410eaa348a85ec399210e313c4f08c0f00620044007800d005e087c6b689d10dae1eac3885087806200bc39e874721793996008800f001a265c05884471f122192058c011001e003405889d7088e0034007801113ae40b484340eb8b3a18ea058c1ef0e9a0e6418983f10972283c010888d189e276c4f089d913c6266c4f58cb9120e31b45f18f91068a0d0421d90af1172354c45d891511be256c86280eb0192030c09b80b1103e1bdc27880491da6399417d50c589120db40c78878a15f1e8c6108f458af6216a075c39903de0c4c3a68c4f13b632e41a0843b068a0fc446f80eb1e8a420e05281369e8b22341cc8c4f13b627ac7c88021062632e41a0843b141e216c3d188bb11ae0d148418a0f006200b4008800f004200344f380cf01523d144c88667213103ae1cc81ef06261d3462789db197243241a240b18626282401089811eea1b1444c80eb018602c2856ca2d0022003c00690ad0c422722856c3dd218d42662eb85fe9f273e4c8568011001e003484c89d4a15b003400780111f26275c04d800f001a00448469081a102272279cc6c30d9228f479c8a40a11b0f848634f93944a42d45108f93143a42348568a48a11b288485a8f93143a2944857888d069600c40168011001e003401790c513b2211439e835b211a0f4441689970e1e1d3451e508d869600b4008800f001a00bc1ad8e1507a6423451850c589020c6c008800f001a31b45f18eb106da180c00f4f9394a2120418d8a0f141200440078021001a10a48628f9313aa223486583431236247c6368be3126a27bc61a8eb119660db473a83fb1fb222ac42e818f118615fc0ad8d52a19710a4240831b141e282486488ab116227bc4f4892b18da24d41b68eb119660fec051810f030e180c07b50c98022003c00686550bd634cc4f348c5918a1b4a7c9d0c514a2120418d90c90022003c00683df132e0f844e490c50636)))) (q (q (ReplayFast.packedGroup 6 0x36f66de8e2ea00f3e941b5836d043e03c45724fa5971a40645a1400d801a416a621c00d1885116e006845a809b00340264c99801a32623dac00d0f692fde0068bf6916700344594ca3801a328a257c00d095d3dde0068fa49deb00347bb4ecf801a3b3a764c00d1d913b760068edc810700340414ec7801a3b1a040c00d010100fe006803e810b00340424041801a0102021c00d008529ee0068a7a9c5f00347174cdd801a3372716c00d1c5939260068e489cff003473f4d2d801a34b265bc00d196d32460068c909a3b003468e4c75801a31d2690c00d1a4119de0068676984b00346124c3d801a30f2036c00d00d92fe60068bf88f7300343dc4bfb801a2fea718c17902da10626fbc5910a4d34ce34688749a4b160c2b64ceb82d6053a528c6c911dd292633d8862947b0acc14a4a3582de139a516c16d02a128a61cc83131c622112512c6dd107e1cea510c6dd10761cea50ec35906ba0f641064a19801a3bd250ac1c10d71044636e87df0e69026e10e88db0e4500c60f681e717d100860068041007e0c44189831513be265441e8df6802307a418b8344801f0f141c2400d8022003c006801f0022003c006803113aa0084308809b13ae224c84389e4806342d450a402180420044007800d0062287408883c307820d2e83c89d482230d2c018c0310222292450c8a159442285250cc11114920084008800f001a0ea463089e482230044007800d07560ebc4f290ad143100c60188011001e003483f89ce821f183c00f4031806228f40108011001e00344f38d330caa28944eb810f10b627bc0888a49145a0f241e68a29132e349481c4a2d99d60082087c00d0022003c0188a3d0042043c0f78a19145a26444ea8615003d264641c88a6821f0034007801113ce28944eb909f13a234cc4c88a51146a421c5148433021e401c4ea508780420044007800d18c2275430c8a15078e431a803c00d0022003c4f38d33213e274451289d7132229440188a3d0caa37144f788a9189e1d2c5164a258cf634ca4c8c6551322289470ad00718a126463f08021107a128c442410f801a004400789e71a6619540108a351c2a170c2eb89910d1a026c4eb8dc513de247c4bb8f0f210e0d244e4810f0c19427e6998031147a0044007800d0f3219ec4eb509b8dba1fd484e50978d1a374284ac19b0201423e0cd8150a11b200c35c50858eba332a217c42f03e20d22840c2f703da094283ec421062a27da83dc69310f13ed634a8ce49f2706dc274434b86962872756c7cf10ed35ae28786c50ded34c633588629a5316fc4094c1388f62fba518c68d10f12886787802086970d2c7564a0f8ebe34c20c2c64b0b6e1e320c1c183030a21e2018c011001e0034018811113a928260e086ba93570bac120436790ba0b2e4f5894c84370f1c0df84e0839b09041c741118022003c0068a35016318544e7406185ae0182031c1cd038a0d02030c2cb098500be18f85cb130100b60518be880571a844414021805628740588a2914420044007800d00c60c6c4ca89ab13ae0084447889314a2292441a8e19211e220c44384a720f500860158a1d069600b4017835d083e0d6c0588a29144201845288477001a003c0088063063626544d589d7063a0c7c4108fb5141e2824010811110be27bc4f489f3135222a463688af20fa32cc43b8879098a130c52482cf030a0f6462a803104362f5c4cb89c3113634a43928531145904460158a1d069600b4017835d083e0d6c0888a4907b60044006800f21910446006800f002200ac50e8a2100c60c6c4ca89ab13ae19546998a310cbe19840588a2900c2294423b8fb5141e2824010907d13b627644f189eb18da22bc42e8877196621e426284c3059e06141548bee80c300340078011005628745108063063626544d589d710423ed40588061022219546998a310cb2264434e8f93083e42044ea907d13c2278c60788af182611ac1b38c93210a22244e190b91ad5420641a899f110e1adc25381c098271a746094f93805628741a5802d005e0d72609cfb5016228a426281a90d6d26ae1a5802d005e11341ae4111805628741a5802d005e26ac7da802b143a02c45148a21069600b401789ef13e624ac45488af20fa2924609835d0436107c088837080c70044007800d00c6304c4ea8a21016228a423b8a51213e4212609ca21016228a423b8a51106a4212031cfb5005628740588a2914420d2c0318061005a0044007800d005e3e4c1ad835d211a29241ec89972102275c232888f14a231540188d25106a38644e18a3d0d82304c3e68c29211f1a848475081a11a292404d802b143a0d2c016802f00220034007835b07b64202846cfb51f2602c45148011001e003484d4fb5805628741a583911d593e4e0158a1d069600b4008800f001a00bc7da892d125e303c4f1907d14920d6c1ec89970436349462a89c3006228f436090870e4900c6018802f0ec23e4a843c011001a003c62a89c3146a14d44e7507d869600b4017802b143a0d6c008800f001a21148438a1907ae41e686989c89f6b2884008800f001a0db47da894f115241e44ea802b143a0d2c0168011001e0034017835b20fa28541eb8997108a421e3a69087147941f65108011001e003484a507994420db40158a1d069600b4008800f001a00bc1ad83db212d41de32c885e9f6b) (q (ReplayFast.packedGroup 6 0x40ec387859121e946de4d28be3240620841b750f980fa43e28d3c2bf02f211923dcc07d0f721e3a7e3c07d002e3f1a742c07d107e0e2c39b91a70e65331e0b691b6927f069474244bb998e3f2a153c395043e1d0c36081ef0dee26644d189a517c6242463b91570e4a0dac1b7809b04a20d041a285a1031a0a9c25d8161118624fa90ac07d0cf219f403652138cde1942908c7930f1a0ba414a520f80fa005400980171329482e3c6920b0f21483603e87e11d8e1e44442920b8dca48261738294a40f2d7c4488bb4a40b42b45dd50d7906e435a901c21f0e921c92900c5ad0a0215b28ffc01d0ace0a5a8fec07d0ac601b4336813f0c9947ee043808b23f314f400d8100a36f066c8db51f78eaa1cca8fac65910b547ce3618d5f0f3237c43eb86f51ad2059415588a31172262c5eb86930cc547c60a2841aa3df186458a51ed8f9e2c728f5c8f911e547a610f822103e5479e0df86baa3cb242c6a950838c7218cc0c59082a3c70bfc40c51e193f22f728efc48106360dca07cc0f9010147760db86b6a3b7216c6258d06a3b32054158809ca3af01f435781bd1cfe20628eacdb7189644e28e0c515238108f611e8732a3a726044fc887a9b5f36bc6f851d18d2e21e40c6860ca39f14d43e78e00a39b44e48e5cc4b1ff947263e79150a38f31b44a9887910ea18cc16d859d1a8d3ade3618eb6a38b1e6470051c38a2a14d48e0c7411c0146fe586831b1615358e1c98d62a37b3fd442d51bb968e07bc5794e059c0a2bc28dcc393074e2bc28dbc0b9029d013603e8013009946d61468414a36705d423451b1879a46be20e81db048146ae25491aaa35b1fdc44151ab8ff22212600cc01180d46a603e8015002e004c4eb51a7834230aa8d2c2ed1deb01f477a51358f321f845c7408f8672023a003c339000d445e1ce91349d731dac75c47b78f3a1eda39cc07d02d201b239ac7390e69023e436808e800f09240034031804e00c284bc891212d117601d845c97ff009c5ff4f4d80723d326f0c3931bc136061d78d809eaf28fc7ab507d874e41f27a3c3a71e8d2ab63df8aac940f1d0c5034ec58b6e3b12769c7511da535d63648d749fab1d0c7ea50c78fd6431a733c03b1ccd43f64478dc49d971b847654a218dca43f23f8c7f1144142961e290a49fbb0cb47ee44b1906a12c27dfc2a31f7d3c8636c8f209f430b947d047018e02445a51ec1d71479468e03e80150026005c4e151a180fa0054009801713c9425605c9094a33f2c1411a8bae998701f46614ef5802a3bd28cec01d0415466e18d836ea33312047715197886636ae1c98daaa32b0ccc419519386820d2418c80cea323011c1d98256a31f282c20a45078a0e15b264fc047193e366262ec76118b946363b08df2a31710a4520518981920e5c1a15187987e341a8c2c0df07ae0d6a8c1c42910b9460623b9018a2ff0aac153825083bb077411f50c3a18626ba427c757106e213a8bec1dd048d45ee0eb820ca2f30a4c3c74cef981233ba8bbc5db020d45d61168386a2e700640734d7388da35ca811c99b1972408a8b8c4c509960b3417c516f86260dba8b6c0c1213145ae46191698fb630d416b9156a2cf18042fd85d90a4d32d61b78cb504a53a4e1898e92a2cb3bf465d80e2a2c7149c8b0c01b01c5457e2e288d0a2bb36c443b48fb91f608a28adc2a9055e132a8acc2a705f1338641c8ce0a2af1b043914f59864a3d628aac7990d86357c37a841f03c60d5a8a9c3b507e9454623b86c10e86087c88f8722a29f057c262514d88660c4c1a1514b886e4526330885ea28f0e7c1b84ef387123bcc1c24d1b907a346a8a2c5dd1065450e1ce80c908660c4c6009134a28303241a44c0b8bbe302a89fc20106b944f63ed8c34a27727ec43a51398846217289bc0e506b944d623b8c06a26715ac3254bd18eb22f42898cc6f10ed44be47381aea25b0aa4261512b83561312894c14d0835449e3cc86f4a24b18cc3b7887485970b2c262512389fe14aa890c14d0ca1447e6c88876a23b17e488dc4ff0a4d44661ca89f6a22f13fc6fb511586363eba889c981222324a4603510f8b9a3bbc518510d9cba08fa885c5d91f6d442609481270166041a39cc8270e71441e06f85faa20b1bdc4108344a20714043c65101861a20526a1c74f03de350c52b460b9046182a808cbd3202143fe5928b511bc62d2a4d5c38b13560e2287ec2930f2543d61ad835702ea43d287dc32706ae43e6224844b00d943de19486db06b60d5c386870f02ea164487ac2c300d943ce199833513bd43c625282910ff243be44590ed904e1e3a875c82b082e10740bc82b500d927fe4ab89fea1d31b6c38850e78bbe17744ef50df8b2605e40364f5b8ba63d6a86ec3271991434e0b38150a1a3433c3408e2d196e113c4324ee98c7618cc0c4815b1dd1433e433886308a232da864c99d123e407437b50c78eba42e611987329ad31e8c6b44aa395460054009801713bd42de36c86db13bd42d643b8cb303060b3c5eb50ad94f62d8c4488bbe94f722344498b6487ef0cac36e882b065229ec192832707ee1404398873b0eba08fa855c029004e1bea84fca13152a22fa843c05f13821e9a83fc6ef203941e606c80e102a13cf62eb8f3d1a81416e05d8ea6952f2a5c00a80170026272280cc31307260daa717c83110520e1c1c581a10201) (ReplayFast.packedGroup 6 0x49045ca85db0bb2007c414924d1c32224c5ab8493110a221c3f686a3002911462eb8b89156629d4519882d21ba276c4ec89eb197231b47308b8b17e22e5472b841f08a211ac2018877196621e486887cd0d262e4c42e885f0f2e15fc32e878f171e1e843eb8bee88a343744ed8cb913b231b47308b8b17e22e5472b841f13c2303c4f585db0bb2007c5598a33106220b476a815308a205ac5c9841d10ba217c14981d70f2e15fc5c7870d1ee21e8439e8763171a22e457d87cf1ada35d47568875043a399a76ad0dd13b632e44ec8c6d1cc22e2c5f88e57083e175c4f585db0bb2007c418908f083a43440a88ed51726064c7c4885ea11f20b49184e57972a176c2ec801f0bae20c4414882d1cae423c20a923183ae0a1c767508f88d621dc3e69231083606740a84e57972a176c2ec801f106220a441680671cae11ac43b88790f9a1a248689215172648c420d819d02ce494c0f18201162a423c00a849f091e2cb48cb8b56a4a720c441681e105d6423c00a52318526076c5c78ead24a9395e2ed85d9003e20c4414882d082a105c72e828d052605b409e8167171e005484785b71cad423e2df86b49caf1a242d988750e761f3c5c64bf19cc22e2c2ed85d9003e175c4188829211e2fc492b806d1cae105420b828d027a0054445c7ed0d42222a72bce611716423c41885d70bb6176400f8bf124ae01b486e89db1972276423584a3094e124c2528b2d002a2d5c3f68e5703c608049188b15219e36ac2198b929caf2f8c2ed85d9003e20c441485c3105a395c14981db171e494c58a831311a21b2492ad1f71719494e41880e106b9395e20d81e102d2085492c4bf19cc22e2c84790dd13b22f8c4ed8cb90bb6176400f8831105a107c87c8b151cae11ac251840309262cb45ab8dab17e2406272bc41f1cc22e2c84790dd13c2303c4ed89eb0bb6176400f85d7106220a44168e5708a205e40b581711726107442e81d70f2e1c3444288050d79395e00f8cdd00da494c0ff82b5171e1c347b881e1083a1cf45c682151daa1b2472b8722a11f176c2ec801f0bae20c4414882d00d201ac5568ecf171a078c0ea81d7040248a492a8b15083e28a459684a3071e423c20e525986ba406458a525780ce0a1c92ac4150836129c0a8525385261e3c51087f70ad94946222844300d9492e228844f00d9434e2a58bee9cc339845ca85d71712492c86e89d918da278460789db13d6176c418882d21a22e4c8b5841f145a106c20a819d08d6434c43c924f8d121ada8b5cab314ea28cc6af885d10be2e3c3cb87a50f4619743c78d530f9a1f7c43b8875171a0644348873f22d53986730924d972644d6867902d089e36f2730d24b21ba276c4f585db0bb2007c2eb8831249a1fb43f79135002a21742538e60a49b20c4414882d249a2e3c3c787af187215b42d790bea49b357c20f841b082a0674252802b0029492e86e89db136a176c2ec801f105209d41468293171e1b0c9258b95249a2e4c3cc877d0f9a221444184a70d420052926c5db0bb2007c143924e87db0d5c1f6835ca497176c2ec801f050e43744ec8c6d13b626d44f5899b249649345c9924f9b7a433a926c82d0f9a176c2ec801f03b620a41498b8f0f9e2e3439d87330a7a02245b4875d15f61cf43ea85d703ae2acc53a8a33106217848938d5f23e607bc20f8879162a11ac6da907906b9492e2ed85d9003e0a4c5c786c304ea1df43cc90d1172543762ec8829105a4374924c73d24522e349238f2495731b0c6af87991571491e9148b8d0bb6176400f822f15f61d445b44f258e663c9439b52298e8a2da286ec84524522cb41cc90dd162948a61c885db0bb2007c418882924522c541d783ab15f62d5c1169245891a0e1a914c3910bb6176400f8831105249141c583871c5e123406f8b5724520ed457d5245872207541168ced24872bec1da8b56a1bb0e441cf83a516ae2b7c22090dca48322344488b9319222d5a91fc67b22cd351e43b8cb31a8d44b6157912ca47b0e6c18e8217211148ee1438414a4731f8c3f28012a46f48dc37186e5132d48de3c6879305d21f8c7e35235a46a2bfc3a38ba2a46b1cfc3a68b00a1bf2ea43a68b0680fb01f486f50eb80fa43aa87dc07d21f5434603e90d0a19f01f486750f780fa43da50cc07d1431003603e800c988701f4621445b80fa116a64cc07d19311ed603e87b497ef01f45fb48b380fa22ca651c07d194512be03e84ae9eef01f47bb4ecf80fa3b3a764c07d1d913b7603e8edc9d8f01f4763401580fa0052009c07d0025005e03e801699bb01f466e4e2d80fa38b2724c07d1c9139fe03e8e7e9bff01f46ff4d2d80fa34b265bc07d196d324603e8c909a3b01f468e4c7580fa31d2690c07d1a4119de03e8676984b01f46124c3d80fa30f2025c07d009530ae03e8c2a80db01f40364bf980fa2fe25fdc07d17f548ce1578942945b106c5168414a46300640eb841b145b06745164be78e8e087c5f38844a45f01f477a8013002e00540218734a45b1b0439f86f2a45701f4339866f00d948a641885d90bb60d6c0fc803ea44f037c0b88173199220c42fd5225917604b446351278d86449a911c2bf042148861d48d2ea43f1b6436d89d4a43b01f422d886524370b041ae4fc580fa005c7e24e0d80fa1a943538e0ca43320b490bc5910b2617fa87ac07d040e))) (q (q (ReplayFast.packedGroup 6 0x20ec66252c58c964b0e2eb830ea583162429252bf828a05d420d52bd981a0daa95dc06d0ac63b1a95cc3270f1e1ebc73f91f1a1f247c295bc1a10336107295ac2eb09694ace0cd80b9020d4ac65d8865917314abe034806b08cd4ab60f783a704a54aae39f915718d62112954c33508394a9e3088b94a2671774899447d88fa11fc5eb52a5840e0f441af52a3936a269a950c21d253f1f4c3915263802a498a94ec5890b1e1af294dc49509d14a66186875d04e14a5e2eb8f3d1c06194294ac81910260b74158876301394a4e4138ec71cfe4042948c41f1cce217c53dca7b16c2223c5de508f80da399c847528f8ec643d2946c32311a14a2e417835aa51307ec61d528784060d7a942c6d50eb21cca786c1311e194a0e3cb878f1dad4a0607d83eea08f10a48c1904707f549fe3f78884a4fb012c134527b895212ac00b4c8d991a44e293cc0fd07093e2e3f38f8aa4ef15ac3c6527581922902939c61f0c362b6a938c433098949be1e5809902414996930926497a31b545e8526d891a105a935cc7510d549a61708818a4cf15243195265834a16dc17792638026005c4e952618b6e06941778014a4bf125c6618325077a1254026838aa4bb1fa43f5804ca4b7206c40982bd0139496647a88baa4af1f9c4445255864a0efc6c4525382e20702926c0170026005400f5249864a0efc7f6524791262ec27cacca107f619547ca524180da148c2fc523f96da2dd45b88d6116a548c637086df007d169e2d3853c9c6b027471a5229a42a17ea8fec20106b547be6468ca0a3d70264093516b8d3e47f285ec3dd037e048a859c7d72179423e06d83589fdb08d441f838a9fbf18445c54e6788aa114c0364d379a6e1932717c5d71a8234de32581450ac601b25f8c43300c2130c1a082a50496089c8f581f4805b223c23b871d0d9600b2154c433111e253c4f789fb21c613146138dc5055242d40af8fde835310cc4a789ef098a37140d48f88979f17742ef89c2874b0e9456c839f15a90e961db83a5164d1a0e35e8fed0d6517ce81685f310ca218c341845a805b10cc1c9831310ee27ec4fc8a01123e24ac4f588af06d60db46e28bdb054a0d0c03181630afe00b23e1c7cf1b9e35b2315c86710c617ce3e1845a8be3295c3608c9c88a3080438843778bae2e242288b431cce2e4c2f88b95248242cc2f98bf1179e0ddc5ab8b2d08d634dc315908f162917ce85989e3115e276463689e1181e276c4f585f1172a49047338b9308a22d0c42185db0bb2007c2eb8b89156629d45198831105a47bc5ab8e2f03b607542f98481165a08b457d8007162a0ef41ab8edb083e114c8b58ecf171517ce2ed85d9003e28cc53a8ab30bae2e242288b431cce2e4c2f88b95248242cc4ed89eb13b231b44f188af23de2d5c71781d5042a2f8c41888790c563b8c3448b15165a0ef41ab835b188617cc0e951ef884611c46509139098a130c32d865d225a22e485a4e2fa16627645f18c6d13b617c45ca924108a22d0c5598a75106220a42e1882d23de1f3469b8b2d06361204862836b1cea260438e8b8d1a8e1ccc3618755171534de85989d918da17c45ca92411cce2e4c2eb8b8908a22d0c42185db0bb2007c41888291a6e11ac24a849710f2005434485bf0c562c541de91e71c5d18ae4ed89eb08520c5431588aa9a6f276c4f58b95070e34dc1de8afb162a10a418a88ab000e18aa8f7cb95108621dc5ee846b165a0e1c69b83bd15f6001c58a50b38be22e547338b930bb220a441690b32492313a859cbcf165a2fc45ab8377092a176c2ec801f092e005423583910be22e549208831216627a463688790d1216fc35986bb0be606fc2688adf06b20ec48f750b3979e2cb45f88b5706ee12542ed85d9003e125c00a85f1172a49047338b9308a22d0c8598b15076222ac56f865521bb16fc62d50b3979e2cb45f88b5706ee12542ed85d9003e125c00a83910be22e549208e67172620c48478e2f1992107c2688c4310be16f432a86bca11f2f3c59683910bb6176400f883103aa08b41ad8afb01be0ee456f4377979e2cb41c885db0bb2007c4188829070e0e241168afb075e0ee458a8adf01be0dda5e7c3910bb6176400f883107320e941d18b1515be2bec06f8bce8be317c42ed85d9003e39864148e610fde1fb400a8ecb893a42ca687c8a9108917c65ab8e671726224c2288b43084617c43cb885d13de22a45f88e671726224c4228829105a1cf491492471a1e2e325f8c5db0bb2007c1d583b5162a2bec0fc8bf08be3399c5c98b57112611445a184230bae2e242ed85d9003e070c5598a751466170c8478b8f1d96195442f89e912a617c434486a10d4618d43198015026604d42a78551058e2f622f8c82d0b8611445a18e6717262d5c44985db0bb2007c8478b8f1d9617c4211865510be27a44f788a921ba20a4443888305de12ac3f68014a1bb2cb41cf831b108a234439e86c30e162e2a765cb57211e2e3c41485c31d96221c44182ef0fda437400a4ecb91261a8435180150fde221417084a9102a2cb439e839f063614f44228ecb13b627345c650dd832e1ada847c7e1105a42fc3c786a10d463b5614780149ccf40b433d88630f7a1f0c6ff923e9cc320a485f8885034a1a8424d801497e320c45f84e5792720fe25f8c391076e0d6c06f8ade8ffb1ff4442445188a2) (ReplayFast.packedGroup 6 0x12cc9a98ddb07194c7634493a1108a4c744ec53a3a6be3444259808b1c060dfc9a9864aa7432ef45da8b7317222ebc9cfcead0a6a3eee6c88d749a2332bc37f837f1a22175c34e8fbb107a02f29cecb4327372cfc9ccc61715ad344634e8d10a7072d0c9bcc61915ad4d7e0448e03262d4cce90292cd25ea21144ed89d9115224dc6368877236e47b497d8a2314ca2a941548b4ea5f70c5421083faa5eb2e0c5a68bb517222ebc58f83150b8a4bce3648eef1d594b365c38b950c222ef28dbcb5f1d5a2d72688c37f1a223eec2ee85df26a602042564fbb8c9a192c0ce8e031a7f022c2564d11995e1bfc1bf84ab107a02f42ee85df272e4bea05ec8330c9a192c05e9396995f0dfc235850d0e7a4d7c2eb93351f764a5c0a68405028a21a49cb864b0d1232bc24784931a7e1a6c9318017235217ec8b289d1137a20dc75c91a313321f3c6884fa78d0a01b269fc6890a1a1a6c9318017270532be9af85d71f760dfc94b814d272e192c344840510d2103c0a28411266a11ac286873d259a4e6425a8065256a0b8404184f90a3a13fc03682c5195e3e9c0f1873d0ece083c69f91b725e64df497a888f13f64de298dc7cf10f54bce9688879264a4ccc4fd4caf83c61a2439e920525e61a2439e875d195d4bce979931a995f078c657820ea733175c34e864aa59b1a24235850d093e128c34d9263002e46a48d089d1137a223c96653979c0613ec0425395864a0d6a8ddd1bb16194dc62eb9370a3db47b458d5393a71e4e465d38bb517762dcc5c88baf239f1e648e7538f911a4cda9c6cb7327172b1c5745389976e2ce45908b9317622bac3e78e931b2621ea9c3cb3b07322c8a9c2cb9516ee18545de5383a35226f47e289d1111a4b36361879925994e065d58bbf172a2ddc75f8bb326ff14d470053738bae4dcc2fd537d97264dee575861716e94de643d937796be1f3c5ae5375a61e40fa9b9d30f252d4dc69b4864ea6df13e429e536d8172040296bc88d25ad4dae5db87cf17614da698785fa9f774d7c94b819d261e3eea9b3c20f058937b641c8deca6bf4d7c2319317061e177497b8016a6cb22344ea5363802e0c3a9afc2ef05c24d7a5e5cbcb166e0e4c5b04bcb97822f2a9b0c92b115221146ac8b36a6bf4d0440c535da6962d541cf8b2aa697184498cc61b16d14b9e98c934b10f227ec454884525cd4d6e352864b26b317742ef80849507005c0098a830a55134e02687ff09a60e2a9abcceb10d14c3e05a930e99d333a49aac93d10494bfe3798fa918124bfc4f89138a6a717742ef8082a6a3213426a86bca69f2e1c5bb860f17294d365c2861117254d2e75d8bbea6930c3c296801b15054d062c4852ca65b0b841778e672623162440c4fdf9fbe2df296fc61117011196034806b08c90dfe1bf92df266a005498893410db61c24996534186fe4b7c99a801505c20bbc9a05347933a1bca9a2cb5b08662c629a1cbab16462cec5848bb316ca3afc1898395086627da9a0c01d26794cfe0fe82c4a67b20642c48526a67727ec45492e8995f17ec06f8caf26732eec99bcb7519b718545c94cafa40a336c8a98caf25c5336e5d38bbd176a21e466d9126a6230dfc96f93352622005299ac1a5033a3502999c99d0ded4cc60de806ca65f06fc88452f3a5a24c5443c92f313f54c565bb861517294c4698886e526414c4604392df0bae00649889296a5bf0dfc00e931525be1b6c384932d002a052c0d2864f1c06158c292532d86660bac995c28d03c14ca625284a700294c9e5c8861315d14b8e1d28844a2a72efc5d592e322a54c9657f8ba3174a2cc47568d911bc5454e584915316c94c561bf9314a647187c56b532185de0b9c3c7531f96122ef459183af16122ecc5de8be716754c766368879254f4a9c5c3531ba5ca2ef298cc999181231b44f08879108a2ef298ac01d061e149436d870900d2160c98a9317834a0674327531580320054661814f05ce194441881e0a62712ac2548014a62317ec987c169029d4c366368eaca6172e545d98d6f16ed4bf65df8bb70f862ec21bfd2fd06fe022400c8f3d029e05a47dd5309862a33a2983c83303c220f412252fd803a4bf42ad8524a60b1b24391530397021b245bf52fd86fe1a6c97e53019cce0ef41ab52ff968617145a052fd8112007400c92fb8c9e4be60a780690a494b7e00e830ea5bb1a94327437f81160ccc96e8f3d0bae104496f86db0e121d8c3aa81e110660dfc12252f78d36192a97ad2d125e726744d486f725d946de5bb8b0917722efc5d58b9517662cec57685351d72087c07883a1236e2662978c99d13524bbc9764d7793f626744d492ed25de2dd45c98bb71aee2ec2977d2d125d54bb65d28b8b17462db429a8d74a5d71bdc75c8b1d03de2c0a96fc69b25bd4ba67728844a5cf2ed45d38eb71775134e2698818a5bf4b742eb801d25be192a902ca7b24094b965da8ba7175e2eec7568cdb1d714b8e60c8eba9f833f045da52e1974a1f3c5d152df8ab6149a96ec69b003a4b6e29285890d654b6653d8876a58b1a9496252d7976a3ae45d352d5843e1f0a153cba9151a2b245d88b0716722c8418982a6986f1b8461b52d38e4e2dc429a8b8ea5a3381c5d286c917454b3e5c98b850c262baa966c87919b61bca116c22d03c14b2e42088328e5b1cb441952c987564b1e1898be6998b)) (q (ReplayFast.packedGroup 6 0x4f4e27f84fb0bba1e4c9908bd30822194c0d293d2a8332cc41cc8b18a82f0cb466b541585161e4aa09c2c524d2201ca08c5b9002d503e3b18526a41706949054f8f9f1e2e2a963cbad16064b1c59a531f96762c8c189931ea81b0ccc10753cf905e1b949e7540b8f261e3c2b487cd186a498a762c3271d8950262088652a80f068402654058cee500e2278f76a803199c69353ff969a22ac58f53fd80262a5c30989e6871b17741c653fb87462f9a9fcc83d1bb50e3600d856b07194d7e9eb935f06fe06949fbc69b0d5649a400b53f58cda01b29f9cca116ad4d7e1bf93d7003617749af53df97024f7c5c353f18c1e2c429f7c35d06ae0f0407253ed8c1e2dca9f5cb41167e4fa63078b42a7cf2e149f2cb750c1e2e4a9f1c9e918da4d3c9f0d03526964f7e7568b7ea7bb05dc0bc835ca76702249d953db877e4e52637cc6f1e654f665a180f115ad4f5e1bf86671a4e0dfa26ac4d50d754c061929300a64f4c9c5c153d587824e529e9c5b7002d4f462148423161d4f3e05f80809fc72d3c59c8bb117763f8c58353cb8b1e4f2c29653cd9cce0d62934c2ef24d14f2e2eb90132796149a621c37f0cce310a9e5c01b07194ece04584b6a6bf13ec1c652658b1e149a1c6c38d0ca5482e044819d1c06194a621c37f1103163c296452b970a2e4c3088bba871b05b40ce814e86ff0dfc1c6852b11021bfc38493211886148499a920b27864f2a905ce2f1a820a2c202878f2413201c1624c4398860694295838d11021bfc99093c306fe4ed490585b7002e4822621c38d0a564ed46214ec5a1f20d72440c8811d8a14ac9af93cd071a0dfc39e933527861a242eb846b2026482c32887cd0b6e499420880170f26273c35f86dd234621ec4fd89a919ea4932440c52b26be0e3444093b2a79b14ac1c682ef2767404c90553a7972a4d8e30c8aeca6bf3b142eb90130c954c5e1cf88449d8b14ac1c6837f08c64c5c8908c431d8a482c2db9362a4171e343c8882d08221942762c2ef17a6020a621c64b0c9e20b420887928a5714ac905852106fe4cd41c686ff26421c242918c431d8a004c904c9cf0ec23a7600993c89887175c990846b1a82192c74e812b029e15a44ca806702d64824434878f13ae1f343f084b3096e274c6218a9f261224dc4fc8c350ec22752905c38d0a561bfc990837f2416069476280171505482e1c6852b0dfe0dfc8998a829d3b177c74e8012a247067404085df0c992a0e9da93a70a4914ae541837f071a14ac99a85d72246004c9b48f3ca2470dfc1c6852b266a175c8098651029e01a4033911b242140462eb93690c992a0e1c682ef20224d7a295c463262e4d7c29593590c963b142db912300d6482a295c4631506005c328852b105a4e9e0359210a6bf0bbc657cee124150e361bf8caf0e120e349d3935f2766148494b814d2797273c3b093c9810a275430a924ca76732bc3b093b2a78f364475653b386fe32bc384838d274e4d7c9e393c327664f029e3cc0b278a17749e053c598164e5c32553a781160b9c17093531c0644843288083080a051428f93a6a787004c2d791218bbe4482058c0b1003d4f064ea908ba116279a1c6c86326be4dcc1c653a3977a4e1c422532da71e4c526d0ce6706563682621c325077a310c1ab504d9d5a2d2418a8429209a460a98ec77107f10e366578761071934465db8b391762378c58344d3862a411a1c6cd1126be134c25b808b1c060dfc9a9838d195e1c24235931d1056192c328930f099a4cb298ecd1109a632bc1bf846b27464c74996c6890e7a1d8c3aa932d277f4d3c9ddd38f27632e0c5b9933b8c1e2e42996d3b125ea4cec43c531d86fe32bc68884d327464d7c25b808b05d60bbc9dd8d1126be134c25b808b1c060dfc9a9838d195e1c24235873d265a4ef41c883d3263a4e3499b888d269d4ef61af930f0ca14eee37f936f0e754e8e9af84b726a64e8a87fcb4921fe2bca9d8cb5116760c6c98f44d39a220e349af837f08d61cf424a84d3105220e441f93b127764d9634d9263002e004c9b291a889a732bc3b084d2a7774e8434d80170c3f004c926861113cd134e657838d1a22187c1bf84950ec61d5412084d30bba177c9dcc01f01622752269d3b5092a4d7c26983310ca2053c034852527671a6c00b44d3892a1a6c00b92c109a5187e1c6837f276620c42ee85df13aa279c020803f0716187c1e389c89cf74d2c73d53b78c222d9a9dac58309f614929d9ccaf06fe4e8e37f80bc9a230e349af8caf06fe4dcc24d935f0dfe4e8c688887f2763192c9d7ce030b4a1aca7d2cb2d1f4a2bea9d6ce6706b94e8e2ee85df26b2279c3b0924d0c223f12688c69d01790e369af8caf0e121bfc1bf8d11071a12cc04593531c064e8c434865102d64c3c0a7801b066220cc1ba93951eca38ac29253ab9dce21129d4cb4d163e0c541fd53a3a6be3444259837f26a60b841738caf0e124e8c2908523010617ec06c80d708c24e9e162806ca7474d7c68884b30116380c1bf9353071a32bc384846b0e7a4e8c41c883f06ea1944902812b261e4e549669333274e4bd29d2d34b16a94e8e657876127461a249af8d1109660bac177808b195e1bfc235873d240a4e949b7873b259a4bd443c89fb115221149d3c7631dcd4e96688837f274a32ba6e8c689254e4d2c5a08b551ba22be29d2c6ff26be) (ReplayFast.packedGroup 6 0x4f445a88b0d21fa2cf28f7d1ef21754be65a08611168542ee42283b5131d38964f593fe9c37087c7124d0fa7a251cc58640bda80202f2541c9ef1dce343a4c7cafb0c222be22a0cb4b167e2d244f087cf0d92303c67a8b42817b218c85d85410e7a2a0c3aa8763131e02f42eb8e1aa12734446c894289c374e148498b4d176a2dcc5828baf166e2e4429a87cf0d92120418d8e1b072a0e8458f910715d1424e9969385149a441c97489db13c2276445489eb181e31b487f8d1121262eb45998b1b09024132849cdd11d5a12045e24fd381e23caa6e8cb4b1606510459a40bd8e7a2a0c2a087550ec642ec4c79273212614942c493b51fa60dfc05e92af271e374435986890d3652126e8d27321264ba44f08c0f21fe3b946e88ec10c9e04ac9995093969a2ed45828baf17062cdc5c8831b1bc61b242e28fae817b1cf485d8a830a821d543b1898f24e64e3c39e90bb150615043aa8763131e49cc29285891fa60dfc05e86b30d121a6ca41830510321f346e9839121263b6205ec525276a1c2437f873d08ca374405e864f0bbe4be2939cb5117722ecc5848b3b18de0c6c10f86c92616233a4c7cfd315064dcc9394947a8a62ef234cc81109d1122e3e786c91aea35b443a803b05ae167c0c888bd131e251c34c848b19ea2bdc0038b1098d71f3c6358cf4949b50bc5638a4ca91b2cfc2388b52a903057c26552738a8214942c493b521761d543b18fd315061c2437f837f0e7a49cc957934f29021acc344869b27765212a45d33b170552169a7948529132d3458293a1290f001c58f5485a9060c1440c84e30f9a0e446e95483802a02c600980b0a9034d3c9da873d240a514c773884513b231b4a4086891ba64ef643c93bd283d520632792f90bbe192a939d273261e193c34d934f29024814a1a5481864a0ef4a2383051032469476680b30709511e77a804d070950d66e89452a77b1f3c91c5273864a511a05ed3bd072221144ec8c6d1d6a1a24327943510560ca405e50538bbe49ca05cc0b9007d3f4e54180891c063f4c8294f9d9f3a2d42a29cb4d28a64e82985cc0f2615414e0448e030a4a1624829547f90523faaa29c47116c148e65a4847116b93f4e2eb8fea9edf068c7b74f9f88ee2cf27b7c19b0c9d31be7cf8b86950742ec2a087090dfe0dfc3aa87631506175c29181851ede51fc63794530fca48e455180152346483c93191a91f8e27541d1831b09023f4a637d47f0a821bfc54190bb0ec631ba7b7c5410dfe2a0c29190bb0ec61c241bf947f0bae061463793011ede514e3c7943f29023504a298685056a0c2ca1bc6af09cd3dbe3e687e524720054907926323523f1c54f89d5062a0ebc214888d000e3dbc4fd887698df175c0c28c6f287e17eca1b8e9d80263a744e75481a8c63b3c142941298df48143e687e52472468400a920f24c646a47e38fc5139e36dc1da8c6ea8ff1504541852328fb1a7c6a08f830326201435c4a838a821bfc9da852515061e343c985890fc6414c76a53c9a792273a829c69f20a6193aa3dc42917ba2c2aa3cc0dd245106162b48184a8ef0bf4162544186360e8ca205475864a0efc1ab546580da03849144301878a004c11890a5060203ec93e52f78ad24bda993c64d0ca21a947015273906220a41c78ef528ca0102735d32724e639aaa33c3ff07f60b4c13f50bba8ce1a9c044837f110e20a485d864d0b06380c3f08f82a8cf519c34e9010a89b004c0a1944d00d951ce2198b3ca8e31f844444e8b82d63a2aa37c53513c2303c901546d87ce047aa35c535240551a65a18b2d16ae11b47d2546786fe1a74a338829110d519e34e93b50c9551964188829046e0e3a51ac1751469518e033814301060a52a30d25903e55176a2e8b2aa8bf0c6c59b4c17982e2112059c0b3007d51762368b54a8b70f441ad5459a8a2515e58a861915a550dea2a8563287e1e3c1429436a8ab1e341748792a8a750dc2fd545187320ec456a544f96923ac4599544d8ff20a143c7414982920202a25c20306ad50362e28fa8a6eb4dd4a065449856a0d72a23c35b06ba119426d86bca88b2cf423b8b248a834b0c2a0544388520ffaa20c48117cd50fe3728ed50f1d15069328540a87b1b9414487928a831504a078583061e50eea1885fa9f0704fc0a48f8300d950e68a88aa2a5030e3c1c39281007d15066c68540983330647e5543780da0a5406b8082a863192ca1886509b1b404c3b487df1b193e0e7c18080a86b4c3c1ae51bf9c1e46fa2a0d2c30a8150ce2408b2a9ecb4a5c7b29431833e4c3a2a0d4230a824dd4187542f95be185456d542d8fd6506a9bac69b1c061a7c9ba865097832f045e58b0aa1b72d3c2408b389d6f509c2408eb694c704a453190db024950ae3048980a8532d3c5d88bb716721f3c5ee4eb79d6e2d1aa13d42716613ade75b8b4aa84f2cd476b8eb2a6e3193c35a819326e150965a3847116b5508e80985270b1e192aa10cb4f08e22d8aa0fcb4b08e22d7aa0ec1ef1641506e1828818a827004c0a745418cce15027f1cb4f17762c1c59c8b63074611b47f1540d8c9640440448e02a7ef11b45ad53d787aa0d629e9c69b0b714d7e193940ca4171d842934c4385ce0b84162437f98861c249af93d70bba4f4c90584f909f60dfc2c7866d00da4fdc2ee86530822101416288112825438624f832d21c1))))) (q (q (q (ReplayFast.packedGroup 6 0x37726fdc9bb0d124b1408780bd06960dfc39e84070472503c034806b0b0616248908feb13aa272c020803f010602146c6884513b231b466f8827105e0e3c20a89df0f0e37ec34e89d29bf7341c4f2830d1031337ea4a92bb24c61f3443a44078666394a11cc2390ed21d8c38486ff13764b1408780bd06960dfc39e840719be0ccc1498e5d03c1337e34e868919be192420b8419066a0a4404093c899bf44847f5878d246e27544e589d30f9a52aa203c6ff13764b1408780bd06960dfc39e869d1832160c32493b50e561a246fd8335065a101c4ea89d31dca337c3c74dfb9832192420e828b183f37ec0364c198ca2102c3c9472b86661caa4ddc10f0c96160ca0789bb06964b1405e810f1a6e0a2c326814b0c9615a411c837f0a1a1cf460c841519ce4d7c9044c199816307c22182bf18321b9476e8ecd002930664ea89cb137a270c4cb93ab03de3062877c7e121dd26ee3b180bd258a043c69b828b0dfe1e3c3849209258a02f4087864b0ad219340a58d3705161bfc3c791a50e120d2ca5b829b181608e439e8c1f08864b0c4f289d513ae4eac4ed89d913d631b44e18083130e00cc1a589cb13aa1bfc3c787cd0dd21dac3f089d3281611e487e8c2710ea06442bf87a71376230c7da801ea58b218c05e810f264e3da432881451fd6532411c92c529720ccca61837f0a1a1cf4902869b002a0a341828415088601b42c4939390321f349c99380a99302f486894c8a9b308ac17854d796021f3c58154c9821e02f49938f691fd652e4199837f2992535620a94d3851a534634d8014a9935324a07858900d6530c962834b017a043c9938f690ca20514344823906fe143439e841f08d20c34a6294cd299f20643e68dd3072213a40df8a4ca99b2eac5dc94a9177d4c9ea61810f28454b16a5c94c3021e02f41bf93270296532480992c5002a1fbc146822b06060bc2a64d4c304721da2a63c7ef283553165da8bbb29522e9aa61c0bd21a208e437f870929721d8ca6180bd021e0ccc419834b06fe1cf4a628f691fd60ccc420869b2949531619981c307e2192ca6085491c060a6c14392c30b2e105410a8443240a531c98a94c52992532e5c7861516e153263e1949aa98f2a245628bb5177a2d845d793a10d9211ec23c8d6d0f9e01ec4d38911136a09f43c054c5a40a3b9c42289e11152303c98a94c5163a2b0c5428bad14862e3c5db8b7116be14d415488730e4d5316773884513c2303c6b6949aa98702f4087869d0666192ca608e03050e022c98354c18c9619342c194bf828a01b2a5ecb3508ee2d7aa5dcee71ba552e611c810f017a0d2c1bf873d278a1a247b491211fd627544e58083138627446c6869d13a61f3c6e9886326c9363601f804107220e641c289de847308e43aa875d1b1952de08780bd1a6e113c43454b3866a20caa55c3af1ba508e60878755017a508c8098feb0e7a0d2c3ae830f22420dfca5594b30a4e01ac10983330d3608e2a5ac395008e03c465a54b38a1a27544e58083137a27444cb86c303de0ebc37b8c0913c221149b2800d10d552ae80994aaa96316cc2db873a84731b84995823900294b0e14381e0821f043c961541da83a2c1a750cdad1d4152be5ae847716653a865b78b531d422ca2a56c1bf1cd5043e38485df0bae52b44f3810f139d52b605e85d7276a527c2928589106220b4359869b294d39664da877c8e570a4c20e434b817a0dfc193872b0696163c2fb922b21f23964762532596622d6c23b932486971cac1a5903f01c20dfc2eb9107017a52b4809852728463fac03585890d3652bc3b3820d1a561a0aa57c327002a0a3420a84410d0552b619386ff0e12148c419884721f54ee65ad879916bd337e3e68dd28c8f148c762434b8e56175c2fd80d901c2441c05e8cdf06fe52b49dc90130a4e508c7f5858906961a6c3238015060a1a0a9dcc5d70bf652b406c910720261da402594231fd61a6c9dc832703f20054146822b060610541a88268a95b036407085d7064e1cf4384852321f643e40368391082a36d41458283050e052c4ea89d1278a1a2434e936513a6374c3e7875513851cae693872a98d71b2463554ab8d3a221c89bc8290c951cae89b830e8c8f0c9c370801504720a34178841d0e56191c41954a99d722f546af54a7802a4cac76682df1031529600a8237265547265c68afb16ae2e3c8e48b2ca9472dfc57c8b551702472459554a196c24b9423b8b36a2a748148a98bbca93f052c34f864ea93b2dfc3088b8ca26f1d843848f71226d4e5e23b89dea6574cac00a5137817a0c9c1bf939722421c2429291370b121bfc359869b0d3e4ee400a828d083a078432382372595526e5b786151719526659b8b6108ee4e8289bc5250b12525a761c32708823b0c89b54978d3a1acaa4ac7e125754e5e193858308c643e438484151b6a3b140a6873905160a1c9cb4f6f9ede040205ec0bd292a514c905858f202650eaa49c82b108e524c15f8358a863404ca185495a8a60c3aa49c82b108e0d6a831d06317295246588948f8c2e2b4aa42c5d728624a5c7018089261d520e2149004a877175ca1d547397462c045ae8a571635514e3b080bca8832d742368b32a85f246c5f18e1aa8530d741ab83db01c94dce41a90a6a66735b45da4da19b424eb419489d4a397472c650532d9942312c6db530b90be) (q (ReplayFast.packedGroup 6 0x13fc00e851d1bda1af403682431022201474341dd817a13ec2ee81dd0c9533ae85d93a483bb02f427d85dd0036077467586511fd64d5a75ec521277d33ae91b81dd017a13ec2ee801b06fe19447f58ebd19d61a740b3923b2409482e636920b269d4b5634d869f002e0c14344923b09d2399c1c8934f25aa374c81a87cf29354b565a692f5290e2c123fec83b0ff9356e5958d5b15b948de34e9236a58b4fdc5a3523786fe02f40ee85dd09f613fc087865100363af491b806926ea14b27f4c83f1fd148ee34d84e7060a005a91bc521003613ec2ee86511d7a059c7f58ceb0e7a1d543b1869b002e4824a1a934ea4174ef443a5209860a139a8e7cb1303de2be20eed0d103b946d642289d918da374c43c87cf295d077605e84fb09fe043c2ee8651028a3fac00e837f03ba1a749029365060a46d4a1685890d5e494427351b5a36a1a7400e9365240a0c14286873d239e4d049c951cfa36a007434e9365240a0c141bf851d0ed201b4928915304ce138a8dac69d003a1c2428f806d22a748149b292511c01077634e81dca1df10cc6c74ecd85be0b12744d0f90829394e9af84149c030a0ca3b4dfb9082363266fcb3708ee2d8260ccb5b1a0e2cc239dc23105e11cb65c28b7916ce473c5bf440996da18545c54379a3da1f3c5d8843316b909760f78b0483bb02f427d84ff021e177432881451fd61a2427c837f0a1a1cf41bc825d0eba102419381dd083e43e422484410b12454c39687eb10320b7c39d883f18322c145b08b3708ee0e6c9734c19a2a630645e4cbc9073e0e8c57a4c19a5ce21144ed89d913d631b491f8c1916c6341c59c4c19908a276c4cd942708ee18545ab472d802e02745e041dd89fe10540ee846385ba118a0eec01d03ba0a5a204c25d0eba02f427d85dd0ca23fac27f810f06f205141bf8c190d36005c3f5840900d61624a0d84688813097405e85dd09f63fac328814509fe043c1bc875d06fe306434d80170fd6102c204806d05761cb41784c19803a083c27f84f9183201b42c4941719be1fac40c82dd05be1054415873a99bf007400b8297047e105441594b0983313fc0ee82ff08c60b120eec01717820ac420a882b065a0774a58425d817a13ec2ee86511fd613fc0878379028a0974193868906fe143439e87690d36005c1818463082a107c87c8441298a53342c4851d10321f3443a89f913d648fc81a861b16fa52a45c24bc18b5216dc40c425d817a13ec2ee86511fd613fc08783790d121a6c00b80bd09f613fc08785dd0ca2051400e801b06fe143439e8769060609742318415083e488ca6294cd18322f04a67858924a13066181873d04620bc43e688051ba60e441c282691ede046435e4bc1a99a53145e0884525ce374c4ec94af0f9e31b43c4cb5f1a0e2cd2231c28305d24c44036425d8ed20c0c286873d08120cb4209938504ba0b14036858910321f349c88dd3299e2f0212ec73d04ba099c17884e30f9a52845e08dd286f305142ee837f0e7a1c2429087550ec6147c036869b002e0a0c17f82c521f210242218d8d10820de49c243838c222e1a1bcc0990d120d2c3e6881905e21abc1bc8383024e39aa1a5d4bb10ea2ed45b98baf172227ec11cc6c9030b26a467a410f8bba3fac0c29455002d02f608782390f1202f411c8863021e0dfc28684631ed244847f5834b0d4a37ec66f434b817a043c11c850d0696218c2318f69224238041998651028a3fac1bf87610ece482c187806b0b12084ca698415183211a2700c73d13a2275c4e987610eb626f44e789c3239e007a231c37f047219241bf80bd1ca6118c11c834b0ec2482c809830f0b1244844eb89d3111e279462d900088c708e4087878910c6118a6fdcc030029363637f8832980720d470c49bb971e184c573446388c60dfc05e834b021e08e460189bb1ed2194420481451fd644843b0876724160c3c035858908d2084c60cc69b294e209c77e80e381c617ea4ddcf69224214344e889d718323da434489ba9807118c11c810f017a0dfc4348c03278a5304199923a980714347b491211fd6300c3528cdf066646d400a4cdf93a2275c60cc01f0e7a1d843ad89bd139e270c74487990a6a1f347004c039ed23fac34489bb066653524ddc75b0ece1d84890873d0dce27444e989c3132e37b496a89de88c708e408784630f13192c2c1920a88c70dfc05e8e530f1208e408780bd0ec2404c328840b0f221f84231478986fe02f4203823908c6192641a87e11109118e11c8761017a404c89089bd0ece265c3ad89c30a1a0d2c4e581ef1f96268c484899918da0214041803f0082043ca1186891fd6482c035806906fe1cf44e98cdf10ea209c41787cd071e277c10f839504a20bcc99e423984724b1408780bd06fe1924231864d1a6e52dc205844321de4812231c37f017a043c96282390c92394c3c48463224219447f5808308161e4443187e126c9118e2c18463001a494434e92048f130dfc05e810f258a08e432486ff10c61a7460c92050b064942324c40710d619246058d3713aa275c145888d21de274a324c4070c9244847f580830d3a4d92324c4070c92105c20c833505221e240408c0326c908e61bf80bd258a26ec7298689021e0d2c39e8dfb0472503c2c191210ca227544e5840b1b1a1e443e687e11ba6274a729ca210c921caa6eec82f0c92) (ReplayFast.packedGroup 6 0x1b42af89e513a6275400f89c3139e274463590baa6db282c1a5841508d64cce9d08ee7108a27644548c6d269e4c668db887723da4b647568abf150228fc1548bb0a5b32b0c5428a4305522eda964cbb1160e2eec5b18b3925922c821bccbaf160a2ed45b08b1f166e4394756434b857e11a2059d3bf01650a1e2df8684816719a4336806d0ec6220439e80b324a2083410d8327041243ec761814d158241742df84d48437086c235848f092212349d0931f1dca21144ec8c6d10ee1f348f68685258e16fc75691a284370c2c928933309ce0cb410d81b720ba10549b6828705660d2c1c7420d904e20ac4208711091a08248c740b38a561cf444087630cd219b4036820d0caa02cc98c93ed06f214fc19685dd0a0a20ca059d0f9064e082487d835d0e220e4436c86db01660d2ca05846b274221144ec8c6d27be18445ca8b8d171e1f3c96c540b864e36d41c7814d270a422ca4c53ed841a195498c940f13de27ec42f9393083e0de4196941708d6502ca0893a086f3503c4f7939310be27ec9c293ed29320de4a058ea1295d505e96f865520ba10540a6864502960acca0b86d90a15503e454940f27562ebc29a8b72a82f10541438283069627444e18085139e265c94086c90a6a2a8c9f69202a8232c8c6a58b64a81f26a445493ab28062ef29f1c2bf0831083632a882710561c441048a0b057e105423593e317622edc5dd8bbf041a4eaa9f1c46b27424f8c9d5885f27262764636940b164637145b2540b86f221daa01cbaf1aea2ed29a4c5dd002e052c3294881a692500c44080bca8071d540ee54018fde22220eec0bd0b1e4d240ee852ca7ef2d842198b1ea7df2d0c760c61315ad0d2e1a5824083bb02f42c7934922a602f433581dc9bf73b047ce437f813251b2106c7cf226107766fd945309f6077410685dd0ca6006c05e816d029e064c1bf8947111147be57d8b8d171e2cb410f9304841b37eca2984fb0bba0774329801b017a05b40a781932692007438486ff06fe1cf43b1820d17a6251e40286ba841b194c0b6814f0326021c2c7806d0caa0a644a3830b09d208341624947a40a14ac4a392f923de4e9296fc8310c864172743d0f9064e50a26fdd34903ba02f42c7837f0ec21d8c6fd8525110e007441e90eb25aa090c0b6814b002e01b43f782ff1d0d37ee9a481dd017a163c9da852500361774329816d00da37eca0192de9bf71c2487c832727de37ea96fd349017a163c9da81dd0a4a1774329816d00da1d8c1bf92df240a0c2c9289333043639aa9f6c9a7181e27ac4f093ab27462c7c87e8b60a7a72be410f8b2aa7272ee458e90fd16bd4cce185925109ce138c0df83eaa5bf4d2437f93b5017a163c0ee85250bba194c0b6806d282a1d8c384837f0e7a14ac9c993330f9a4c6496f8baf0c222dfa96fd2df181e27849d593b7a7da2e0a98ccb9126322de296fd2df1b5a4edc5b952dfa5be2ed29ded3050e4e14d45b85333817a163c0ee85dd0ca605b4036814b09f219541bf873d277a4f2400b828305e20b1410a841f10be27bc4d488a927562ebc9998bbca79316fc9e953bd90220bfca0853938b1e01b41859251295a139a744cec5064e0acc744538196022ecca579006a6eb1b0467a52d58fda2222948c79916b5482e8da8788a3c70c2c92882c483bb02f42c781dd2692454e3b0852c9d9b0ad43c94ebda4a2106231fcb3f15ee2dbc5948e1b16a50d2e1728ecc83bb02f433581dc866f1fbc8f1420d9cce08341e38e6a841b210419b41dda69202f42c7852d03ba380405e86ab0b1e19b403682ff10321fac174863f0d3a1ab49a486890caa0dfc39e87090ec60b141068ebd25aa14ac230920b13d24a42106c0bd0b1e19b403681dd1c020bfc355881905d21c2416287630fd61f3431f869d0d3e0074344873d22a60834224834b27094d2633380bc9fd740e44f7463f83ba02f431f84ff28aa38020eed401017b02f42ee84fb03ba192a28fd2d10a3d3d6641c8f589c031a6c34f80168e5b0c9c419451f933a26a437992ec88c72e3c99e8b80841b1c2428f92511c0201b20eec863017a0774106869f0ec213ec2ee846326921942231c4fb2875083605e84fb09fe1a7c34d801728aa0dfc0ee93730eb61d9c3b085dd0a1a1cf43288145041a3fac35784630e5a4d3c9afd15f27cd1cb63578305037e20643e69381264e1cb49abd2f5267b183c3098adaa64f2db45c593118c2e2b8a97acb6925d7187456f472d8e5a2e02973cb6d16fa1874571516595f62e346f18b2c88c7118c1f884ff003a006c286851d0bf637b4036916505fe070440c91070f9a083c1539381058a223c20f8b5b16be2c9c5ae8af5161e1e641ca831313ed457e447913b96aa2d5c6bbc60f16a5083605e869f0d36005c0ee84fb0bba19440a2846306fe4dcc27f94550eb61d843b38689003a143439e8feb0d5e44ec296806b041a35dc8af8327197e105420f94cd264a528c8e4860f16e252a45ba515f87e211a420a832d22be4d0c1534d77a5a20c146958819269e1f346bb8874a2bf0fc49688311065a0a9c99292eb294647248af8998a2770fc427f801b0a1a14742fd8ded00da0bfc14188190f9a45940e09107054e4e04978913aa2cb49448b2923b905610527f5c4fb0bba19440a2869f0d36005c3b08feb26821af291bc8750f9e1e227f5c75b0ece))) (q (q (ReplayFast.packedGroup 6 0x51408d92511fba3f141bc832717be086c49f848f29a13f16196926c86f349440a28379034a123c7e285d72456194479e80170add3f16344873d1f893f769df86b286f3138c27381b907d5046e0a2873d02360de419390f9043624fca69841a86f31a2490281450f2e0de41968fdd082e24fc870846b294a4ccc9158f3c9fbb01f40ba90991f8b482c9a74379a40a0de466f8ee7108a46d44ed8bbf16ca2c8c4f58bda99bf337c5de411b9016046c1938ec527ba05bc35c4c9fa45635021bcd205263e4b2464f8378823748140a293bf0c9a3504414811a9a23209c3b186412836129c25184a500264d6a320c827214d102e2b79120869f142c041402180421d8c05988810e7a1c447ee8201069e12942518493094e102c9e18c0a8817159400f434f91021c447ee820104120c9c01080b30c8243e4220834f0166102c20e82971a224d4c2c08650881705340a5840b0aca3f1441e8e19288d3f163b1873d0486007c3f7808305e2157c4088ab0803f005c8d48aa323463f147e391a113a2273c3648893262e51bc00f4641864e086c20a814d028a0a5c2b2806d26a6020c2af86409fbb220438880210ec602cc5058fdd04164b54a0552dd86262c44a358aeea5ab082c00c8a0b25aa12942518493080a4d6c04e92dd0fda169440c52d583aa0ccc20e814502960d2c9fa80150d4a4b529fac7ef060a0bc27eec763141602cc15f81ff22523f742b293f526b711ac2528493094e50122b2c56526b5501655191a31f8a3f1c54f91a923420e8c1899404a7eb282c34e93f4a8371a9460d54178c2e2a5aa07cb750a6a2e4a320c5290a15008644087110042503c32054118fda2062320d3bf0ec6282c05982b9057e07fc6538641225212942538fc4804322043888021281f08249df4021804202caa05c333083610540a284a509264ca4036809d0fda16f440c4641941643cc32093f480431d8c505869d277e0ae415f81ff22523f7477293f508d6129424984a7194e46a47e391a3153e46845518017004250164498be6a7eb10544158886a7c7501443152c7889e19da059d0d1016546d677391b5297a4b1a9cbc21f1bc60c4c6089088a2530cd489452c7a58e2c72643cc8710ed39ae05f884101f639aa9b2d22b0bfd4aee2ee864d0c9605142af806c9d3b195442d4c6b8caa1524325463d829a302c82e93be86ff48ac2fc40b391021d8c05986d7277642741bf92630d3e1b5c9dd909d24c631ac36b93bb213a498c0a5863d0e564aea31ec46b09421244902931e86ff02cc36b909d27761d8c440837f1d3a4fb40a581a503461cac1209365064e36d4388905d0c794d960d292bb8e2243ce50593e304153a761bf80b30dae42743b188810e7a43cc1938711041208041208e9d034a068c49f863d889643e41a792bb0ac60e144028595108218f44194e9d8dae42749dd80171d3943ce36b909d277629bc5f5878f0f9a1a7c344801500262a7c9b294ab132d0dfe05986d7213a4eec3b188810e7a43cc9f6837f18d70c9c388820904024e5a1bfc6d7277642749f6871102961b5c0f18a0b17d61e4c9fa8563041601b4a0583330e564afc71792b7094212440cb837f18d5502e50593f5041601b4199817908354fd615f81ff08360cd44ea53ed80263f12879c0b30dae220487987110412080419386d7213a4eec0589397a72e17742ef8080a72f052c6798d370ca621042b184a121d543ce05986d7213a4eec879888d16ea46a40a58c790c362e12879c0b30dae42749dd876311021cf487940b1802a005c05850f38dae1c44750921f13c2303c5058beb0f1e1e4c3e6913108d643cc9cb814b27c320c420e539794164e5c879ca0b23460054009924d0416265c4e78535057e1c9c20a821f065a43ca84ec7e52139398e9908e62a77f19a49fa53bb8ad21f8c3c6539782964f8c8b5536d9fce1072059d38501661a24440873d26322ebc5b98bb517221f3c6d68c0f13fa21d475093baa697175c2fc5209891e482298cce7b1d43175c750520ba7764ec490f89d92416526a90fc98f108a4d2c1d78b12a41731b443a87cf20690fbe19385d70032053460580d907de19bc85dc2091d8942de461891305f502ce0598ec38bae2204750c6670bf138ce90f87110412080439c855f13a915962b280849a2b159400b4d119c664a5264fcee7275627644548c6d26310fbe329858521f2086e6da841b05ce0a5a059d3bf016508364468d10816702cc605876311021cf41f786b30b8216fc1068e09028a01b410d82091d8508369288829041a52fc326448b89163ab2635cbaf17062c145b98b1f166e2ba44e9c3950626087c64f43ef8166302c3b188810e7a274c08d8327270a1cf43b1888118d633ac4ec8c6d07de11ac9f04c6ba43e20cc38885dd040227521f7c73d0ec633ac4f08c0f110231ac1f78387071e0f0408081950d6d31ae635949b206a1f3c75689fb135235b48f7861127a531ae63588330e221774100939713c931ae36c86db216e11dc4f2411b8e7a4ccc235811b065a4e14635949882374e149d8873d275627846078c6b02360fbe10a949b1ada40d208dc387071e0fbc08d86b698d74eac4ec8c6d1dce22a498c89e1181e344490594af10e647bc9de8d151d4200e45618b71166a2d7c58e802d19e9274e6058827105220ac388864b0c9a05149b682090402) (ReplayFast.packedGroup 6 0x166443a8d9128054ce64e689a6a4ef0cb42eb93390c7a49dc3f187e527da052c82e8c9ea4ef3b744ea86e324ed4ce6250849f27da15a43f194090f213b7637283331db918f619a863ca66727bc1548c1388f2304a98fc91f055114e63ec85390e414c66250849f27d93f567ea8bd524154c3604687689c5f48ac717530b85124cfa974ce3300d94b5604980950991370e6e186f69f8f004c7e352cd9cfe3e9a965c611156549b687c832722ab105c20a814522a90b3646d8c35059a0b5c128521f8f5e22048a7520b8f4a10d442e4a458dc629128dac21d0fb6455a8bdc57f0de54556145806ca29f1ebc2b191498cd21652890c9e3115e276c4f58437229e217a7a2c9eb13361e8c7a2922ca1cf00ec01c8724a1c319ac785509388764522847c6b30f624efa6cdc73d0a1a366c0ee4f43856645ea609d14b1825145e28b87a30de5154e2cd85528b3321d44fc89b513d627ec4ce8daf224e3ae46af8c330af60aac0b285991e86154a826c99b13d645527fcc1931ee7059c0e04f638626260278fc8810bf139ae3ec8f1e9bb707bc8934c6b936a27ac6f88c6b1865370e2f683489ac310cc6b043b7876a0edc5684dc196921f3c5a54d3181121a7c7044be7937227f2046c08d179f1ef469849df912e26024e4c0fb007d26565598a75119910ae0b6865287031e5c6e1437b96220e6459440b396260e64595408d816602f404686d70f560dec5de83810e22082410092110ac601b471992a687032efc5a88b770ec61eac36b80bd16460c542148711177a2c2459183af27761cf40f18a0b06821e3c65c88050fca276c93188450d3e188490291e715d90dee04687ab0dae02cc05e842b0e22082410092110ac615ac0368e3306f627542ef832b02860354735883286f702f4215808d0f561b5c388820901660804908856300da38cc3b1873d132a4be44c782010dae08243d592110ac615ac03689df064a0dec1c883b5077227242ef86d70f5648442b1806d01aa050c1928ddb017e0e0407d8bcf15b527264f2908f1391277e1929205111a0ef473389d701aa0d621bdc6d7064a08243d582012422158c036856b108a276463689df226221e43e686890f1e28f4a319353010619346ed80d502f202fc1bd835893bf0c9436b87ab2422158c036856b277611ac23889df028603542ef80bf1bb62f3c1bd93cd29192f3e36b87ab24224eec5e78dda93bf02044ef4bcf864a158c036856b22d6277c0a180d5017e0dec1ac861508aa2d5a4efc9e501060ef4a234995a42215ac4ca884113be2f3c5f389970bbe37025f3c48106360e8c9c78be6979f2f3c6e089c29c67175c71949dfa1ce37044ef4e3381c24d926e8c1430c9926564ca85df06564b2a215c0bd08562dcc5c8860f1d422e0a6e1c93913f60fe443b82751bb110ae059808d0f561d8c05e873d271e29cc2a08dd10dae10ac6e14df588520c541fc4dd19d42487a6e1d131000e2a0a539cb3f0c2a2d0a295c3af07722b4a215c7cd14e50236046842b270a4ce44468b7317222b1c3078ae909162e0a215c42b270906b60d68bee885710ac99c448b8bae199c883442b811a02cc05e873d0916291c5448ac5175e2ed45b98b4d0f9e1b249d08b911b5a269c60789eb136a27f443a8fb50d1210ac5a68ac51512291c42f885d0caa1e5c2bf87a11e3a19845c185d718f217fc32580d91c6510ae215842d07e63dcc78e448b817a4c62106cb0315ee1f3c6d68afa817b1c140ee408d8ec602cc39e808d041a1c1405e420d8e7a02cc3b1848b011a4e1499c934b0419122e312848b159a293c5d98bbd16a22efc5dc8b0916460c5421483af182e21144ed89eb1972273445591831ec617947f0857f0da5122e312852b15922ec45dd8b4f176e2c1c59090930f9e0ebc1b0848b108914aea44852b15072c4430a8b14891727844ec8c0f18da122a295c52b189e23161d7854195ee185457d452b8a560d8431289db13c2276445489eb197224dc6078c6d0a8222ac8c1857f1506231454c8b030f9e122e6db848a918b10a418a80071ec60ebc7568c3510f232cc6318fe115862a14462452ba5d2276c4f089d9115227ac6078c6d21fe14ac58e8b1b1616378c577452b8a562a0e5808a83175914ae6e887cf209a2f740038af0811b023433392cd0a5608364468baf176a2dcc58f8b4d17061f3c18a820d1163269c6d68b90841b2734047c5c51721023632a808d177a2d445df8b09164622ac1d78dca811b02345d88bbb169e2edc5838b21011e0ebc6e18eac811b19540468baf176a4ffc5828b1f169a27a4003930c811b02341b086550c4a083462788b1075e2bdc30d866715f122c6588861b0cce2c4a106c20d0972276c4f089d9115227ac6078c6d10be22c45808bad16362d24541c007209922c64588a9d09162c72458c429154a122c5a5420d95064c2a046c6551162199c96691bf1bea3b94106888d135e2ec45838b3921b602326fad1bf175e2ed45828b1f166e2d341ca8de3043e12046fa48b191622d445df8b231ff24e8a458d09321c24ba45d78bb5163e2cdc5a687cf085222c2870c9db13c227644f58c0f18da217c87f947b085247b2853d2511f891bf620d87852242194441885dd0bae106c14993c086f334dc32788310f0a106a08dc2b7082902ce05987070e0a1bf43d587630f821efc66e880d1016)) (q (ReplayFast.packedGroup 6 0xc06180808d10e719ac431880b10e632da657c66b219d0c066bd808c851f06947bc426986261b040f783951bc6074e37e89a682330b9c20b408d811a38cc5d38baf0d82038c39e920517760a3c0e986890d361a7c5c893ed058e0c143b48b730c1e14d45c18caf176a4e44a0187990f9e143c4d38c0f133626d44fe91270efa21ec0f1829f038e11ac78f8b4d09022cdc1e2830104624294274826902323a9a78fca89148e0fc4220827d163e244400585d10632233a657cb730d3e1a6c9f6819124a232bc9c548b7862a23420e9c28f083e38cc5dd80e3240a02345d38baf0d822b14523873d0c4a2dcc78f8bb50f321f3c83881b703a62d3445b8b830cce2e449c88dad0a1a269c84c89b5261e411a0e9c44324a24efc0e950719c662ebc78f8bb5011a2e9c5dd80e3240a0a3c5b9841f158a291c39e86251f762d3445b8b830cce1ada823c77b0a92193a45bc7cf0f321b0428a91c125ae14cc2988999181230b44f8877b0efa218413b86610cbe22da7ddc44324a24efc7404f1f81c64814719828f16e63c7ca454f618ab63d842ca428f81c648140468e33051e1a6c34f93ed060a1da45b993a32715115e18287e523ad0a3e07184571c662eec902808d174e2ebc39e8769051e2ed43cc87cf1deb2dcc33385d7174e2ebc360864b0a922e443bd92a31b590a3e18693a30096199c2eb92f722660a3c32694231de9360e3258d830c9d3d8640085b893970a0c20a445781c638cc5c19205011a1da45b9830d2746115a147c30d03220a3c63e89cb198606f41bd806c9c6738cc7b08f658ce240b47858863196e37fc0b5929721313d869c780e2995f0c343f291d70cce0f7435e8a5b09d2202c6574f1f832231e49288e6702d6119c73f93689deb3f9c84c4e339c663484071889127493b862e28b2a9c67038c446934c9b9f39fc3f28ee09b37494424784e68dfb266c65c8f6113010dee1e8820304d1038e071837b116219c46cd86fd1eca4d2a6c5cd8b2965366e07188b10ce2175c046864b20264d9237ec671219d166680a864a811f023c477437ba1c2038a0eec4210756130a071c08d0e7a189407181dd06f62e9c99f8bba86f70774071808d0e7a189499b837b25c2373c976437ba936166430a837a82bf057c8b8437b971e28cc559837a8b3328ac5558b7106f71f3c43a85991f750b5e197917483bb4c341bd80e3175e02345d386c1116207745a682d713f626746e842d790ea21e47fe8eb10f9a11ac5b082d7166d0dee046840911620dec4fd899d0cce526c3608d9a86f70774071837b261a21e423588750f9a18545a18ffd1d622d5c16b8bc483bb22c404685d70cce4d2c0ee901320e239fa1bdc8b101c64c341bd8b6f0d82199c37e89fb133a366e6cd934a8dfb2cfc43a88791d621f34235948d05ae2ca21bdd30d11621bf45b786c10e7a06441bd884513b6266c6e8cd9b1d410dee58883ab06f62d4c196848d119b49448aa46fd8bae47cc91586fd0f5e3c7a37ed22b24da47c403684111c661bf40ee48b19cf64ec216bc3c5061a064427484e3037a06dc0df806d259a012c15f85bf04d208c477a428f832207de18683d11cce138a0c8c5c1243d038e046873d0c4a038c5d38b7303ee2ed40c88b83175e1f3c5dd8b731ba222c20c8cbaf176a1f3c5d38bbb0f322b14544851523824b9475c937f0b3e06444cc88cd134a0b5c6b641f781c62eec0468ba7175e1b04344930d2742175c9748b1f03ee2d3418a92772456327c899864b0256158c2b4806d027e050c9f689d50fca0c0c14794d9281611ac3cb9046a4ef1a24a1d41f7963e2eec5628a89148e1a2439e8e2f0f620c2493b93c303ee2cdc221831316c2337c5e582a926c223bc3048b90a5d34e842eb8689011a50d491591330c96508c2b192e8a86b4c3434493a1286a50ee3d89368a86b47cc71753a181c64ec2847c80b211d4dc68ab82d710ed47ce3d893a083ef0a2c89481f713a9038e0468409266e39ec07185d7011a4b443448ea103ba37dc6cd90130f2e202c00e8c0913e2216c32a93c526e1406e3d2901a9ba327ac4cd85d70bc21a243cc8c6b21561f3c3ea8abf150247cc5b740e381c61ec440586891fb9038e07188810d1237442eb922b193e192c2b18739213150b67c88d52a8171b949dd9409a81600526e8c0e311021a248a793bf00da50242ef8dd0a8131a249df91331102453c036908b28121b949dd943f03621adaa05c7e5287d038e34480e31cf64da62eb806b0cce31e4899947d26d107de0fb82890589502640286b2a7470f747efc1bf09d527965a48ca116b9272e0db8c7c81c71a24071880b13871ec473f8145277e0de4439c1710d71038e344808d01c621cc717806b0bae4f0c333947d18164bdc9d189bc90e702340718fde84cf158c51040e3a61a39ec2eb85e10d124f0c39e86250cce31e497b8c0b1a6e05140a5829b27424e8c4e180331292272c4e7898713ae038c4f283ab1b9621ca071c6670bae4e84184828b1102453c22191e304ce13ac0df80e290e71b0461383ab1b8a1e8c42286d313c244846078873032211e43908cf50b3e2332a02c46b08394f0e371856b277642749a453c1828a194a8f8c32723e201b29d1c6e5213a00528a7c5c1229d4e8622483090516080c16246fd864e43e437e53658bae19c42fc533f975e2ed43e78ac5148e) (ReplayFast.packedGroup 6 0x2eec64f8d11166e2e4429a89e524062d844d38cb91c4a4fb424e928d110e2004413871103c60dfc58f839518a138963f7849b111135e629a89e49a2320f4675888709564fb2675c83d0952221a64fc3ef17762ebc04681fd017a1c1c5da86c90bae2dcc3b18b050112506c9728b91104e20f432a86730a6a2cdc66e92030e22269c1bf8e24979f2cdc4f2ce1b1822480a383c7e1182a22221f7c1fd011a2794320869d07dd19063de93e287df07f44f2808d09461d8c5e783ef003f007c01087bf19ba200456081451112220c9ad9329105643e4825401f811a128c3b1873d104e1b6436d86411c3230342498013003d0fbe39e808d03fa1d8c4f284a307de2f3c3f6941b111242fc413882b08d6124c0108ceb0f2e1c1c66e89db028a27ac326865527ba216c9644bcf8dae1f843d590f127861e3c5e7829301623036253863d01010fbe64f93e3011a327c60684a30ec61cf401086db1a2219046bc83ef09261294253801e993f1f0466e8145193d35e60468c0d0db21b6c68883ef0109303636b87e10f561e3c1458e2e979f1b5c9dd49e5811a1a740fe8bcf03fa1d8c05e808d0e7a303444388271112200440288070e223a849a688890fda1f843f787cd107a20a47c193bf13ca35e415f902693cb195467589db13c227646078be323de279431f4f838c9a1ae40c98167282527964f590351b5a2792706c66718f2426435c8caf83264c3a1bfc20906fd303604681fd017a30546068caf093a126c70685dd0bbe39848454e0d9af21acc32585c10b7e4e2a6bcd3bf0cda19a43e0830b194e35e2657c0bd182a11ac3b1873d19d627844ec8c0f17c632bc31f8615074532be41e84ab095232ba6f3cb4127a63b8c59543a39f4a2bec1d18b2c995f506c441924d0026468c00a80170f9a27446d689ce982b1f843d584cc981b07f45f0c0bd1d4115966a09099033a4c3a266c6d726421e3c51e871083fb133465781fc885716442fc41fd811a1a74a018bbb099a2e9c5d7808d03fa124c21541fda80602345dd8baf174e07f4215c8871c1a382a0fed403011a133425184a5094e4fb43f6941b217e2e44413882b03fa4eda130c569290e10ac5f041fd9722023425284a727da2cdc60a8c0d06262c7c3338c0b1a82192c2b28145080a156c03681fd06ae0fb413092c2981b2ed404684a5094e4fb42cb846b17762e9c5d7873d181a302c6a0864b0aca051420284110ab601b46f381fd260e4b0c13083569bcf2eec5d38bb50f322c7c9fb8bcb298a2904286916c982b15a48384c0d8f322cdc3608ac51512291c32a866f1be246f44f789f30b9e267448f892b115e305460691270722078c87d4c0d96c22cdc5628a47163e4fdc5e58de7203213141a180a303023032266c08d099a1a74257c08d0cd612ba3dcc7e10f5a1ee444144cda8062ebc5d386c1011a1cf45dd8f8317224f2c5c185c5099a1a74706c8871052514a266cb4d1776126424e849b166e4fb4706831b0fda506c47788d1217e209c41589ef133216fc9a59487176a1e646f89127230619540f18b1f0c9a4c3c26653cba80602345c88bbb174e2ebc2eb93cb0d3a514e360888928ee1f84a2989a6a79702347c19403093a126c70690110cce4b9288cc31b08524462808d3cb2021521e73f93ba9f07500c5dd8b4d175e2e9c360808d16c21a745c88f8317061714a43888928ee221c3f089a71052514ea298bb4a90f108c23592e9166e0c6c477893913de0fec6af8ca102562ed432a87e1217e19327c1c08d0d3a500c5dd8ba70e7a175c3338c791f06192c5da90130f323bd43e6947d91120674972547b9c362cdaa3bc73d11121f3467a8b72a5d320f425584a928364fb2906c42313d624dc89c83f90f2e3f6a7c1c7e1169a2eec5b084231112220c974846b104e20f473f878f0f1a4c8459b920d04ea15ac7c1831b07f2195449e89f310bd51be18d8980a8db18545b64a7793b22f8c4f08c0f13b60e8c10f831b14ed518e2358888a8a731ac3e68888a88f4a34972543b875e299aa1ac0f508b94d9600a80171379128e2519364a80739ec04685d70d3a1666333859886d31c941b488d09837306c41e9390a7eb2d9c5b48b110b8a22da9d0cb7f16f24dd45b353918112022c3f684ad111135e6a0980171af112be9c88829095d4e46441938f9002218a9c5cd150add4da641e941b26d14dfe2548884a6d320f444188870fde12ac8d45365907a221a2f6c5ed0ded4d8657f8b5b1c362cc29a5c69d0cda4cfe0de86b8a61b0f7427452e98ce64ba28d5c83d23554bde9e8885ca5d3175c326813f20214b962eb864d261e17fa96bc5050a7d4836034806b24191ee63dc92d6821f1b8c2b5810ea5af19dc43152cd8f1e20bc20e47b980ce1f8441387b9056a2192951c49b27e94836a4a920d00d94a3624e86a7111129162ee8a449f0720a443f883d1f06193293bc4a72652005c00989e6a41b209c2b1920c9f073e0c20884ac92a32544756521f9fce4a5a8f9c28b225145d617281db048d3c9e7808f26a2ab037481f50a596ba0eac58d5071942238ba823c3991ab13de614981e09e3f37fc431408d811a4e12719cf5f251a2262133c7af04cd232e19992c2860314dc46540e38666106a046c0e31c662ebc04683011a421a2439e8b610cd62e446578b4d08e23c2c90387cf10f627ec4d48dad16e5)))) (q (q (ReplayFast.packedGroup 6 0x49c35d910903421a62946c6c10ece483c93dd11515f62de456f8b15062a10a41d68d8ea4bf23444cc8c48a41f0f243b38099037e049c09486b701f619b4073520d8d8202641ea8e672082436c8e291df95b62bdc5b38b69165203c42e2831b043e41a48ef51c5a22a45ee9758b78a22b183c30b8adca1b706fc093910903421392820c839197515968208afa804300842eb86670d6617e4405888080431594010801f0ec21cf486d8b4917462ecc5d68b7f16de2ec45ae8515111e108ca5450db803e1d842b280210e7a423c9f2911516e22ddc5a98b3f21b62db288ad08f25a244545d58b8b16b62f3c97694250b8a14d444789a71c6e260288ad08f222a183c5c7516b93de217288ac7990c1e2d5c5ca8b431f064042847cb8516aa2d045c08b7d170e284484750db97c2423e3cc9011911e475275bc88f16b5331e75b8cc69d7314549774e0d96822e045958b7d15f22c4c3cc9118998f2da45c98b8f16f22e2c7c1851523de340c75c45658042007c3b387610e7a15946578e0d172a2e345b48b93171e2de45c58f830f32145475c851f133226dc4d28c3323de35b42a48839079208541c283871062331a706d0111c1932be2eb866718f21adc65785faa0233adc8bd883925a2404457b8b7116ce2cfc5b685c521b60c5484750db8f3220e446889991a12423e65d8b10a0234b448088cf5134e266c307883917022df48938cbb239d40463078a109d6f4b448789273211e445486d8cf5134e303c4cd8eb719d6171428a916b119d33aea198b408acb1cf400f87610ece00842b28ceb202145ee5c2916d8c1e2dd2808d2d120222e345b48b93171e2de45c58f830f3214543798999134a47bc24a84972499404623592d1202243c433a50119072125424b925f241e46a400a8013002e2a7c4f389cf137a274418a85c50a2a1e647d445658ec2199c63c8565033a4042878d2d124e6423c878911595ee2dc45b38b3f1652171488a8de2a1e333d44d78c0f125e27f443d860f21e145ae598831b168d43c65a08b2b27a60c6c1b98609119d423e5088be11b821f3c2e28535160643c459a4f83972a1f3c5c74e0d96fe183c5b74ceb804233aa688d2d119ea269c607899b13fa21dc9ef85151d7533ae00f8c612765327e8f68b2297c32dc43e78b76979f4b845d54a1197021f3c5c3461f925626a430f47c7969e2dd45838b631af22ce2256d24d002a004c00b89cf0c1e279a010c01f106a220c4008881193e007c41a88830fde1f34a0d8efb0ec21cf401084ad26d212ac989927b2346493400989cf137a27444f385350a2a4712256c8050fde12b43dcc1970d7519d69688b49175a34445d8461f99ea18fa266cb5516ce2cac6bc8af88043127401091a3249a00540098017139e26f44e889e703cf14d43cc91c0803f02340f387b9003d02f615c82bf09cd007e0f3808d0fc2220c444883d003e383405e8a10803f02340f387e11112007c8478881099a1da200fd3b1011a007c0f387e1217e220c41382610a521d8c4448191211e14b49908a450c3e19d43088b9311262d5a33acb8511262d5230fc7e1251a50fc30f44af8f8e19d443141e7895e2f3c046801f03ce33ac7c18be10ed1327e64f8ef4a1f718445a04ceba6d2224c6754f83979e02343b18e0d8bae199c32590131c1a4e4477a87ef100a3e0a77aca111111383633385d71c4a511c40287ed1f0534465d18b7f171a2dbc6888b3299d720f468d8ceb110e506c25591a09a231e6428a831b28192f3e73d81e7975e2ed43648ef503ce1da4582808d17222ebc05e8b730a6a2f3c64fc8051c192f3e5a68bcf1106222459b882708d6159410f9203245626bc3e0892f0e223b8c1048c81872a2c7a0f3cef5160a02345c88baf0d922eec5a6873d1706171464f8ba703ce1f343f68d11166e0c6c64041e78f321b245628a47179e222459b846b0636087c4e688cf1252269c60483732542333462380f501e6079c22e4c9f811a2e445d78b4d0e7a02f45b98535193e344459b90f1863642667d792029deb02345c88baf0d922eec5a6873d0ec62dcc5d3879921322e0c2eb866718f23bd432587cd202651f284cc5350b8a14548e08fa90f9a0c6c5e78b36998f192c6638652a11724e41fd5073893612749f6507184121c42813cbad16be2cd470d8b029d3b081c9ed4d3f96be0e7c59a4d1d811234fa60dc57b22f5303658c86c11635284633385648c834efc8b5864a87df50fca26808286ff15a450841fd87a24f32010c49b093a46a200fc08d0d3a02340fe837f0c820fbc3b184a30042007c36b87e10f563032010c1fd07de2dcc5d7808d06fe2e4429a864109462cdc5dd8763160a1fb4a0d90bf104e09845da80210d921e5c66e9203028a269c32689eb1d39303687893c30f1e4fb41498c0c86ff023434e837e979f20f4974888486ff0fbc5a681fd16e61d8c5828baf011a0dfc3dc8d1d18362ed45b08b911a221b2429a8bce86ff0fbc1bf8b83169a07f45b98763160a2ebc05e808d0e7a2eec5c885350b8a327c6888b370636087c8138b611c4a4fb494687cd0fc24ef499c8bb4a04f2cdc18d8baf13ca1c1c23686bf0d9224a45da87e12419327e5a687ed2836222441e8c15166e2ed418d821f0d9227348394707a8f62eba1bfcf6507de2ebc04681fd017a1c1c5da86c90bae2d345b98763160a) (q (ReplayFast.packedGroup 6 0x29c45898b2b19d62e045088add08523a4c1cb8929125632e449b89cd13f634bc6288df50b9e21ec0e382790d2a1a5c5ec4a51802e493400a93fc829f007c0a78a51172641b49bd4a51803e3cbc0a78b2117262e145d88381003e37cc5289067a5ea358a528cb6316720e4c5a784210b8a2edc52886c915d64f8c3e3414f8702053c9b4801f261e41b49ce84cd899a409e5ab861f95b2185c5a944cd99c2012c6bc90631c42419c4959469099a171430f8b3306364e026bcc20707b243dc139826f0606091a30fce211af2419c495928d1aca409c31f882115e21f3c3a4861ea0cf11c44478423129e27bc4fd84c3227221dc179879720cd35e65738ad515b62b443648d78899b223c5bf84cd142231cc8ea879719f541b61ed88509fef41b45c34f738d723dcc327414f8702007c797814e9ac71b5c3d5870b0e1a4ed47fb4a51862a352448d891f11a21b245dc941f25b1053e00f9369237e4fd45288b49147e2a0455f8b7f16ba2c6c5d98b3327a211b49aa85c507260aa46b18ae511de247c07486bf068621240608829029e4fc29fad1bf16f22d0c5198ab314ea2cb45ab8b15172a4f44236935507260aa456f892b1f4a4f8e1f1885094a32124413882927c64fc472f92b3029e29449c58b54829f21441f18099024206ec0da8cdd029e1c2c00d93b51a4e192a9f8c829104e193432993bf276a4c0e3e0870a899b4c0c2664a5194a24f2c5958a1f154229845928b3b16162b54706c4711c194f8e41488270f564bd46c1870b0e1a14945058beaa7974eec1ce8ad294a346fc5288b4116a22c34592914315ad29469e893e314a2287c5508a6116762c2c9e58ad494a311b42e28a131aca24a465c89cd1a922c72509cad315da284c52a8a9515ce294415453e3945e2abc5388b8716262caca2e8add01e2358a9e6cc3d19ba4ede15c881ca61f1b5c3d5870b0e1a4ed4104820124214bd636b87ab0e161c349da820503f64842964d3b50e154a3649588ef0d92409a877d455147a1e4a1c0c38127cd358e18d83931ac506a649581a89c1b108c18a93549acb0c6c1ce8d6487034c3c1c88e0d07020f241ea83df07c249ec8df8e071b1e4fba703d33d1719363e360933d16d22c546c78afa8bdb184c5724381870220e400f884887034c3c706839107022d245a38b3d0d824fbc1ed83e3161a46fc57990ef167d0e069878e0d07224a345d18b5d16662e34236831b0b8a0e046038ae507b60f8c2f68bfd1766343433a4381884624a449589eb13021afc7038d0d1766223c1c0885ca51b4c3c7068391251a28ec53e8abb16b62cc45c5846d24f60f6c1f18b1915fe2db470d85351256279415492d11a1a2eaa93dd27b17154a369878e0d0d824a345ab842325ea0f6c1f192c916d14a363608e0d0b8a4cf41ed83e3237e2604494860f0c7d38365bf8b7d1c1a0f241ea83df07c246fc5b389b325862de2706c01f1e5e2dfc5a093b716fa2d041ed83e3251a38346868b86a76f2dfc5be8625279a4eda9edcb67222a2de29e6cb5515ba51745958b6716f2223c1ce831b0e822e1c6038d0d185224b45c087cd181e36b29e5c47126a94eee1c9839715b14ede5bf8a2f155e2df45aa8add28ba2cac5b38b790d82108c18d839d0e82301c494899b13d624dc6b48ca120ab3f6482a83faa717184c56c5369803e37ca9b2c31b20d2386a9adc8ef0551358e154892b1ac54d561d480c9201b4034154534da6aa390a9a5c2bf00d94ce605a816901c94c7e5a9861d15b14c4e5a08b7d16f21b0426653118e8609a2983c593260d4c3e00f8850a60f162c40e4d8f8852363a97fc01f25df0f5442852eb8e922bfa974cb1327e22c527bbc16b02e2382432785a58b4a1ae2439cf77095e116a00fc01f10e635ea33bccf70cee18aa972c395075a2b5292fc56515ee2bec58186c91f5f3ebc67a45b98a7e16e2907c013137948361758246a3bf2e1c8368b948c3f26a430f91eea0830ae415d835c9b0701a403585630cd219046c14caf80264d9200fccaf003d17b658d8abf150228fc5808b4916ba48e4a3983a7263d007e00f802196de2dfc3078b8c803f32bc00f80211a1a4d3c65785ed170a007c3b08ba90d822dd45a780210ece1cf40c88b930b8a41049068cbf0f8d4106590941d062a497a2f6ccaf0bd9298e06f83db14c5368e6d189a69ab7185c56845ed8bda223c89d801f0ec2356c5be8b8b23be4104907927b8c262b8a8efc76116da2e2c34c93109ab7007c9f586c10ece356c820920f22f62bdc5b393f516222b6c48d8315290545ee360927a9ab71b043b3869923be45ec36085350c1e2be459593d315ba0c6c90183a11822356a2f6c01f0ec217b48e2cb6d1e0b2df43078b8a8bdb007c01085ed238a4fac360876725ca2bdc5a993f51e0a2c42972c767251a4f44360860f25932bec5ab8b15074e0c546c7528d945e2abc5388af916262d5452b83a708e24c7a8e2d3eb003e1d9c0108cbf0bda1b0439e91c516ce2da431f8b290b8a51bc49451c58d82471457d8ab314ea2de45ab8b2d0a2a0c6c4f28e1b25fe14c449487a3133627ac0178c49229600c28e2c6c10c1e13322f6d3eb0d82007c0c887670e7a48348e28af716ce4fd4588899913d2246c18a842903de22ac2f68346a38b4a3434c91c4a5872be459593d31626473ca5a8adc8d331d9c04c83e1037e) (ReplayFast.packedGroup 6 0x2c4c58a916d267913369f592e91aee21cc778814f0d3a2ec43b08f1320da1dac2664ef19de21b24789c14f0d3a1d84836930f099a2eda778c14f0d3a1d848368ce1261e13340258d790bd935de9748d7716ba3bc433b8bb09de32dfc5d1814f0d3a2ecc5c685c50d3e1a6c8d18abf147e2a0434491cb239a223c32a865f0cc21e5c3cc87a51aa62eb4a05810f010632fc0508d851e2535de9748677029e1a7434d869f0d1235dc5ca8b5717262e2c92691cd111e3ff43cb879913f62e3c49587e527ea32fc57d8e1b165935de0a7869d211e1a246bb88210d821b245ad8ba917562aec51d91cb239a11c44478ffd0cbe19844fc89eb126e3f648434d77a11e053c34e8689197e17147bb8ef11aee2d8c59c831b0c262604575892920da386c3b38b069aef223c6bb4ef18b8a3bc4a014f7796ca2cec7bb831b20da26043b389291c362c22847c677029e1a7c34d89e70d3a2e1c5aa8689170a423c8e687e50f2e4fd465f93129de30c6c7784ffb8dae3fea789cb4916663c4ca2753978ec22142833c9a7240541563cb88148f8f20d4254927e8bdb1f1c5c945cb842a3d622e4c3050f561f9440a44afa72e17242578b490d821b245a08339288d12be34d869f095e17b436086c90b960ce48b68d210ec2419c4dd44afa0aa19ac25794539e164b4282ac8210d3a1a6c34f86890c4a4154a298a3f157e468c5d98b5d17620b1c91c91cb239a223c43c865f0cc227e44f589371fb237d445f89111f7d514e31286890d3a415419c86c10d92511e690876120ce2e3c9f2c60f16e134865c5860f16d900b601690888b934e5c34e869b0d3e1a242e48b7f171a2d245d985c5062a3c0446889f9123634842f6cb7f171a0ce48b685ec9a430c545bf833916ba10847fe8d49111e2b945d884af28e6322e3b393e28b934fac9cb869d0d1217246908c8aa2f7514c4244d8f9092214441c83e4991719ac433833910c60b0c22f8153083e1e5c18a84af0f5a322c6c78b9516ae2da45c58f8308e214543a0907d90f63c6628f89fa9b1f17144c089f90c1e2d4c5bb8be108e221ea645c31516aa2de45178a71170e2df4508907d08e22be443d899113f62cac48f892b11de0e4c60385cf0ba23c622e4d3970d3a1a6c34f86890b92172c9f2869f0d361a7434483390b92172c8b68c8b0ec21d9c93d8429062a0ce46c7917b16d1363e2e2860f11a22b6c57b891b2009322e21483150672363c99e8b9515be2e2c7d59067165a3e0c2408c8b2311363e18a83391cde21441c88d8ea2db3cc40df83e10ece02648848129024e03ec02680e7060a125451a45cb93ce0c149ed8f31037e0f843b384e90132125488445c9862a189482a916d15662e545198a7516ae2e4c8e584710842223c32f86611ffa27ec4fc891f11de27ac49b85cb0b9217947ec83f9068e22ec0e3889ea2db45b4a235453896221428b6d16d0c1e2ddc4478b52a89b498c44791a0a88f171418a898113f2183c5a98ffd16ed510e5ad8d4915c54fd618193f4a0ab0c545aa8aaf145e2e1c5c28421111e472c23891cd1ffa15fc4fc89eb126e4152a19ca3d0f1d50be4fc8ffca83f20d424d927e93cf004c00b89e6a82750bc52b49cf8026005c00a89ce93cf00544f34f19872636ac1a181e91e314c8636b87ab2641503659694038c1e2ca29fec2bb103112be3b084aea7eb1d9c40a53ef857e1c4a9e7c9b9119d4f2e4fc8db6a72f053c9d8538188de4bea735c7431cd54d5621993549827223c6094c01862630027a2c88d1e89482e447920aa6eb1d049ba53698dc64da26bfc83f1afd33de67b8e2d0c554af61b680f501e64af2999c88f26654b0e3a092c294ef1d1c53b402d807200b285ac0952169391e8558e46a5bb208496e44bb8e8612ea003c86d000d1a6634c8f30a16f025485b532d874e4e5a7eac88f1fa9086e193821aa43b223c99651cb911e472a8e6c88f2399476e035921ca2d3223c8ed504b8e7e45a2352c327209509863528260a36b1d0c8da51e380d6478a744c06b1d114dee2fb9484a24706948915369905a4f3a829c5dd20a54cae199932aa5431b24950526fa4de048a8c5c3152315373e0338dce86f70c1c1bd52ff8f8a1a1297ac31528850e361c691329f1720ec7c54d7f8dc235fa909c5d724253b263728ec89bf70fc46fd52d989724f2a2a9c5750aa52f2e19c8bca949b210c5264bd1907e2f428fec32923f947fe04591fe955b1b545564d2589f6349203ec2c300f9132e0498095099547563e98223260943de0529466a1c32de45aa8add1aca2caa7bbcb9516a22bb45b28c6f16760c6c8348d649c5720a4424414f829e43840a78d210cee19ac6bd88631c563ddc65b44af9cca12ba7fbd3ef16813e961a188b7123512be25787bd1165396e72d8b789e5f30443934ec1840e51d26b3c5d11acd0e0610090f6829f053c97f814f07023eac0a78381003e3cc4967801f1e6246fc6f990671d822de45a18b2d162a2e5456f8481085203241cb834312362f8c7378fa49d83007c7988f2f1d822d02797c01f1e6237cc7fb91bf1e5e475458d8b3315ca10a42408c00a3ab007c7988df31fee3cbc8df91d50c262b4a8eac01f1e6247543098ad4a3ab10a42e2801f1e6212046008ae7139a24a48ea528da4062b428eac8511cde0e448038ad0980303241cb8c009e5f46fc5bf8a2f155e))) (q (q (ReplayFast.packedGroup 6 0x21228c7cebf296145f65c78b57162a2e2c6188b92a287530c9f0864c9ff30c0c3b3882b06964fd47368f6f13970514036945513953dbe41490eb0c990d2e043808b05d2469420e841504da05141a5470f8ece1c3c4f3c3d910a11c3e3b393e300962644868870f096a279c2df8e090cda4efc1848e95056e0b04a2a826d22fa1052387c0890e1e065c7fc87ff02961d9c8688f6f109219b49df882b0612205415b945508353fe6387846b02961d9c9f1899121a2229c414882b0c9a190432a828b0836107c4288ff9219712c45914ff99a2e28546008b551626396c738c88f1bd1300699e8c009a2f2cb499e8b2a980328cc5598a7516ae2c54a3e8ade942b2e4c5c28b2118022baa387c14b0ece4f8c4c890d10c7a040c0d381b120ca2122146c7611fa2285434d869f0e1e0a34a0b93f11a2e019417082e719aa20543e091f09a2f39c40a2933919ba3a2403685c11a2e3352738c3271b6a107487c82dd19a90a363878a150d3e1a6c7e8876120da21246b18827105212b4146806505c2206c66a88150d5633740a28651276a15bc6bcc01d1e950a36415882721a20a340a28c3d0696463a146c82b1052209c832841d0cda0a3432893b51e951c3e50a869f0d363f443b090d127c6012c6bc89e7060633548a181450e1e107c08c8a1390562122387d0d11fa2285434f869b0ec24f8c0258d7913ce39c4181868923be432c3878065256a4fd4138826d0f2e284a387d0d11fa22854344876127c6012c6bc869f0d36279c73891df21960c0c66a9143028a19b47fc87971092209c414882b0ca210749da82e50e1e09c4509c1e30722284c410882324ea28bc5578a7116aa2cac74d8b12a4eb5034644c313187f2b4c3098b149427432c5098b551656223c23b8c3f1a0d284e6448a1316ae2c5456f888f24e9284e9c585c508ee184c5098ae499132c9c4478c88a1972d8c59c847727113fe63b093e327ea0ba4865882b083939c63d586d7213928567e887612976285404585bf096a18f473893c31c1219a433693bf19ba52cc74a83e505620aec91d884a9ce316fc3b093e31c1219b49df8cdd06123a52704c6b91ff2070432681711ce12856a5d92db1fa2434470493c3297e505c50a86690cda4efc56094b2942b302c50a94a304020824a6054c398160a3414194c1a576020a50ad0f90896170450a5417a49a505c4e754bfa7864fc63b08d8ea78702643b090d120da2124413882910564fc40a292b31cbe337461e81210e160d2c50593b5082a192c03284b505c21ac440d4e09a5b61d849f1804b1af2279c1818cd5228619b40a28e08a2870c0c3b08cdd00da4fd410291a504d9279e8d091a9249a279c9318aa3152e450c54f52db9ff61eac9e18d2725b552ee3b0814b27e2212282dd05b20a513fe27f852485fb0bf46cd54b99e620f840df91090eca0262997c3e1265d436e1f090da8f6b1b5c14587b50f254f969f28b80a96f246c6d554b5809609ca981d3030e16161c0364ee19dc22cb28c4c313231152ce1048e86a9632ecc5ca8b7723862eaaa56c18309893dbe0a58f6f293d52ae1898393200543c67bb814b0c7a1cac0404f77810e02247bb4f6f8d6a16046984ef18296021c19684a11de2107482e863d082e03f49df92bb1ede020466381db1a623d6403484689af719ac6bd90f12496163435952fd97622c1c59c821f25f9074e5848b3b175635741ca81ef0626074aa53ca43150a2b0c5f754a5947629f455d8bee84630c0c1188270a9470c9ca1481450231465636d91948233046420d54a1903a204c171809ca9332db45b78be115ee454459454958e92378aa45cb8517522dd428a82a6a9131e6458e5487860609c27f7c3331fdd52165d48b75176e1d046248d039a0635b2a41c85b21fa4e4c3cc8b18a46f48dca578878987f2b745c28b13086630faa3ec31326a951ee43b8ead27264daa7cfc36d1e563e7a6bcc7651af14f1e9e38d74a8ef2d745878af504d22d7aa2ec39307362bba6acc3931ab132265858b3516662b5472a8c891b3151561618468a89f164429654479052212a6cacd9510ed400e801885ea8173d0c20a53598ad24d6432853c1906a31ca95cc31f113d099e19386e505264e5c95c87e3002a052c20d826721f14e5e3f2829125714d6e36b832704023de29a4c067041230f2989c71111021c32353c8351806506c353924ca61f417414b52c790720cb41c34e4d90720f347264ffb8ec23fea016c313072600b474d46a78d4e49de2538886a41f0c4c47751b195f20e9c59593d306264222789c8351806506c78989e70d4e3bea8a2c31308ee0e4c95e50f190c64b1c432508f894a4ca42538017241d3dde2b593489e27129493b4ef190720cb41c491b1071d3a6e189847707264d6a6bbc6e3228934462b493c1290d33ae5bc8b7f16aa2df45958a1116ce11dc3a08d10998f15ac14980808cef0f549cb46758cee053c34f869b18c20f5466391a31de219d439e8850998f053c34f869b18c21a74675814f0d3619dc34e83d50d3e35dc5c5924d16d21d047788e9b198d3bc618287e508ae13ac73381911cd935de0a7869d269e183c1ea814f0d3a1a6c34f8b29139e120442883050e7a1d9c87884570322399c2754ceb87aa279c6308b7d16ce1d045c38b7919d621443b390f127b6026422b910890e7053c266869b0d3e) (ReplayFast.packedGroup 6 0x28464d292d10116530c1788243003a39742b7841f0c96170c468885d1abe3b5c96e8bac8dcf2d7457a8b0f16be09a45934237a1a20a3431e80e5010e022c1158839065a3c3c967810120a60e3c6f6821505ca08dc3738509082a192c20f8655269e2b0469b89ef135231ac9768b7f14224e8269bd39310c2217c3cc8eb698d726744d48eb925d92b065b78b6916a62f845b88b6d277a223c63589a685631acc9df828305fe2064178807d1cba1054196824283bf0394045852904560264868828d07e2077ca458ee1056217042968ac108d60b8417588150f2e300469b83791d0e33aa69bce7f0f62309433685df1a6d3a1e968864317fa145497894771c5727ec4f7888f17b6327c43b4c25810e022c52287b10106084c372932a95830ac42e081df010e434431e8107158219b435880e70242363a560d4c32286051403682ff102a0bc4a2a8e5d04850c3e76e8a4501050ac640d82ff1fb9077e04390d110720cb4787849f0c7a04041c782e505be105420e881502370514a2a40e584560a3408d80e503be0c9c65f82b1100a0c3c25a863d0d6619a433690f928163a1a187c8011102201404489cb0a521ffc0cb82670322291435a90f9010247cc9df42b1851a08ac0ef8cbf21a2046c072873d056217042df880b061e12d400991a9289a468400b8015249a273c8d19263154649b423b939f13a10c3e87c832702960c3c20d866d277e3d0c1458ac128510ac619382b1096a18f438786b3103219a433693bf14130b0474342b18f72052c193870f1b6a417420e881908964efc612949e83bf046c07281df0562201450487b909692826868811b01ca0ac44028f0f1de229442d88f730cda2822158c1df051a08ac08d82b1096a065c35d83f104560a34868811b01ca0ac4a458ee103be12d40cb81a102960224235873d01321704405830f0caa19b49df8e2b15820de46758ff901ce145409092f1204e381c4f789fb111e51ea715c3f129160a2c3c786bf105e4da420d80c1083e30046638b551626223ca554cc78c8a331c698c60f16ad331e44794ab142b183c58a464397162d6c51d8a7d1576190c58c464596d229b45558a2b16a62c44321c5c51d350c3e0a58c0b293e34c43268cc7105a1e3a158d0d1065a3c3c7788a510b7e190c40c809d0576019c158830e8c8716fc8688ef11e1e0cb44e18acf21d65154187c1c108361ad4322864327924b5c6f641dfa1a20a34115811b01ca1cf41f8863d061e1f3440289cb0d664efc96f81df29163b8450a87e306f233ac2b2cff91d7226644d2860f23dd077e41c832d1e1e37b4080838f03be0902187d0d1051a08ac08d863d01ca1cf41f8830f29163b847bb8e2b013a0af440882bb0e1e0ac4188833319ce10641bc8ceb0d6619542b28ff90a2a1e6497889ef27253fe65ad888f26493eb676b94bd08ee4a42138c271153d3b865d98b8716ee2d945d58b3b16462c24219945d06263eb2715ce2b0b7e12b2715c3f12916046c31e88190f2e270c1bc8ceb159e5154875841508320c4419986b30acb4b4432a864525d209c49e4852f229e38ac9708eb90a2a26647d489a50aca3b842e29203171938ae71584331ff1453ea5794bd0f9e497c7fc91c1265a2cc2138cfc72342005c8d18271154543ae73c8c25003a0054832c53f27913dde1f8822b051a434408d830f291618f4072814b21e24d0c1bc8ceb1eee0f9408181a7036241944264f77a1a243c40a583f129161cf40da86b7034e195433493bf21d603a496f905d109a194c18883910a923ddc8be8c01268a453c1b64ceb96aa223c675517d9eee3004715836d25c2453e494899b1d713dde96894af297a1f3c8be8e098b8a3eba1bccb53111e5262187d0d10c7a20e41968f0f1de21c3c52881010b7e0e3c7048819048201f472e411b8d361a7c25640e584560a34868811b19c2039425a808902960de43ff8f7704ce0c3c8918081229e4efc87c91f286f30c9c92d85c121f2106c8ec82b7277e0de43e540e5823641b4193822b051a434431e870f24ea272ca0b85bf1d2a1f8c7048acf277e03947445275864e39b440a90f924da1f2c56782c12851046e115811b1b1d3fe65aa8b5d16ae2d4c8e18b5a9edf2e4c5c28bb11752470c5ba411b84560264868828d07e23c3c4288849291620a408d846b096a02240a581b50342193409086550cd219b49df80e7158247cc73f841f057620543e690cb1c57457c8ae4c01965a500c595411b9056046c387c09d05620aec20a411b8c7a20ac38787cd1396046c50a9262823716fc74a86b3277e01f408d4a15a89a3f1c8d08caf2872468a4e5c08921e21ffa387d25b1cda20542df8f6f029605147e391a1002e005465791a324c62a8c54f8e7f0e8609c699689d084571d9c4f390d113221d9c9f1822b0d361a7c528830300960a34138846b00ca4ad417393f51cda09b43cb82c1109201b441581450836107c8ef870f16aa2cac5c28b131cb63782387c70f18022852387d33d165909c63b390d104e221221a5c2c1042109c6181876710560d2c9fa8e6d139620ac832841d05222b3a115c76727c6012c4c8870f010e0c0c71583d904e209cc95a822b040618f404193bf257538ae3878303010e1d9c9f1804b13220a348688ff900ca4ad49fa8e6d04da0b049df87cb1c5634da7fcc70f0ece4f8c02590d11ff2)) (q (ReplayFast.packedGroup 6 0x3184163822b0f9a1f94968811b046e074a08dcbfd02362db211bd2d104d213fc7038eb91332269467a91ee845703940c881811cde022c043916d21a2318416392cf0a520c14115873d061e4b4411b879703a6118c297828d09be085429fc27505e114be3e78e06851b09a4968828d09fe381c6818eb889ff2e2c2e284fe83a72ecc5ca8b77164614d40e9452d9c0e1f3c4dd44ff97162e8c58c84ff16610a365d68b8f23862e9211bc305103217049288d9b037a1abc358806d298614fa115c3051cda206c9288d9b0d5e1ac442494c32475060618287610302335417492510a59064686880e507e206443e6822b1cde026411b948b049606a44e58a510b7e16c43f1828d0e7a200440388812292494427381bd00da118c29f8275058e137c8c742c796562c4c18982c689bf4b4426f8269136e14bc3be453f9ca6478a297d2d11dae1e645c58ba31632171427fc3131f5d0a36868819101ca08ac73782370132092c0d489cb14a21f8c96885b10b7e0fc4a4587cd03be3a543cb828d08c613fc4db877d04ea14b6509841489ff4b444d4840b17fa4e84a5884dfa5a226a42058bfd18d609a2205cb8b16da2e8c598946b15fd09a61348b10851b3eec26d807d226e212a115c7611cde358c3ff85bf0d3616c40ef8cd51d2a49447348cdc83bf0c2c9df86b90c96137ca234191a1a203940c08e6f0132077c39e823703224b4412581a90c7a040c7288a5104ce1e5c56790eb0456494420a83110666021468a93c925d214bc163828d03a50b1e5bc8b7f16ce4b0c5be428da5a209a41468b8b17462f3c704428d9c0e118c3e791c084d32dbc5948b7116da09a457b422b80d619a411542678b7e1a1444093bf25761ae429f81bd1ec201b2125c6990d3e4cba0c8ce6f0132064492888cd21b620bc41881a91a2243c4528423790720cb41e48f0f19520e1c84a91ae83bf06048688f3118ca06a431e81df0206394452885bf1036204c18593bf0f9608ae95d855b20c9077e0d490f114a216fc4e1881283531a6c34f8a5083031d8473781810b8249440ef881503520c2c505820b066610520efc5c124a21f0466e880f277e06f40a28a3502f506a63b08e1309fe1c320c0c81b10260c2c66e93bf01cf06f435e40e5a1a20a3411580e501ce0c9c65f81810fca0ba41778415083e43e422585c10cd206a439e81de835341b43414181851a08ac0738cbf01ca43440c0846b05c20b9c0d4873d046e092c2e0880b21f247c462181e304ce4d3c9688ff906f233ac624899918da2694163840b111e21bc5ae8cf516ad102e30791c8858f457c43c4267a5a22e145d88bbf16722c1c10f94848497434407280e7051a08ac65f818105ce0b840d482370e7a49a43cb8acf0496099c344934f1ff20de467585150a3e27ec8af923684cf0b9c1938267225250a41608fdc84cf43e4202807d0b0e193a125cbbf26d63dba11bd39704ce064437190f92252020a0d4ce6d102a43e48f8912900ce28220c0c08b0a5206a420f81810e7a0c3c0efd3e7269e3fe48af837919d614548e494a927c906060d490f90b8241b40c041a9864e36d420a8145029a3d0ca144181811614a440d881305ba0bfc11b8acf277e1a0a08dd2eb1745039e072822b21a20a341f880e70f9a1f9417482ef05da4b440ef948b1dc20de4675856517fa190c59840e781ca08ac868828d07e206a4344811b08d6127c17082eb05ce522c77080e70e7a457c43c89fb13f2267449589eb1a02102c600824b030231ac1bc4181858e021c045943f0f1e2fac35f882701062134894839107ca107c084818084972dfc5aa91b1162506061a7887913f227ac42f857f140222bc4fd892b133a19143218c490cc21e9469892d50986131445c88e9122a06bc17c818104960dc2205c73d1dc2022c294879710ba107c9a2912908160de475c8cea881706442968c2481cf0fc4868948b0d12026440d88150d5e1e5c6c788491056039c894841f22be0d3e43c8c4b10b9046e0d4868901ca022c294822b0132434414683f102361abc2e086ab08161cf4187834f051a1a2407280870116434441c832d1e1e4b3c82d8d8b1d4e0e3c10a906322be118c3e18e0716fd102e0458d8f10923c3c41582b101ce006c20540e79d4a048472f80e702ea0462158c82b104e0a44724411b83521a24072808b0a5208ac868828d07e20ac439e830f02360d3ea458ee122be0de4675923718d627ea08dc0870116434441c832d1e1e416c6c58ea7071e0b9416f8415083a046c40c430f8522064411b9153259a053418742b19036204c16e82ff046e2b3c3e594550b0e164420a9129105e20c4199834e846f1ebc73f852d028a4aa418741df90720cb4787838f212a10720d4c0e50456434414683f103be1cf411b846b093e0b9ca458ee105624d044058c0103520de46758ff918d63a1c373894f13f61e943cc87a3111e517496a8cb314862a149998b1c8353022c2948087287e29143c7935301061afc413882f029a302c8948655083e21341c88a1116fe2d5458991b1111e06a2508c645198e030405f80e91a62223c6f48a148563127c770846b24d21e5c4e1837919d63fe46358e2b0dcd08de0ef873d01ca022c294822b21a20a341f8863d056220442e09341061e08dca458ee106f233ac7fc8c6b1d7227bc4cc86e7111e472450886552905) (ReplayFast.packedGroup 6 0x486c9f64997939e27548d18017002a004c3a48997249a185c6458a9693ab1cf400a8017002602c479b89d4a4371d144e751f79e624bbc7f350658c2a41928f9c5cf0d9e260287ac3d91e293c8e19290f48b9711ac2e54dfd906e1b546fe8f22a3e320e434c41c18d661aec0b981c0a3c70ddc2fd51df8a9e1f443bd4c8f991e2112766c07d02f21b8c2c784fb1d9a01b28ecc5d90a4217fc03e8710a3832adc1308acc8e0b1c1475051b38346049a8d7cbd5184145ae814916aa35309e41fc4c6f98de46961308e4aa077106c20a819d00c93e7623584151bf5392e725903b16f137ee7ce8dfb2889463e59e888f169d3b5e76b8b38a2fb3b8c9ec83709d7f3afc5df516d90ee21ec3469130a2bf2e5c5cf879917352a4e5498b88a2a71704a50514f965e11dc5ac4e4ba076392a8a4ca8f00d9450e5b1865916a944de593888f167144c65c9888f16ad44a66fd8ee29a3f0b8c68f5117a4ca17f26abc3131aad43c682e91b3082d3e1642d885f0af2056491945ad9a0e11dc2d689fa9aaf10847c28d569c833904a228876a1d7512c03648738bb621ca3ddc8670f7638b2874c21f22dd436e104806ca173075479250ad8a6214cc5ec410d862626644d18be3121231dc8b78253021a0d12832c3770bf1113e4328863089e38b2831c8990862354a82dcf75062e1e9c3688980a01b10cc8065053846e15ba0d6c4c3098a0bd40d6437b86f601b2046c261011940ee2e385c5171140ce733928700d9409e00d8106a013068425b47b79336449c0f487b713d61b0c6f88d5f18360cec21d898111763d6c3694fdd8b5616dc35d4fbb99ee42b27cac0e107b6489c0944f778c2e2e527b9c09d05ba0b8420a4f6f87c6477a7b0c43308ee43f4154900913e53cb61d48477222e3bbe49582a89c5716140364def88ee44c498b4a0984fa1dfa34ece2b17050986130869d1dde28240a7439d873a2ba2543c7b1150e205215ec2bd0586139a475c83b1bdd05560bf815511d53bbe777826127613c4e56b918916193bd63cf87a11175274600b8013002a27421dccaf507722b62778c2010e193bbe1308e7a836706cc9864ee18fde360a75cd3dd28513ade280853c819b3cb40664ea78f82205a752c6d50eaa1cc274fc22f1f153a461eb826a9d0f04e40e383fe9cbb076c11f4e53965a0e6458a4e5182720ffa159c6e114bd0a5e159829698d70c946354e49846a4a12635c0fd18d538be9628b309c572dcc28a8ba69c13108c7ca4de98daa47da6d8c39f16b5368e61e820500d92f1e1cf8bc69b17138c27492511cce0b0c0b884669b0720f49bf4d7b984a2dbc3a58ba2924b1084492453f85e614fa6b1c30b102934de1a18aee9a6348d44224d15925245ba688ca9d20662a6239dc3030e75340e9b08b46998f01f490d4bc397962f0c58f4c5d840a09aa528c20121d128f6413888687df2edc3618ba8871b0b7451e42618d3a317452885d70fc22224441882704c2340c00f8d831dea0e343338c7928464cd43d583ef198d340e1638e2e99d728f4a244cc7a8661c32657cc250e8a1d1c36b87ab20762bda635c3c1071131969238b5c98bb31742eb8667207e4dec2fc4c5d8d3a31e40a585d70cce192c62e85c10b7e15bc68a84a52801317633394968fa71d04893937503d21f4c3e88bd898970c1c7484c438612080c1394c37809609b2615c6db03fe1c32612c73f0e8a2db25f5c0df06bd2f9e18482730582205a5f0cbad171e2dc4a358b0297bf2ea45908d81160d2e167738c168e0b1c144404ac1969e4bec5b14a5190761f9c34e8882948b1b542909195148a20ca2dac83b0dbe16d2522c335008128565da8ba70f322eea509c74b0e9a2bda508c433182d28263f38c2893970e9c56849c3886652aa466c6c10626480c0f78da290e7034c2fe4701a0261e4480987010f2921be30b89ce8ff72d7456c8b5716a62bd433b8b268bdb17b45d846e7a8e62d22353c49b0ff919de29a821f074203c486192028c7b1d6c31e46758fea42e2322c235079a3a146c446438fea1e5231ec7e7245d0c3e1878b188b6b1fec29d87308b5b24ac6ac45658a360052297cdb110e914b63cb8f7089ff2d8c23b8b3889bf16cc2db8730899b4c3c20e42e385c60b7c39944af98aa053a231cb9516462cec7498aec861f2df41339442858f0a2c3d8878e851b01a474f424b8496330c615873280871dec5f3887680830104021873684d30ccc61b426796320c4c598424b8e6e469439842378b6216b439841e78e6616d439b414f81ca1a740a78d7b106a220c3e69373094e129411b8f132836343435389cf2652005c6578013234646a40f389d0846f4634072422b87b631120efd25109c9074e5f08b6e83531b243be418186263bba072c84301ca12bc26688730cee19d49f540e581ca06041938d2b08820f541ac81a9091a074c0ef9339083639bc7a141df9e62436c3b3809883a70f540d4848d092211046958c5d29720804104882926724efc10d8651276a3fea0d4c44117be13940df93388303039486883f103021244246848f03be39bc04c948b049629440d482c70b7e074c3f189c304ce06420e9c11b25a2074c296823683bf1d84a5c8a510b7e1a6c0c885b103be3a543e08cdd277e06f484641918b7e1a6c40d830b09ae4efc35c4181a1a203940c8808b010e45b40c08e6f259e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f0435d50dd8f9a4572831c1bf1a36437400980fd1d9706fc8f54d1b860a4a6a217c83d1a363b2c90b4011802210bc831834899af1b7466b52178d42004a4ffc9ff0c65476e15c809c985f1b5461751ad86520cac04051a38fda004a06ac0d501012f9e3508be6a3431a3443d4dfd89f237f26c4c6d70f563cea5f3c6a300250cd64ab893a84df0cd404040fb846a1d746c48fed03423a1492e92310dc21cd407d85a700962f9c108826ea2df0f2c93c5169803a1b847924d798dae1c2c38690ef141634942d8878e948b29147a5438d902620542df8d25071a1e420f3c1e70e6e3c949b78d788333201435e81990d6545063f187e5002544ce0cb8195071d4126824885a889b02242265129962e2c3c5918b0b162a2c4c346865922d1249e1ca83131a12249c6025125864e106a608cc111b2d44563f287e3222a004a771c31b20d23b8a88ac197034a200c35d50eb80fa423286bc82d0f1e16c43c950338f1e1e542c3856c830306046835031834a004a805c43322813fde2c785fc9e73127c79c4fc781ba05e42fd412587b6037c09244b38112022c259433f933a25bc4778c49067e17ba7dbc41b082a067425a4f8f87c6435a252c4a7094a004a7becdb90bf63edc7bdc0d70101302e8998c0b01013d3e72f90f081c70a4c0714f4d8fb6120c43b4f2d8d963d3a784c49d0936004a75cc8292121134626892529ceb2eec5de8b61243a2d32707c61716e536f6526938c9b7348549204d45832a1ad2689c70d0e160824291806c9a070384621c67d0bf51fd68558a3a8ceb20ac1ab45df8fe61fd400945dd8922004a285c5df0bba0202020c04103fa16442c9867507a2142c11781f9159f1d74186826a8ceb03642ed85fe8a17020402081fd0b22164c2ec85f883fb0f4476d8e6721d501061e8882f10560ca4195875d008207f4648850b0a421644567903301be0d3433a450b8eba20c41e8830d0a16164c2ff80df069a52d2285cc910eba07f46dc8acf07a240cc03680df0096310a1fbc8310bf107f60fe834d065220ac07080df01b21b741e880410cea0fdc28546758b22142e036804b1a250fde41586dd0cea20c42c383f70a161cbc025826e83fb1b743ae8d4503fa20ac33a92171a0507f61e8835903fa01f42c885fe9a8b20a441885db0bb2516c0fc80409a0707f43ef83f6995744a4805913893771ebc2e0881290df069435b47c9a4a212442734657907e08d43ae81d089eb2e0c32c8b9c884b1fac3f4801283a31b742124187927226144f783fb07f218cc43081d109ea15e41518f0c807b26ec01e93bb1c9621b46fd8e0f11de209449c89fb18ee24bc43d8f7b18c6275c7cf8ff71cea10841fd8df910de061c0f88ae1152a1f245738d452166195c6a947c99c1e31dc210886f0ed61f2201ec6c1007a3154572403d8c2600f47c749bb9c9621b46fd8e0f14c22a8450f8b3116562c9c56a8b2526aa0ea4064842116720d0c01e891b206226ea64ccadf16d218745bc459fa22a167a62fcbbb0a5e2ef25fdcb4306362cb25fbc9d918da276c4bd9124957b31b45f18eb10c123caa551c61516a52a7e0ea823e952f037c4ea4a2d83d20014008834102c23c224ebc037007245bc53042db90ea0b6c43c49cf87ba32aa4dec90d113604d4a3349978b9a3eba4c3c0130d4246b24a4c1ef0cf627542fc80c10a1a2af2491cb3b1a662cb2476c82920da441c06f949324291ece36b87b31183218c385858f1165222e5de8b37107a22123e4c93d25f604cc1fc8df903e23df44578a5720b2244448588ed122606bc17c84c0807b286474c841f007a383c437891b0c3a2cfc3e48b5290df35248c48b268f932f8c30e8b291aca2da23ddc4ab00251d365ac8afd14ae2e5a352c79117f2206428485bf0ad918f67858e2d0f5a219415a866b0fc220d4848863c8ce324ac47786c11a0518f6431878f0f2219fc371856c8be33474445444d811612d210dcdf70c0102162fc85fb0b221ce2041c44d10ce02140418671095d0216226886510ce164c10d8327003202145fb806d0d4a02d48ed408580ce05dc50e4083889a2194433859304360c9c51682b71b7a01b475c817703ae2872040c08501060204009421b864e1134432886718be32643e4816d27ba080410d45039e4a140c39b459f95b6184c5b344ad8e9a376a227c65f0f3e216a138cce50fb2167c393411190420c5c18c889f1e9a231c3ed8722807b00f422740ed8c7215e442d40b187560aa2026c75d022100f65fd87ba80670c542e6813501da030c69788c11245005e18a85f0802b0c4c7964013816221bc54b8f0f10de2a5c0098015002e02c49268997154600f48d0803324c620d431e8df314fe267c8d189cf0ec23f1c54f821f0a6a26f466681ef0d82269c4d7899b12121bdc2a292ac807b21bc54b8013002a005c058803d265d00ce55180b1009a21bc54b83db153e0c4c1f18fc70722468423b8013002a005c2568997130e25240198c55234609c410f836b12560aa44eb92338cf63c2a026d1a1154621bc54b80b1095a265c00b8015002600f40268f15024a037c91989d70cf6322c785827090df21bc9265233895a005c00a8013130e00f44a48033009a049406f80c1153e48be23b839306264032913c0dd0376048290dd02d0cf60b0c43149d58cf617ea058c0b127d9265e4ea91a3132e) (q (ReplayFast.packedGroup 6 0xf43b3858b013201fc2f98a63226a22cc4d38cb91e2617cc3e2803d0ece162c04c807f14c615cc344875b226a23343468d37185219ec9c747c58be6020c6df803d0ece162c5be8b6715f22cac5aa86c116f214d44f290d1168117ce0418dbf119a00f43ad87670b1632445be8b6715f22cac5bc86c10a6a480c4d390d1143233dc8df8c36810736fc01e875b16fe32446df803d0eb62dfc89a8b6f0b1601fc3b3809914c6020c8708bb2810736fc01e875b16fe01fc45987670132162c53189690ae501fe041803d0eb601fc6df85f316fd020e03f85f300fe020c6df803d0ece162c5be8b6715f22cac56e8b410d820c6c33b8b7880ff36fc01e875b0ece1cf4822807f226a2d9c57c8b7f16562b7458991cf27a60eb402383131cb632d203fcdbf119a22cc01e875b00fe2c6c5b78b3316fe1f144b48bb31922438203fd1bf208a36fc466803d0ece1cf4360916716ce2be456e8b13239e4f4c1d6807ea2cf459c923cb29165a490630b8ad4a2cf00f43b3916724772bdc6ad8afaa2cf411436091bf119a087c8b38b6916222b6c078839520d20dba8b3d0450d8246fc8b38ad3246719dc58a5167807a1d6c82286c1237e23343b3873d03de0e548b38ad7002e32443fd5167843e01fe023807ea08b162c9934dbf9b7e4d5a765d04515ed36fe8b38dbf007a1d9c34cc09907c24cbc34c81a31d95459e6308dbea1ff19fc63a4ef3802603f424b8ef2a1c3233401e875b0ece1cf42c58573237e1a246148d0d0f9a4b444688d2d12363ebc373509188da3b8a6dfc03d1b7e1d6c46687670b16434467b89d49b7f33dc6df50458c3a2b426dfd0d1007a1d6c46687670b1636fa5d0cb9715fa2cbc5cc8ba116b22c5c189821f2089233645988cd1c9541161cd8543211139965cc85c716fd252656e85c715c123364668cbf119a3c3c41c88b3007a1d6c3b3858b109a0e4473288230b862e2c57d8b8d12922c52466d1350b8622cc01e876701321d6c39e858b192241147b28a630b9a15cc5cb8b6b15fa2c5c5978b990c0e0e544665045807a1d6c2c5873d0ece44d464888b31e3e3d965ab8b8b16d22cb457d8b8d1686386c2a185f316293c7e411881f0b9a2dac57e8ae1165e19dc5cc4f05965a17345974e658b9a2dac6a8c61715c123065ca85cd17411f162b98c91007a1d6c46083130f8a15cc3b3873d0b16434450c92d124e630dc46789a713f2302487f8be108b62dbc5808d5116fd30de9688980918315cca0f8835118212748488012918320d461b47c58ae6162c5b68c911e09166e15a82bb0d49150e4968c0f120e24a44cd86c1043e480c0f792ad0a863f2a2b9c8b3007a1d6c3b3858b118244d48df857316da2da45b58b6f0c7e173436090688ae7230489a803d0eb61d9c2c5857315fe2d1c5c58b3116b62e8c29a89e524664b422b9c8c1226a00f43ad87670ae62d0c58a8b57165a2beca098b8c8ae7230489a91bf007a1d6c45987670b1615cc58d8b4917322d7437394410b9a108448d893512a623441fc86bf25a209d478587ad0f2619549334573918244d401e88b30ece15cc5938b0b15e22c9459785cd002d15ce2c5803d0ece1d6c45987c5118244d473285350d8246fc2f081092406285c54c8afd15e62bd457785cd08da5174210867111a2209449c891b125e4bec2cd83410cf604c482280c103e223648b38573114539964d38cb91cca1734789cb170e9a2d12732cc0f0d8246fc46748c1a1a222cc725803d0eb61d9c2c588c113aa36fe3078d2c9a6f2c8c5d58b5116ca2c2400b8bb29a5b2e2c5a18b1516ae2bec00b8b8c93ab2db45888b3f15ee2d4c00b8b6e91832df45a08af916fe2c4c00b8b54916700f43ad88679eca053a3e2c03d0ece0f9442688290f7640b433d8f1f13a91eee2cf8c98807b00f4424462b8112021c3ff4463a1220c3e61b81799dc21eea072cb5908e22d1201ec03d02f232dc3e288671bfe116431590cf0f5a1e5c2c588290bf620e48df883725a220d407288b31c9620944c088cf125e269c604811b0c7e102c37a860f239d00f664581790f5a1f148678849106a18ac4c891bf0b16219c6ff8d2d106e4b440728e4b104a24bc63b8cb708b237ec0b8841f061e230423190e1267a1adc58a8b570d1200f2696c8290bf502fe05f8080986f49fc529cbe7110d23065928f13168122ce5ca8b1516f22bec5c58b8d165a4c445c74865910a069444140ff893a139a01fc0ff007d1f160bc87c50b161eb4696466b906e2c6c1898ffe88b7120498d417990c619fc4248839106e20d4732886310ca05e42c5806d08b631d492582b5057e0aec6fd91bf102a3a543e6867b0cd6392c4288391219622cc460867113f621ec04f89690d8220944c0892f134e18fc9ba946892d32e343468b98813f027c5cb4671a37e247c33886e69183322c61b48b385be091c3ff801d1b7d166e8df86e70b36301469b459b96162cc45298af08b171d843de859b1166209c425886310ca05e415d84d900da163c2c58e1304ca5282459c7bd0ec223022cdc7611cca1ef43b0881d1a7622ca16fc2ed05be20522a9c59b04fa24444b4807b0d26154a918c593058239fc66e87ca885f3b842175217860a126c27451eb96061e6457f50638a421c424c7caef07623b9c772839115a206fc68d9063131e485418584eb09d201f424b80130b7e) (ReplayFast.packedGroup 6 0x497e936885324ca315492f52b18eba08d439a52ad884a330c39a52a983461aea94cc04b25314a6e40a8e950ffd4a465d1879917594a2692d926d0c2e4992940c76f0c6549fe35e830b242934a62128d2924f1495e24e9256a4f310940098305102949de3d08799294949d693292738c2a49b65c78799171549965b8879916d9498e24a84970025497e30a8a14a4bb522458c525b95ce1e64571524d9cce139427181bd243f0c2c03640b997ce222200dc01b0336006200dc0b90336006a8f8c8290bf13c6e4138f1aa3bf1aac9b785f881ff06dc07f4f03a3ce531c5f34ce599ca1f6478151bb87320c4c8624e7386260e6421d8e73191d463e3ae9100816311dc0584feb8d2611ec43c4ef9837e273a322c43320ed0f363d288ba865f1d7c3228ef9065e0c9402583cc9fa348543004f378e1a3c8e6898f0b841208047b04e999d56020256bc4fb0bf129960ea820a8ecb1d943ad8f370ec91f1660288211b2d1d9659f876527d22d023b2c7c51fa21f143b08df314ca2c343b28b43167e04949cc4a65802e2d3c3e2876116921d945798b25043e29945a18f31273529965a88b2514462a945328b3d1bf6396a3b2cb431d323c2c1ec8b0d07c60f7c59287c50eca2b5c59e8a23154a299400b8b4f002a45ea785c7c50eca214274cce4d0f892d167918e9d070229fe36c80808f8b2d144c88b450f8a20d474c93c114fe433274ccb450f8a20d47274b45968a2c94787939c968b0d843e2883527d621341c88af3168e2d2400b8b4f167e4e748608125167a2c348df8d0f0a8627dc602879908d619245a546999cde1a623e2c7c5164a2d0c00b8b4f16a2288c5528a65168a1d9c7378c8b10a22cf456b83d9002a2c325a2cb49168e2bcc3a193eb0f8a2c945a186c1167e14d430b920315ae269c4d781251336242458691bb1d1e151437b47c598c22d0c5a88b4927d6005c8c78b3d10722d3c5a38a23154a299465f8f0f1322212458691bb15ae1f14579873d0f5a3f5459f87a30f32334c5a589ef13f60aa46e28fb51c7211e45eb88b90cba40045a247ad9fd62f6a340c1bf078e13a22cdc2610f5a1f8478586811c5a19fc2cd8e98a367168c16788c288c720f4231444fa296113c6a98c13216621da8d4c7db23212fbe7a2904b17dd38e623d8e38a32311e443b516791fe089a89ad2150bf1438618d889f1136231c23e91a8a1a717ec88580d2a0eb05444194be9804a2fa20d6c3b30359396e1c98e5a821b0e84086504590da52621bcc86d06f140de06c9280970b0ce45c245438e9e150a7bec1511ef9355e1c98d56a017210c0034a11912628427b0c1511ec101fe00e807e9e730ea480546418d92477a2edc69f0c81176628593c486630cb479c41518bb20cc206cc32f02a1020606c808082830504040413b827602020a3c1470101034e069808081a30344040414d829a020205bc0b701010cc62ed8080816b02d404041518662020205dc0bb0101028605080808037006c0a841038036040a00cc01902a1040600c8100820f0064083501995ba2b8483b8aea9f87450c5ac417184de33ca0b3c17102ce038a27fc4ff177d3e8e4e58b0a9f2b2d642e38b549ecb49dc0094987a35612ac4c34f618cfa3df2710ce2115b22bd41d08b2695172a2c75480809eab1a34596847716ad298e9588b7e81af020406b85fa8287050c04040d5870203541ac426f866609ba2f1c81f10b6178c37948738a6a173436489cd20cd0cae1f081bf265e46cc8f8412581be0f6c04c8f951b6604940ca8873020e298c195852319924d2c1ad4873824a0f6c6d9819510e6041a789c0df27a93bbe18986c1072a1d0c7aa42718e86087c4818929134e27e412890c5236a09c485b4e8f843e0e543a190368c0b18146664e5b9dde40626dfc6c11462443c4fd831d063e24ac4d48371286a33326a8c39b062635426c9d07506912fa631a863302ae13bc5f447dd9b26301203cc07700f21f726a8c1ef174134f618981ef11a252da69bc31303de3e6266cccd906812e8615484331d1d28660d2824a941f1d9c42884af07c60f6447d49d39f861bea466c4250e690f363af83cd119900f601e8ad516160ea459349cb961e11dc59148fba07e3a84333921e919b283c69e82b9042122ce17582448ff30c4c3fbc3a71ec11f163e28ad913962b4a3e2c7c5075a0ea457a47c5961e0ecc577463d8cb238522c5c7f70ff2004a2b9c13d0839020e5708b9916f62dac58b8b2f13a62bf203fc6db251100f696c93bb161d00ce2a790d2802f01fc63090d100fe020c00b8b431e1e4e6200bc08300fe22cc78780171aa22e2200bc0830ae601fc7878361119a00f43ad87670e7a162c6968017147e2e8c5408b0115ca2d74a398b1b008e07bc1d6892118ee108418a8907104a00cc95691910d8e3e8c17a88fa8be70c5447840178b1600f43b3875b119a020c2b98d2d00fe3c3c30b8ae315a23c4400b8ad28ae732fc03f408380fe233401e875b0ece162c65f89d480ff233401e876701321d6c2c5807f0be61f1489a8a6313aa17cc3e2803d0ece162c04c807f14c615cc89a808311661d6c50c8aff168e2cc45ad809f17162eac29a863d25a2279250cc5f30f8a00f43b3858b013201fc53185730d121d6c89a8083119a22cc39e8f6514324dd43e68c291a6e1a345d04cf795fa1a345844a198f8a))) (q (q (ReplayFast.packedGroup 6 0x17f288fc01d0dca3eb27a4c79f1e91446615f817500d943de23b8a309eab21d47aa887697ab46d43ed8479223d145e3d18bd50a2d439e32c868d23953d567aa914ea1872e6c32c8b809d1b3a345bc4d9383de0e9c2198dc50f5a33644f787a506320c5c48f8d93219143061378832a0df07fc0364ca381be328a7bbceef134d35765bb934f1aba32fc0928f7715d91a0e2e086829abb2ddc5848c5517661d2400b8bbf01322c8c8bd8761175607bc5ca85351eee2bb47878b3b20de35745b289a71972465a847c0d30bf53d9641c8ded065a3aa40a882931f5a435c7b2506f96ee0cac77e906ea03f06dc3e446838cf21a0a7f8c19d00312fe61938a8b05262fe40714fad8f1e1e4c2d8856c9ecb0a347a3c41509423cf624f80129df701ac2c994a09def022c04386a88fbb21b41b08b0f16362c5458b8fa315de223c3ee8a3086b302041ac4ddd821649c26bbc1ef15e92f565ea885a8b970f0c3a185ca981720e41968d7718152afe5ae8a81157e28fc59994af1aa1302e2eb88391bda3fc4605814d0662194479e80132246377276bc42923113a8e3ef878e94a710e480f901c8d4f20ec3538a5295533fac46190b31551360e30c8ad899470d7c1048ca30bfa0d6429091ac86bf0d6c6c1835e9c5f033c00290f69b0720bc8ec91ac94ff1b6c53f4d2d97ce3d923e3c7c715a531163a1821f236a36fa608c65d117507068c681c08f73185c573458980da485435985890bf107060e08df318223bec17787ed100a1ee40094c1183821fbc5f34c03965e196459542f596c62ce45d88b070d82304470d422b85de501a0e0c1c105ea32fc596822b13cb468c56a44d58c2e2d5a0e0c835258a0bd465f8cbb045607046f9884d07b209841c884d518aa19265b783e5171913563b2831b0e7a1c5436087fb002e11b42f684a915fa2b4423a8afa8953108c23686c10e2a0c6c10f9007212224a44968f1f133624dc4838b8916d22acc53a8adf1ad20fec2e985d5008e04c47d644758b9a444a17acc5508ea2e346f9876705e90f9630b8ae485eb098462a8475173217342548b33106a4b143b28b1b05ea2d74210944103822afc51f8a81109a37cc26a83e5160219c400b8d3d12722ec435f92d11bea343413a86890f1e061c4058e7f0caa41aa17ac26118aa11d42548b33163637cc39e8835109a070486083df1602005c17a8bb10c9216649688b8d1e3e34da23ac835109a0e446f9873d0952135462a92c50eca070413086c108ea43041ef801705ea19244ea89e516522cbc5968b39166a3b5c92d8ea3258527964f28afb172649d488c49e58d823c7c46788d1181e246c4f28af714ce2dd24f2c5350c2e4a324eacb0b16222b4c9198aee88eb070436088351be612a4962876508ea2c2c5888b0f0ece2bbc4f28535162911d66f98767038220d442683911be612a426a8c55258a098423a8261106a4b143b28c03109a0e442e689d498072dac5978afd16b2150c70d49d596d251a45ab8b2d0a862bea23ac6c1002e17b439e87651a5a23bc467898111a2275449c8c09120e303c494891b0a6a3ebc6808d691a22439c3a68c5114ce381416c81e903e22bd4236847525f604c478688b90a1e3bdc27b47fd94d61f1e58a86171621135641a92c5237e12a641a802b805621946c18012838320d425488850f9a12a432481c1252220d46f9884d2182318439e839107be2b8c1338b3115fe1ff45c58ba325a203c410f90c31b2d12ae0db80128953070417ac49b093a004c5f385bf09aa31120e0c2f50f8e12a42558be700263c3c2df81c08f8f0bd477d87c717cd0bd641a82f518064b143f6908e85eb38bc3b29291002e2ea49a28b1916b62cc41c9826704c22e5c51d8a7d157620d46f990cd18aa1d9c0848ba315fe4d84494892b13d632e449b8f2d129e465c7a38df525f6071c7868131026604d432d889b113e2184474890f0f3e06bc13f82f509814a461159326a4e74dbc691526da8de2ca2932d2e515a60e845854f3f9e7e079a92fc23d0171497630b8b6ca123087c8484c03980649723fec7fd24bb2f9c77d525b98c212c22e5c325209a269c4fc8d6d0b963ab2258c4b1248d468e30b8b2889633c3c5988b350d8604242cc8b2924b60f841f183db164e2bc4535874f1a8640e421987ad0eca27bc447886118aa4d0c8bd84b10caa4b1460181992345496e7878b3116523c5459987410d322c9c2cc884d191620d40928af126862c2c44787ac8b33166493242d98e4a0b6439051eb88f652b22ccc8530b3249cc50a4cc9878233222ccc59924d90b2e165885e9f5b00c4129458f80d217042c786828b3349d4948925f25a2214c29a92e11dae496c8af82611d7e3eb42cc89fb1352480c50791ea8b3349d49dc885304c23afc447925f029e175c43c86890b31496e42992e11dae4a4429a925f25a2173496f91eb2406185c4d38c0f24b627f49758ebf130220d4189899f24b94b7e64592dea5d749d49dc8fad111e28c2970c6171e1e496a96fc61724b54b6e18981ef04e226042e18eee9e931e8472a8ead1e9235d273bc65d1ced4a4692f9290a5b3068c91352d7a42a410a944c7ef0ed2205293ac853251249d450a5289a59a4a22967c743062607bc1a089211236303c5f18d9710e23012966cf0f0d314b1670c8be711054aee0db88090b821f2292bc6a324ad) (ReplayFast.packedGroup 6 0x27ac214831513a21a9c5da859917362a145218ba51e2a50ec4308c511606196c32e81f11176381461b875d1e03495c69446a785a224dc3f08f2f0d4e02e4780830525123cee1ee8dbc9e5f11ac24d8df517ce09d487688829e031f84a3880b908ae485a4e8c2d1197210a419c89d103c637e47808f15976a3c541d881bf15cd2fce36b8bf29e2b0ce45da83af07320ec44c78b3515ce12644e749d193a2127424d801317ce329c2df8d2389ae1aea4e8cd231c4a51c444487ed13a2251c51e870c928f06dc4a34d2390da32e421483150d422f9c3f794c7060a1aac35784e907220d0c0608f150e22180435f8d229e2b0984168893708520c546928da529962ed2780c6d70fc21e3c5058eff8ec6440276bcbaf1b922e42751c5af1a4a1c42726c9cd175d38263b1830d078a09ca6fec0c11bf9379649b8f510eea3792702c62d1eb6071c97a4dfd8b8617ea6d2c7910f1a09d44138da507f1379678683fe85a307041684dc98b9a27326abc2ad24b2415a168c2d11aba1d9c8bd4d4985a207046ae87671ede214226fc4df1431348e637898099631afc4c0474d84ea076c6e483f88c630b443b0917a898f301410f8f2e85a31d342638cb908520c54168863116b61d84428839118a20d0c0f180c11a4118c63a68c55098e0b445ae8cb908520c5436089810c622bd453383ad072a3e32318c3391916264401e8b5706861734060903f16b10b463a68c55065e24dc65c8429062a0ce46308e6f0d322adc628834303c6030481f8cb114ce34845cb863114fa3814721848105a237d2690c7611982209c4148c43187918c67968f51174636245d642d1997231847378699156e0d0c052815703ca03040f18c6313d63ee444f865b121e21843cb879f20b20b4416a836b125627ec43d863113021afc79d903f013d32c665c8429062a2adc1a18c5118c60cbc49b89eb15e22b4452c8b0115fa390c24080c31e5a37d414f81c71e1a226432d88f310c21e8c0fa4ab786724994578839715a1296e03b81388e9b12bc26389eb0852214c3a68ab71f2a3f0c5ac8b5510c232c452d86d516b532c62638a2714d2263255bc74d19723bfc55b839107be0f2462881e3196247143ab86d51a4630ec00e8dfc996310a418a834318a20ce45338f5d239d2ade78a874d898e32e421483150e9a2adc5bd8b9716b232c45708ed7200a2cbc7268afc99631d847984ab78e9a131c65c8315156e2d545be8b7f0ec23eac5958f3115ba392c1cb89cd18a22e040f18d88956f171c78086bf14b7196469089eb085221843cb8cb90ec21c340f18cb11bf11d364f5842910a61d3451f8b7f15022e645318e6510c226363cc87a30f4a0cbc49b8cb908520c547808f750d8a1bbc78694671f6247923a6c3150d82392c4c044c7926e27ac18a888f184e11c487e87971bea4c2413a84c70dd216644c68a570e9a2dfc0a786c11e822dea3a6c88f08e224dc4f58c27098e1ba42cc874d062a175c7049309025643f432a86510dd2296a3a6c9eb21fa309c3cb893708e237d413a84c70dd2166452b8655261212e43a688a7104e20a43c787930fc634942fc474d8dd232e418a833907e21d347e486e6931b12e465c89eb08520c542f08d4920ee26340a78a578dba3a8a4c6ccb913d610a4429874d19164062263c9eb21fa24dc238930902b6309c2bf8797062a223c7ec832f197210a442984c718c631441a188bf03c626fc3d3876b0b323dc44c685e10bca053c9798a62931b27ac6138315126e11c44478fd921fa15fc197930902b632e42638c63117e26fc3d38df50eea017c4c6866393d643f449b84712612056c613857f062a26043168662898f0e441d384c723722bfc41c8de4898f0ea41c98c8b15aa3934571432f909e2b148e0909f154e0cbc557884f158a02540498cb913d610a44478c2708e21e5c263894b18da295c54c8ab70182355c4c88aa0956f2acc518903f156d295e238888f00e601c403780530126013c028842914ae0e9c55d8c5103c636247b894a712a23d5a84fc84f158a32e484f8c511cde2a640f78abb0ec23cc45558ab30c2e2a528e0c1c11599427e6308aa10d320e5c54a4fc98d823d063168980992f03041a381e326261c4c36b937a992b32e47e4484f95561854559432f865e4b2c562432f865e2adc2e389eb109e10a4430807300e201bc029804f00a20c540e08acd21fa2a9c64a8f57139a26043608abb0f4e1d844df8f31213e184e3098ab2992b27ac42781c1159a43f45538cb908520c543ad8f31152a401464b8a98865f27ac42785e1197218940a791c121fa2a9c197875b01923cc454a484f8bc232e432c8ab725962b140a78837065e03040648a95109e330455d484f9972322c54c8a6714ae0e4455380991e810cbe2f0814f00e601c40378053009e0144214831506860d1c1c8832f152a213ca5281ef1f1e2a62197c5e1029e20dc2148315075a3b5c6a48a9915422a9c64a8a0f0dba0cba82bc6ef20ad468e8d18d4aa5bf15f42bd8860a5871974647529180d6019c3434dcb9b96216a865cd5d07b2432a946c3cb21291d463a88b76a4eb108c647525b8cce053a919c8450e8a2dda6cdcd9b0025476627c8e3c811b1d5404651b58eba0232213c42728cd468e32a8600a31b1b1c190c32111a146262fd85fd1d9a149a6a0c66702961a7c6a0512381a6)) (q (ReplayFast.packedGroup 6 0xcbc49b831511a6236446f88a31f220a8c7ec8bab07fe12143168138818732e418a8429068e27ac42f8163230615fc0128df905a20cbc4c080c50762030c5448ba71b0a50b2062c315130227ac8c185990ed632e4214834710be058c2bf80251bf2000c168832f126e0ce40628ba714fa2eac84383af28320a8c7ec898f0cae0ffc5d180a50d9a1b2c450800b11ca2364488858d0d4f41dc06740c593d610a442f8163230615fc012832f126e0c547c88f75114622fc47288d9122238bca338659018908b64168829106205440fd874d04590af636b9312818b27ac849842910be460c49b83150bca03144c0813903120af22c6c483090a3efc72842bd9bea4c2452d8fbe839327ac214885f0cba460c2bf832f126e0c5470281c8849741646fa41c99aae2602001c261065e32e44f58429062a092c8c1885f0f2e15fc0e486a70ed61e842cc82bd147a318c62883431fc23bd402f89c11486000c2c68a7920ee29c22c6c3150b1a2dec2f280c514a7403c4c040038f4215fc001905b0b1a17945bd4a4393d6092c8c1879703921a9c3b58599057a28f450c888a947b0ce41c883af131e0c343b18ca7102a1fbc009849d1f25222e4f5842910be195464a458d8afe0cbc49b8429062a222c7028980857b27ac12591830f2e0724353876b0b3210a442f865504c20b4465c831514860e442178b37072e2ba40df9043242e2f9a0e4c9eb0496460c3cb826105a20c542c681c9057a16645da87a1147a00ac3f38ed6948731440f18f711dad28f6168832f126e32e42148315166e36ac23681e31bea4c247b8827b1e5d0af60e4858d057a27ac12591830f2e1f8478a41c98b1a0af44f584290496217c8c1857f065e24dc65c8315075635544c08c6306863f84529907f03921afc45d90870ed6273436787750b320fe41ff846b08da029444f8a8114c220ec3f3875524bd163615e89eb0852092c42f91830afe1e5c130832f126e0c545138a6916b2260435f858d11162d7c3c78275147a518c1fc4a3d862a10a449b89eb0496460c3cb82bd0b1a0cbc42f857f144e29a41308b591302222c5af8da510a63f0c32a86a10d4650fc69281510bf1222e36887a11bc916363f087e716be27345ae42bd84c20af47b78b58857b27ac214824b10be460c2bf826105a20cbc49b8cb9062a0af427a83ab1aaa318c1a18fe1055a179436988bb14e2381215ec24b0bc209841688a4313d610a442f91830afe0cbc49b8cb9062a0eac6aa8c631fc20ab436988bb0b9a29d4702424b84c20b4412582bd1eba17347298f8c857b222c12589eb085228f43cb88610caa214c18a833907e20af45f3849b060a27441c8858c94872e742e68b9093a3138c9578d8a8b1b170c65c8f6c857b27ac2148a3d0f2e218432a8e250b1a389415e488ba34a092a15ec7ed09564232125c315147a092c4c0889313d610a43cb88611486098442982bd1f86222c531883b1e81222e36486c121861eac432cb7d0cb22e5a15ec315147a092c4c0889305a227ac214879710c2290c32a888b13a20af4712858d9112127443242bd97ce0af42c686bc986f1b045c5458d88ae06f466e92d0857b2f9c24d858d101e1abc15e49d196ba1b2436089d10f562d6a15ec2bd00da28d42fd8a199cc20542445c315147a092c4c086bf112632e444586a117ce324c41d90c71432126c3aa8af528762d6a445c315147a27ac214879710c2290c6ea48659a16004a125c31505a227ac214879710c2290c13084f51962222c41d88650495222e5d78ed7176a26043d586c1174d092e12586a11989092e41d82d10026431c582888b1a3e1594125873102a2477c444488b90da0b4465c8755174e299c812839520e6222a521c6550fc21f9c3f687ef10062f9c00986b90362337461b4a3d84c20b4418a8a431b921f9c76b8dc90fda1fbc00987e7148609841688315112628f424e8b5d1f1a273251ecf171b921fb43f780130fce290c3b58cb90852214c18a8339139a30dc63281b7128e078c6fc8391075e13a4186898e928f1fbc5f38a3d0fda004c4a3870c9e2f224c6e48a4304c20b447c687ed0fde004c0db8be7147a09844368cb913d610a418a842f1e0a0e6478b8c6f0b861dac1cc834301821aec2fd88050caa1c342cc88609f1b3d747b7c5cd16ad3b5e76b8b9c97b32a245238bd89ebb2e744498b589e5f26d449b8a89148e2e7459b8baf1ea204cc09a8f0d21c21e7c3204e5391262e426e4ca4310da0b4465c8429062a0ce41f8802b1e5e3d04414883b1b922e445c68e53139a0d0c7b78c6e9b933d0441d82d104c20c547ae8baf1b922e727aecf41107620a4015826110da32e421483151eba31bc782839906863dbe06084d717ce531c35585fa89af22247848ca70b7e0c2c26b92150d713d7618a89cd29353d06442888309362f9a797c2611e82224c5ac8b570b9a27344c08b5d0d8620ec6498f2f16b53d061308b9d172217344e68981175e1b0c41d8c93174e3cbe44185f1034a330c6f44a4384c20b4421483150d4e27443f08a43173a2e445b085cd1e2b3c54015c83d00553c561688937062a2cdc4c0846d0d7e3f6c6fa4a438fc224dc6d2854904c225ec429889316b22d5c2e689810d7e1e3c13a83f908d6221444488290d121a843198d250caa17e47e149d1976a224c5af46a784c20b4419789371972) (ReplayFast.packedGroup 6 0x263c235830d0d0204520c4c0a913d6460c156842910be15fc1978027117e244445d88f51146239449b831503ea357ca3380af027201dc0c4824a80eb02a401389eb111a460c214885f0afe0ab419788a311ca354c0628937062a0ce40df82311aae09744c0898f139e11ac6fa9309038e02bc31686d3027201d47af43bb992e40fa1d8c2ad004e24dc4f58d5f0dde519c4c089110ba2173c005438d83de2e9c0f58a89004e078c4f58fb906961b4c4308b9123e6421a1a5cf2d1ea22ebc7b38bb4868f009c45188bb1aae239444f89810ba604e2151cfe104bb0c5419780a9004e27ac214885f230615fc6ab89810b860ab465c83430bca1b4c0e4888b14e108c605489eb111a460c156842910be15fc013832f126e32e418a943b20160ebc98483431fc2421c1c685e50761072605489eb23060ab4214885f0afe009c19781c91821023604691b504ba2e9a064c2d1151202a4013832f126e10a418a865d0cb6031c1fd92f5053e3c72063c65b0cba0b4454480a9065e0c543168135018e2c143b1875d174e2ebc0f889de818f2a2401381ef1f722e9c3aa8f2d175d03161688dbc8153000c1688cb908520c546fc8347072202a453d80c5018e0a8c574839701920eb459b8b83160a0c343b182311d2a3a5c2df87c119ba485499f42a380060b4418a8429197237e41a380c10152031453d82a3160a0e5459b8099138d0a8e00182d1015229ec0df80c7062a10a465c8df9068e03040628a8907220cbc49b89eb061a1d8c4e780c308d637d49848157014a08440098cc305de172462e826b102a2ed40fd879704ee09ec430821b170608b60a892288437009432f85e514a622ea108c1bf0436273a063c00305a20c542148cb91bf20d1c06080a9018a2ef453d8391065e24dc4cd833907e2031c59b8e43072a0e5c0ab80a5160a2ba418681bf09d24ecc108821b834242f2108cae9037e0c342748fdf0182004c66182ef0436084485e421b96e62e9c0608025045a178406788d704361cf437a8d690799086e1358815069601f400e821a845b2dcc5d38b830d3a312437c873d20a908465d386c1175e1d7493c8acf0586041c10840c7862a0b440018429197237e41a380c1015203145d38a8914f600941c889eb1336031c58283ad15d206fc68d812301fa004c2df82a318b61cf432a912710c22ed43cb91410d0a4efc90a822c85470b440018cb9062a10a41a380a914f637e40628ba7018e2c141d68ae9151200941c889eb0b7e030c1858c5b0caa4efc90a8861045b2e745c18e4b1319030e0df80c31fbd031e00182d1062a10a465c8df9068e030405480c510a629ec0128391065e24dc4f5899b06720fc4186822d15d203240638b83054608c42df8e9510361e5c4e887e313ea218437c846b176a260496f8df5261209dc1d8c62d0da508c6186926309d206dc009804b04610a8e4cd873d0eba2ebc36089810dee170c6cf422d85a2000c0548a7b061a09241b08315085232e46fc8347018a2a2425c8025072224dc4cd8109045a06fc7ef83bb08d6498c49889332612030c46a8157014a1cf40678d8518922dca062ca7b07220ce41d783b1111a263c9c38aed061a08b40df8fdf24c6030c8da87630eba23045d58eed1765030e2df8e9510363a5c87540a999720c542148347004a37e4197893713d6460c42f857f02c6030c37480a9018a228c84388e511b20a8c1d889810eea0fe41ff8189014a1a9c09c42a3865e27ac214885f230615fc65c8315068e009406186e902c6031484380a900060b4449b8bbd09062cdc4c084810545120e18a82d101520cbc4f5842910be460c2bf8cb9068e009406186e902c603148438e4d0e2a37e41c8858d16c2120c57483ad160a467c94c458d80060b445de8a89065e27ac214885f230615fc65c8315068e009406186e902c603148438d53015237e449b8471074e37d498492f3160a09ec0528baf233e1d8c44c883f0daa13b4792448382120d8400182d1177a27ac214885f230615fc65c8315068e00940b1832f018a22e449980c30dd2421c0548df907760e364f5918305a224dc18a8981000e0a8e3ba8df4818b32e418a8429068e27ac42f85eb0189045619c83af131e0e641c640c599720c542148347126e27ac8c182a307fe02940958fd9031211ac3d080a90186217c0b18797018237e41c88339018a0ebc6aa8399076226044c780cf0d7e234c46f81390c4a04541c6cb271df2514208ac11515ba2d54116c30d0d0104563b183f1045a1c3438581fb0a42036405f89c9007e2b9c8a0838c818b32e418a8429068e24dc4f5918305460ffc0528fd910be058c6fc800305a22ef45c1848108e2031406788d51266001c1dd40c593d6460c3cb80c305a21e845da86d7062a24dc7ec8003177a11c45b08481166e120c65c8429068e0a8c1ff80a50256062405480c11bf20e441978109075a012c5828e090ec6195c11681fb0e1608c45d7852113021b3436580d917b202fc2cb803f002502a665c831508520d1c4f5885f02c619548c180c11bf20b4419789370bca02a406282a31fb20ffc0c4862d0272238c46b80cf07623ef45ce40c5815217942e181630caa15fc06080251146236406783b10bf62e0a061ccb9062a10a41a389eb10be058c0128df90186179405480c5022a033a062c9eb0852217c8c1857f0006)))) (q (q (ReplayFast.packedGroup 6 0x1b6c36c912284bb0c7495c423189de25644b385190f32155209ec2930516051c09e856100d9024e00b8b9c809f213c56281c1159a09740278a9904622abc7378851154e21244c883d91052024a12ec84f158a013c3b38a988463184c1188a9481272a840498a9c8463213c562804f19162a62049c231159210cc12e8093072611dc1318fcd0595098e1188ac9086609741c984cb197a453212ec84f158a098c4278ac5009e2a6412e8e6f154d08c6427823086b720ec127434b89ce206c0db85bf00250d1e33c8a9a85d720b428142bd8caa3282127d2c51c321fb4696424b94fe17fa08bc14100d9025e414922901ba36e204ac387251a0e3a037c07100dd02462e09217093a2f9c00986b90b265042039c76319a901c68c281f902a101be06f9185040648a2029c32d248901463a38844809f0af4131804f154e31845558ab30c2e1a6454a404f809e0ecc1cd8a951e1e2a82027c097153a09741758249009e132c96a841f084611ac5528051154211dc8e04051864e35c47ac81d50482022c1728f46809f025c54e825d00de01c40288073009e014c1758f57012a02444a7894b120a31b408b873d0e862aec6f98acd049633840f18aa1043e093a125c06f00e20144039804f00a60bac7ab8d89294e33845068aa0822f241446e8a9d00de01c40288073009e014c1758f57012a02440498f9704aa078c10a821f15420c941e18c5706b603a40608117152a037c5558aaf0c1e2aca04bc25d00de01c40288073009e014c1758f5704920ce41d384330996253c4828097294a1d0c6884097812e2b0c21983a704ba132c4a7890500de01c40288073009e014c1758f571b12078c7cb87491555025e21983a704ba132c4a78961120a01bc038805100e6013c02982eb1eae024404b824b0f2e49dc55587491f2e078c709850d0a8e14d4559432f8fce3d02175cc55057b213c56242a38cf61ef4935429f817a082a131c0171591092e21983a70496097644791c084970d9c2654231802e2b12115ce8b0035086e3d58a56842316143c941eb94f234cc53a414982921a7c32641e5811a0ebc46441c9810217ea0c8c1b70d6206268a08818825f03149c2411f8516106a08ac6e30ad6043ca0a93be8193032432e865b117d032642f885b086e1e8c45f40c78e161c3429181fb040a3d8403640c59aba1d9c42490cb10a102be0fd82051ef902a666e87c128f10236001800505a24e1203ac50d0c01001600182d113d601d453d808d049202a48498004811b02344f5842905a2000c03a8a7b10be32e419c8ee704620a8a054c08d13d610a4168800300ea29ec42f91830f2e02a449b8cb9062a0fc4124800502b63f8432e83fb25ea0eac5ac81c716aa29a48da8b5707620eeca12400593d60b44001807514f6460c214885f0afe02a41568027065e24dc18a88a31aae23944c080af090a11c453481c90312001474340af93d610a442f80a9126e37d498481c70c5a0622046c9eb05a2000c03a8a7b230610a442f857f01520ab4013832f126e0c545448b6108e237d498481c702b622fc4518d53137e262c04689811ebe198a046c2ad0dde1dd43d340758152009c0f182d1065e24dc4f5896d0852214c18a833907e2031403a81bf01922c1418683dd139e3f7c23592af1bea4c240e3829f022a02345d381f50ec623cc47b80c304d6330c0d280c7117e4b7c08f80af026a2e740978b830cbe17ba097c6672085047e0df89cf061a0f743b1826b0186330c0be88df151222641a58138818f2a240a9812f0262337444c8b9d0e2613b429286672669023649b82d1037e2c144e7846b261204ac1ee830d1fbe02a40f189eb0852214c19c83f10dd2047c063815302b604c42338861173a0b0c50a808d018609ac40a9263198608ac3ef90bd034a483463c9172823f24dc2358df504ea4c2416880a903c60c3418a80af026a26045ce86bf0d8627d4360808d176a06443c78baf04d6330c161822f0a16176a063c0a9126e0b440df8b05139e11ac6fa829f038e4c240018a89065e27ac214831507e2031c08f817d034a07947c4886083cb1e8c1a3411f837e2c144e782eb07ba0c3466184b701860df41318126822b02a449b82d1037e2c144e7846b1bea0a7c0e393090006078c1f880c102ae029408a8ba7018e0bac85e837d2011031e1688b0507ba02a40f1830d15120cbc4f5899b08520c541358acf16e61cf40468baf173a225c09980c71ad20d1c4304115818206fc4e783dd061a1d8c10880c3198609aa064c429065e0b4405481e3004e031403a81ef19720c540648391068624dc1e38b371c86055c2408df516e602945d381e5021204545da933b0f562a2406782bd11a62e741a58898822b03040f281eb151227ac08a88610caa086c7de838d0cb62e7208aca890f3e1dd41c68bff1301032616880c500ea06fc65c8429062a032459b83950686030412480990251032616880a9018a01d4429824903de2e9c0f281eb1512009c197897b126e27ac214831506720fc45c8811f011a1d545ce8099175e3b5c2e6868d022a3cb44de85971fae032498488610c6615e4786411f818a0b4403a8853049206fc19c83f1013204542df80c324fe4ec208ac1bf1a36498c009868109ca03f41858dbb023d01d606284b9126e32e44f58429062a0ce4446885f00ea056c7f0823107f6) (q (ReplayFast.packedGroup 6 0xf66750850d018a283c45988cb029a176470086890236123c78c9236871b20dc0a78ea124b6052494b850d207e219c41a80c5107220a476191f7052a283c809811b0c961a2491b92fd13f6166428f429582d220a48858db9185602d20a4c837029e3a8492d8827052a1eac382910b0a4636240638f371416052214ac837029e0a54645876710a20f648004295906e053c750829522aa07649494295906e053c750925b1052209c80090131a0651fc8a08ec6821f20e41c688390b462cb4414810f052a02a44f24295821e18fc41c85a3106a20ac41484b11cfe1ec433e8a8f0bf603740ba816f0d6e1af42df88031bee40043548701003a3bdc49f8294821f19c441c863f1616168c5968fff106a03144138b29021e1c2c38680c70a4614845058af10e92052459a87cf1b5a269c31887650a06205415c80972481140e413870b0a4614840a4870d106a20dc41588290c56163490a8db90bf64afc0b785028b1b20d441c883710560afc15c903b082a123c94d4149906e20a44138fad0f1e496c8a081491856176a087c839165219c42d188270962043c2c689bb150e01b22c6cfff10722cc43a085a309622cb429a863f161620d406287cd2282333c4d38c0f011a27f43b2858d1e624902087c835105620a4413806900ce19f454785fb0a4e404c0ba816902de00740878bd32422105c43785028ce320e431f8b0b0b46214c5968835018a20a441387670ec23b0c5788b3109622ca4597868d24821a6489b8b271dd61d940ec82c728f2198a0ecc839106e07648a04663904e4a4c163921523e118fe41c85a311da491a309c76119ba344a2d1c839165220e4596860f1655163642991371a823d5228cc74919e9131e06291bf1bf61d942c684c7161644dc16889f91c81131e2638b110a322d4a2c6caef15ea0b4444793ca898f131c58d8b5d0a3343944478db6898f1d2410f84c71b2a14d489842f5960e2ce45d882f516e9140e7ee86a90d6d05ce3b08d8f03b207040b98fdd0d52140a0b9c8270d6205cc77d93cd00d9140e3b08d8f03b2214400b88271fba1aec009880305d21c2c386850325224674693450383c6070406286550bca04241c880990f9a20ac90a85f7057e048481d8f9d01d246fc3b2820f160e2ce45d882f5a81e1d24263420f8722083c3ee8a6a841f0b4470a892906da44da0ecc0990656005c0e087cd104e022431581b50a32140c1c888470b1a1aec35b880324b607646c4870b141634943c941d9802e070406286b70caa099c2f585e50d76200c40485c10f9a076417a820f0b4517ae027803514662c5457d8b5717261fe459645e5809e00d45888b7514562bdc5a987f91651099e027803516322cc41338a3b16b62bfc3fb8ba88b47168c2e4cb1b16022afc5d845a3823620a429a9375181e27f47aa913726be485414582c5231203042cb888f08ee28e443d45978d822c3c6f58af485eb46fc3b28d7902360bd490e8b5916ba2d6c5ab8b530d82265a2c6c84101320cac0da80c510561a2434f81a50346067c09090f11bf61d9443d89fb123e24ac4d494690c7e16343d58d788b1b1b9c9ba936083b300743e68841002e1aec35b85c1100615b488f81d9144250f413a8d89237e37ec3b2921502360bd4725867127a2395a281c1b5024e140c4284519836a0f6c83681270a072014954421194263d4c57f41d983b2075c108438187022e9a108c211223d132e5e39274896f28842c2911e890705cc35d4467903249a404e445f91264e921c0cbaf0d820e0217ac2f517510e061c08bae87630ec42fc43cd95462d5a1ddc83d0fc246ac4c380b88763163c293438d802e2ce21c0cb4d16c22c149b28b368543517c5a640ad8f2a16bc81940ab809e00d449b831b17ba3ac42408f2b214243142d180f700f602b405589111302390c20082a11f650df60d286a884e71e5c2a4879081ab46b406a413b9ef604ec0bd41eb88d621da006d21b0cf640b454b85f91f8e003422f403594da00d4544861514e900d601a8c55150100d601a8a74823b081c1e8830d0ec60e04139826b03d64a94a3a920d009604744c941eb87a21d8c103830d04e60e0422a8c3d0db24a2c068804a807729fc2fe403983c6465a01bc52101b100d601a8037152220d41be8848806b00e401a4037806a00dc01cca890e8a29b201bc03b00720ec453c85cd006e1a343068979181e2774542837d071a1ca436081eb077629f21c6c03b00720ec453c85cd006e1a343068979181e2774542803506fa1f341b38a7d0e8229b21b3c6d70f563fec40985bf1a4a1e320f5c03b00720ec453c85cd006e1a343068979181e2774542897713f625f4497803506fa2084360871714fa07ac3d5888f14d23cc47d58a5514c20dbc1c883970742212c52e8cfb14b100d61d88a790b9a0df401c8035006e00ec1b38a89071a18344bc8963181e3334392872714fa1afc36487cd150a1eac385850d102616ec2a38a6c87771ecc54643b187620d9c54443b186fa1c540a7903f0182199c2eb801710a22a341c88849107229841d891071e62297453489d7190a45321d8ca550c2e29b21bec715007200ec39e837d14fa1b0466689a7133629b43078a710762374453c43b186ce2a2401d80390e7a0df453e8ccd135a255401b85cd0c1a0e3634681c101890df61b3876115110d9e30a8a6c84c7) (ReplayFast.packedGroup 6 0x20a46818017104e0b2c5c58b9315be1b0402383a104a612ec48189010a1a266c4d291f1224e1c8c9188dd9171d05a64148d03029220d47338453068e16240b481b709ba2f0435442cb821e087c1ea88350292031441c88371e3e14d430b8ae115c61a343608ccd2132269c4d689af0636266c4aa89090eca1834676836303c63f2c2a28252852b00f40c088ed247506063b389e6819300f4476923b007a23b4993810f043e20dc08d8839007a23b471088350292005c062818102164df45a98b6b145603220c0c837023620e401e88ed1c4220a468180170292043c41a80c517262d5c898915123921f3433184a90ec9042e360821f1c4214d49be9203134e266c633861715b22b84064c477111e2f54469403d906a052400b810f018a20e441b80c90caa00f4645869904ce17ac08d85e50b92042c58b8a1b1642272c5878aef111e51745ea821f11a5042e29a86c10292043c41a80c502162bd457e8cf7160e223c2e6818082171b044148eef20cd00f641b86490192485414d8655021e20e4085803d097239bc14a85cd29220c4c55b82cb15b62b8c56883718a6a1b0484c42cb862603c492e86c1104a24bc1b78617043e2bda01ec0c90caa485414d810b002e043c41a80c5106e00f43608c0d14762ea45ad801515c500f641c803d0192485432a88350292043c062883710560b2c14a8b0f15b21a342e68313222623bc2358dfb130a36a482e42cb802e1f1c23b8313059603c45498aeb111e443a165c4771ce20dc2085c017106a043c0628b8b17262c5456f839708562d5c8988477071a39c4219810b059510ae08783970d82005c5c98835018a12e47378afb043e07bc3a18961021a4b3c42b8d08819320d40a4810f018a20e441b88290bf217ec28680c1054e03245c68b8b16ae2c5434c8e6f15be2bec10f81ef0e8604347e540c9906e20e441a80c5021e052441485f90a1a17ec06082a70856322c34c8b5d16b6046c0648b52885720dc41c8835018a043c0a488290bf214342fd80c1054e0a542e68fe708562d745878b5b007a2b6418986c101e2122c412442b905217ec7f38837107220d4062810f029217e428680c1054e0a542158e6f2922173441b858f15ca185c5b7458f90722adc08783130b1e03c45688ae303de1b042f3458f821e0c4c245897d104a1834360853516d9122e0878313106a03144158c77125e0d0c1b68f2b083e11ac20b8764852b05240878839106e20a45cb8b9916b22c5c34c8e6f156e2a4c57e821f052910ae344868d0d6e1acc5ac81bf037a17048b142a7802e0e341538a390d1a28dc45f8b16871b28cc5c988bf16290a9e23b8017054e0dc444788790b5a27ec58b8b1b12ee1734306853516210dc65d88ba9173e2c8436085cd062641a46ac42a78972005c0788371111e2ec45d48aeb0d82322c15383f10bd90dc60788843123a11dc00b887913f626a41b888bf162e2c6c6068ad3221e322c96e437197622ea45cf8b210d82173490743518d82443a0b4c829242a10ac0364149829205a214aceef1a2905a641b925b02d1097607883a106e105a600b838d106e053c0878835018a20e4415882902d20a54898903f1d42283c060937b0a1a4a5c1f8814b2026046c32586890d36004c12e848b0b1e1ce414182ff06a243e47ce879720fa0d4e9b5888f26ed0d46440885106a60d44162425d82360a9c1bc888f1ff22d74064c5350b2d00d601a825c809f013c0644997809e2f624c9c04f210d02c601a804f016126360278f48930f00d402790d492f3013c6224967806a013c5544963809e00d46c94961806a4b6a019c04f006a00ca4a1c04f006a46ca138c03504e124ce01a804f19f924c6027803517dd241601a804f17d1237602780351aa1235e01a804f1cb5235602780351741234e0278dbe889f00d4027844e8aa700d40278552918f013c5164011809e00d400848c3806a013c8564187806a013c0c34111809e00d408848c1806a013c83048bf806a013c91748bd806a013c80641ad806a013c0d648bb809e3e123dbc04f006a1eda00ac04f006a00520aac035009e055245cc04f28c122960278ef48fa7013c01a87d29147013c95e48a1806a359a3d4c04f0f51227e02791449137013c01a8e9a805b00d4027802c913300d40278e0c912f00d4719488b809e250a437c035216d219e01a804f1825213e02780351a8d11f6027803508f9212e01a804f1e190aa602780350551211e01a8d84900700d402790b28ff3013c01a92248fef00d402791c68f6700d40278ee88e9b00d47ad4727806a42d2018c035009e00c238bc035009e334a22ec04f08b91c1602780351cd51bbe01a804f1fad1b4e02780351e391b3602786d281ef00d402780f6801700d400546cb806a226a358c035113d1a9e01a88988d3b00d40278bd68ce300d402788c68c7f013c01a88c28bb700d402788a48bb300d402788bc80f700d4027807a8b47013c451451f809e22fa02fc04f00bd12c602788ba87b3013c45c42c1809e354a14ac837029e20a42fc85fb252e0a5444091f6852b20dc0a788290bf217ec9bd9297107202141608d2b0d323f9a0b4c837029e40fc7508705252e0a540b48cdc871b20dc0a78835107220ac414882724b640fc7508149252e4dec0a5838d0f2e021416182c1056e10541ec8705221647dc05a92b503c1))) (q (q (ReplayFast.packedGroup 6 0x2c5c2e58cbb16b1172e4328b1717361f145cf80c5111e172c41b48658f8a16348af8b9b173e03144078afd172e20e46ed8c0913e221946138b5890cb16345cb87c5173e203c57e88391bb626644d280c5004231545cc8de31ada2cbc10a83c900a520e64078afd0b1a2e5c3a1883798aa2e6241ac02119751f3e5ac858d172e203c57e8a37165e453c46e45cb901e2bf42c68b970f9e172c8a88b2e901f008445347c59086024a3b3cae91c1e382a391c67111fa089234cd30525a503e60da80f9024119ae36a90b90e19198e4a182c0806709e413b80328c930084193829320e918c60a885fe8c270c9466445ed87ae4a1a2f3c2151c4516b606f85ad1945172606f8d39078216b68fe81508b3f09ec4254071906201c22cbc83f02a208ec175458f81be0f5c103835e8a8b20a42a2815086e3148c1b8458d804233022c4cb690e922e322a2c22f22d1140e0338ea7057230f2276c83f0e6513763b183bf1689131e86d93008977055426244a981c229fc838806c88a320b422881508917036441944538e8e2bda215c0dd02f5102e372879287ab2c448c18b3e871b1b6436d80d086fb20fc724432b865a0cac00943718f7e1c4a1b3cae50c322e321b1d0f902310d4e0b286cc8657128426642f5976a2c741cc8b348597166442d429585422342144c7a10f3e0b0212ecee5160a320459b4255851201b2107ceef125105263588670807b2c542e68b16805f30dc5c64021807a052404c8021267a052404c8021005d06064d28be30f8900860108839065505ce4c289ef13f618d43198eb1117505267378020807b0084737803d004220e404c832b27b5043e1c982a9125600b2057c6a705810086010803d0b3e02ba064c51518921bcc15688b8815f0084017c03d19310086645803d106e02bc1ed88510042043c41a80c5005e11dc89d402f906a031400b935f27ce44ec0878835018a05240b9821f0ec21cf472580c90fb61f640c08a3317122de45b48b8b0cb21b047ea8517041e333429882551fd627ec4fc899d13d600bc624914b00610956338869d006a0f6447789ef2295083e4d38c0f13d627f48a58feb03b106060878835018a05240b9839b107220dc0c08b6b0c1e2dea0ecc63f058106063b08a3113f6267449589a91a0230144bc88210815032643b89fb125626a40c080c907361f120c0cafb22a22e2a0b9cafb01932bdc3078af8815f052401e8e4b021e20d40628839106e005c057811b26be4f9c06380c902d21b040788b53162228ac44d40f181e22c543078b1282d3219413340f18626392c360898111a227e44cc887918ce3a3444d8d771891032623b89cb16ae2d6c57a8b5306260dc2063c5c9174502be00b8099007a05240878835018a20e441b88270ec221441c880af187630f46c4870d09da1e5c0788dfb019246fc06340f18376005c01e8149106a20e441580f1024205dc7a786b7089a0df2078c01d107220ac81380871cf24ada064d129062603143b28d0f098e35241a9892913f232cc520834f28d246dc012889f12d102be3b08851072220d40a48017007a031441c88371056282c05787970f561efc06491190182397c7ce841b237e031c68784c722520d4c52040af8ec200f4413870b015e0ae4a50820b0b82007429240c99416078c3b088510722005c04c8109029220d40628839106e20ac3d58cdd0f8206ec105812101d2041c0d192b70d6e1d948df8dfb0caa083c063d36b05e902be3b08cd5141621441c88017007a20d441c88371056209c38588150a4a1f340ec801d04160afc2c68f9d237e131c17a403d829220e441b8829104e00f43b080c901e202bc64580a9012e1c2c3868c2b0a420ae4069881502e617ea057c0f1019200f43b088510722005c0a4810f106a031441c8837105620a4413804b1b1e031c3d58cdd0cfa17ec057817502de1af435b85bf101e1a24354826d127e08543b28dfb22fa4e2449486310f8d03c606488390d321f1c41a810f029200f40b488390d3239bc00b937d01e248ec3b088510722031441b8313180a24a4496892b0c62303c4fd8765030209745b48b6b03a64682078c837106a03140878149019205a441c86991cde12043b2818104aa03c44d7825d16d22dc478f86c91049097612e8afb292a2e3a12ac3130f8d03c6737810f106a03142408765030220e434c8169019203c458e86c913a903c649789091cde20e434c8169007a1d844288391021e09545b48adb15ee03c487442559cde043c41a80c509021d940c0846b10721a640b4803d0ec221441c88149106e209c12e8adf15f6011c10f874904a609540f182f31a4228d461e425d9e3e14d46ad861721321b245734181819200f43b0814906ce1eac6c48a0b0a0505a6064803d0ec221441c886e9106a052400b810f018a20e441b8bb1171a25a45b7866b163605a434c83e482d328fc5ae94af111e341c4fd8a01123e24ac457908911aa07145f840c9807a20a44138d030c2500f641b803d019223b432440c9807a06044768149021e20e441b882b01924bbc1ea873d052a087c0b493d706ae078c7a182cb16d22db456d8f1f0d820e8412e825105e6138c275846b032e3b8c83c841b0ec909765b4810f107220ac481890124da2f8c3b28bed04b90b2e01e8181105603241ea816906ae3d0c0f1810f052a087c977873d11da) (ReplayFast.packedGroup 6 0x34d431f4111874e1b044f789e9133a247c4d48c6d1ad60d046728feb022100b60e080c500362dfc0a78b7b16aa10cc4478a2f067243f44f789e9133a26a46368feb1a6a0acc5b38741005a264457c91cf074e33646b58110805b070406290fd13e622bc4f7892b111e006c5178b2b236200b473889c308ee0e4c6458ddd12910ace00d858d16f903c623b8b2a8037214c2f081c1018a03c4447801b0b1a166430e8b5316b62d7c361851505662bd41f1833f0e9e2c3c4d08c09115a27c462a814f00a63e547e18c410bde0cf4430461d9cde006c2c685990bc2008465d880700a63154968811b25d24b3463085e125ce171c2f08d17062634dc6208af680371634010801b19760f8e01080f1133e0704062888f263d006e15981c1018a03c444788530bc231540a7811b00a6171c00d810907c64b345a98b5b15ea2d7436081ef1892266446883131e2244da1f1c0211dfa2c3a00dcc3f0382031415980f118aa1784703888f25ce17840a780530b8e1b041f18adb16a62bdc1d681ef003632746cc401b829e006a1f1c6c10bc2053c02985c70a2a187456c8ad103de3f2c4cc88d100370c4418a83130eca006c68b4237846e3ada159c1c1018a03c4447886507c60f7c98f40d18dc21b7c06882b28f8b028c1b645e585225012115c06b22a503c601080f1133e4d5a0b4c1b501fa049a078c5e10b1a05a497385e5100e014c32c85c701e226440b4822b13de25bc48f8ecb03de1f1456d8f3918c24c7a3e2c8370e9e18744b18f108457014c32c81c1018a22ac87e90770eca107c115931e8bcb05a461f433f8a2a1d3c75941699e1e03c601080f11dfa03c4737816924ca2adc5774169900e014c2c685e1067e27bc0b485c70bc223bc6448d16867f16340788e6f100e014c2e381c1018a47d483b82af067e315461f85e1212649ec68b831311de2344467882513f62664607892f218a3b2c08d8e0718ce1c146cb433f8bc216340b4cc551c0e1b0497340f180424334078858d10a617840e080c518aa322c0a7811b018e05a402986c10b8e19643e2885f0bca27bc28a833e81e307040628b0b1f462c442c68b190bc20f2462a8c8b029e2c6c08d80f08793008486642458486091445982ed1db9006e01083c9091a08ac1c48387088a006c3958331048120de01480250bdd201e2f084ae8fcb04ac7e247cf814a055c09b41398272238434e47c58d8210cc21c8b2715ea0c4c1ca81ef130209c23abc01702491c3e0a384168b973fac16d869c824b4f9c092937c8a871b047bb8d96824b322c78780211dfa31540928b63160e2ce45d8821f03822efc2c68ba9164246042a18b74841f0c4c1078c0489b308540e844cf9d3a26aa172c2e51cb907560ea824086530ca489f426984d2008436a87571489119e486869c8017002c8b341b3893a06ca1f0c3d317d501d6060807484c720b413143af875e07bc4b883f4879f20b42fd4247879627241c541cd82a217ea0cdc24722ea1f943c7410b8a3e2462072c4330692407406086f70a1a468a049c2b10171014e0e0805281070084424405380a61d94062880f15fa16345cb8843146e024c5cf808316b203940858b1703de0c541d388d4810712e44218093173e014c3b280c5101e2bf42c68b970042315465d8c6117322c5c59784290df9014e062880f15fa16345cb87c5173e172c0858b170336014c5ac87cf111e20e43d687970106128424f9141002616fc9fe84668107014c5ac87c5173e16345cb80c5111e042c58b880f15fa20e43d687970f9e0cb40cd828d0b9600840418881079e01b4145905d0d4a447c00d87e503990f3e3e28b9f018a014c5ac888f0b96203c57e858d172e042c58b88390f5a1e5c0cd87cf010622043d187a516d607bc51b815302d61cac1988241258e0f3c570871713de43f430e86cc81070cb415d870f08d205ac19840538336111492884b9083e042c58b85cb0f8a2e7c062880f15fa16345cb8021099e020c26c83e113763b243ad8b990dfa0c141208053165d1bf636081ef06260e541a089f7259e32e43d2827087c3201c42840838f5e170441c880f15fa16345cb8b1703de20644409141036e2ad427483e1068e020a267d2510f5e124424784cf228222e20cdc10b162e203c57e858d172e066c59788bb0f2e1bf42358927106d1bf606287c5173e042c58b819b0f9e172c45d8e7f037a48243d8880f0042443427382f3101a1bf40e88b98917703143e28b9f02162c5c0cd87cf0b96203c2c6889f11da22ec247829119cd23b606287c5173e042c58b819b0f9e172c8a087df092206dc5cc84e705e61bf245dc58d101e172c08580c50f8a2e7c58b819b0f9e227c45c82f3106e1bf60858b17101e2bf40cd8b2f072a0c4c41c858d172e07bc360821f04a2240c4cd86fd13023f2c5bd85c30a1a44d245cc8190b7e170480f8012913f01ac185828b223e4d9a0cdc839101e2bf42c68b9702162c5c0f785cb0f8a2e7c0628a3704562d6444783a708662dac3d68797033611ac250849f2282004c2df881905e6130c4a78f0f0e2e2b820cdc32d0042101c20a841705160a447b9888104820e3c0cd9141194a004a440c75b0fbe2052115c021079232a4246822b1f89042e3e2883510ca0f6c1e18b89018a2cbc4078afd0b1a2e5c62a88391732042c5b54865804221322e5c02110ca)) (q (ReplayFast.packedGroup 6 0x106c36e828b0f161e1c20180bf259a0412201cf7b00da100c2d4921500424d42201c5bd0b7102de01083271d52100c22093d701c602dc74c440386fe00844b78403105a054432480e321f2112c5fc926100ca065c73f84b71442160435a440380420c9c754896f1fde1cb46e38e99017e068425a80650b060a2c2018a1c8b0744943c8921921f101962c58064896b1e2c89290f90b0a160c2ff437f92de008413085d71a823fbc1bf84b512ee0b9c89290f90ac6484a1bfc5d7091e4d642b4866f2456194c928828b0bba106c417837e92ef00842eb8fef12de199c328856b079225c60a8908e92df25bc3ab43338dca0cca4b7cc5512de31840638cbf1e1e1f1a4b7cc61197e258e587896198aa04424aac01b18aa32fc0888b1286570224043832a929302ec1c7493f862a04cc477908a927b00940138348924f1d945a6454b818a2ef2057c5510a9602ba48ece630f261e3c7db85b11e8d1f161d590a28e4f0c2416246478dca45e225fc0a70f890ff62388727097e23841ec829d07f9133e53f87030c8d0e3636d86d5104e0e344e483c1099d245e3708e9e91fb1b6483148ed86321ac201cc0390e1923060f782cc9177121c89e447d8d9611f2459c4070e56067c0b58018915b42844274631a1f2148c388820106aa18c2453c3c10b592206461872490d30ca4116453f93c622bc4ec8be313b624dc236853e90cb0c0c82a453f8636108c7118edf07f2085429f480780d601a490a86b50b0236e451081508bbb0bbc0d285b700251576740926a80e70c34039413d86264282029cb6b00a6201c5ce411785220a2c09e80130aba47fc08b448f891e177224dc5bf0b82004c7338e2509360c14a1b48538f460f62428c8b9037a39fa197c83b065d20e60a88c9b039120960df83471b66399c63e809885931b046728930849b11ac77c418b861a3f7a09cc421062a253c4a6891f126e0d0c1fc92fb05aa062c0528157027105fe2108315075627ec4fc8a01123e22a449b88af1aaa0d0c42283f925f6131415284c3049a0574164817f122d201e30a8b8886670ccc7bc4801884a37a238bc1a31a8907260a881c88dcf034c07c46a58e8a36b2313d1ad151518763608ccd05b21c8a076c65b01d917ae9238021133e2c2c77e8b2710921d6c06345158182180227ac32519ad09ce41288f111de24f44ab89ef07f218cc430827504e513561df8240877321744308a7b04c213d21dbc3b7077103b64c289ef01d9127662c874c88e7088c239836a86f716fc2e081f71cce31f40cb81bd19860dea1f1c3b50e8e087c4228be5228d0ec621b9480874f0e34945407580ea13545d7407584922e8c19c8655097248d41d8879700ea32e44ed93ab112231944358bb3083e09842318a491cca166c59992d11a7901d6124923507621e5c5d181ef074e0ce432a84b90dce12741fa83e313b62ec44cd807516fe21ac20f901d1b8501d6434841f203a0d2403a86f687c70e9c1fa89db1972266c0f78655147e10cc3d28341203a0d2418b83190dee03040b188c10a1a18045bf43b18caa0ec412483390caa12e426a8baf18ca12741f186e689ab12e4063449d8972433c63243e3974607bc32a89211812514c37a43b1974607bc1d38249067212e41d8902913de127465c89db10ba4eac1f1449d83de0e9c80e8d810f5a0f8e5d7801717610ec65d1841f08662ec400b8baf1b022fd496840c7818e1d5a1c9c39303822ebc0df83668727126c24e80130b7e2f9c35d435186161f2206dc0db071a30f2168c3bd0b8216fc931924c84cf4bfc716411b861a4e8a055c9d917c631b44ed9199042e02aa088c111018e2d4c26a8f108223070406280c716ba00b4593880f15ea0e542c68b5b02361b0437e843912c2215c4938d3710e2170c2a140c78382031419c88530b1a0444133880f018d099e088858d07260704062888f005a0f8c02982670eca48e416889f914622e32153c91f0551099e407802d0b1a0e4c1f1811117460704062888f0672214c580811b0f5a1e5c153882d1ec904461c9858d005a070406283390042214c4078849109a0e4408883e304ce1d941968ea9054e20b40a88f65052639fc400880b015a19f40b386b4854f00841968ea907c63c3c6f683b10cf219f490a911b1cfe0a2c2fe8fe7083a106c25082bb22821a92133c053111e11c4168831513f23ff4518809f15f628cc0f788d4822300b41c98339079214540298021109a0e44407858d02360704062888f10a604441898477054e195413383510bd50446219888f16622bc450f8b29165a3c143608fd50f5a2f540f7868d1bbe1e8c08890fd0cba0b0431f82b308f627ec46a899d1f360c646b586a6854f07040628339067e00a401282a68a2b00844248ec322aa39fa1f1c6671d4240fc2eb8c0b28610e4e01088a707260704062858d0b32309c4f789a9133a046c9768d0904190e4e0e080c50b1a166461389ef17460e4c580811b20710e4e19c8c8b13220f220d5c1ab08f6254219fc477117e37f4087402d8b1a00b219ec47711ad00b601681c1018a006c5bf814f16f62d54219888f145e2df4360833d19162b744c88b2b113611dc3139186867b006c0e08b7d029e2dec016865b0cba03145bf8b550866223c517833915f2473c5fe83a717aa3f545b385a30582236415989fb123e1c5c8c942b39fd6) (ReplayFast.packedGroup 6 0x840e0875718c23bf465d80c50bd6213456d91bf162212041c8808d222100ce046942e805b0984029401f8efa00cc3bd401b905e034200cc0170eca00843ab8019005a31542c6880f02222d745ad884d161e1b041ed83c30bd60c6c3fd4019901e1d5c00d801916aa007c5898c55018d007e00c875700362be45aa801f15ba0ecc00b8765084607040628471145e008462a8cc112aa053c5bf8b7d0bd6014c6f39151043e3f5449587d91956253c4fd87a31fd606b200fc021133d006600b87650eae0704062802118aa16344078849109a1cf41c88019197e0f6c6fd80ad125224ac4cd89eb129e27ec71f8cb30d12007c029809f12d21a34349901b0d822bec5ab8a3316d22b7c6b48423035902b600b87650bd60c6c8038f2b1efe51a200cc021109a1d5c62a8111101e005c3b28aef16362c3c00c913913de24ac70d87fc8033005c3b2875718aa04445878b1b00422c442c68c0d101e2bbc426839110921e5c7618b15007a424430b8a6a802f005c62a80210eae044472780ad002e0ce400c80b511f6008462a8757002e212439e896f003217ac02980b7171a2c042e6858d25a2166469b8ba2816f014c0108017016a212439e81c1003225bc2f580b70b86173457d8f830a861d845c540b78042315400b88490e7a0704062896f0bd60c4c00c858d25a2233c6078be11bc6083205ac0ad0eae006c9ed40ad802e1d5c62a92cd0221005e00b92cd106a1f1a00bc01700422d5c587899f0c3d020e0eb8296802f005c016c1c10eae223c0624017802e0494041802d0dd212e462a801912de17ac01081c10222203c06289b306f211dc8e48535278e2c744cf87b8810b119c13e408398aa2e3401686e9097200644b78021002e04940e08111101e031458d899f07ca4112016c843005a07042a5402d803225bc2f58477010600b44fd89a918aa1634976408390da315400c88770b1a2f3a032c58915f500b639e8082803316343ab801b003200840328e7d010a00b46398b12810b25bc2f581c1018a1d5c00d801900ca39f45aa8477145e00843af90f51626136446b40658eae006c00c84af12de02145bf86dd00421f7c3ad89bb0e62019439940858eae006c00c8af916fa28bc4b785eb03820314257805327a61d0c0428b55111e11dc5ea839b11a62de2042c75700360704062801916fa2be43a1896f27a628bc2f584b9106a2c4c96691cf16ce0c4c1ca86fd15ba10ec21c8047021a3a3c65a890101de2694382915680cb0b9490087948033019404281510e56175c203816b0032064c0b888b30d6d021605680211fde02d404281472281021605a806500423aa43718413010a1e4c27d80b71c623f9205bc0b500423aa420986e3010a1e4c27d8327022a17f2042c0211d5239fc05a841300ca021205ac021015a019405b80b50f061064161807d0bf2147460f40b58042019405680b71d5204140a085fd0a3a02d403641418042019405680b7020a3aa41938115818245840108ea9015a1f3408a80530042005c0e0896f018a3bf43ab83270282246c636916d12c23e8a0a0c32712de17ac0a08167101e51720b3c141038203140108efd0eae0c9c188896f0bd6453462a880f0fb905060108efd0eae0c9c188896f0bd62c3c0888f8f04d22bd45ad83951bad041603280ad188605d40bb816f08320a4408280130042066442441058b6e16ac35a40b784de367486040b5905e09bc27d9414810b019c7188084815b02b405a826f105e019476e828b02a202dc05fc78d17a615848a440b7816e02b40328edd051608b205bc0ad0f0a02dc05a832712de20bc76380dd079102de05680b504de0c9c0328edd05160544010921510923bf42fc85fb22c22f4c4068a34816b00840328edd02a23aa483a8cf3016a105c05b81c90bf2446c00b828d253a008426d884c816f02b41459214816b02b401080651dba0544754828b028202d40368ff70042019476e90751d5202d41e740ad80ca3b7401080ad016e3aa405a841c816f02dc0328edd02a220bc1378ad70f2902de05680651c6202fc73f8edd19ce1e3c87c924b24a220bc37180b521e102b605b80ad017f164c2c28790815b019405b8e31015a494473f8ce6816f019476e81cc815b01b4163806500da3a2476e896f0dc61b5c0824065817e25bc05b84110042103c75480ad02a2053405a8141033a019473f879102ce15b469285850bfd059e22685af185102fe01080b7081e02b4754814d02a233cc0a080b50822101424793d70fc6393c73f8701113e1e4471585fe815b008405b840f1d5210447f786e50bae3fc40348fad222a00847f780bf0bae02dc7f8840f091e05b40b386e51d52104461c80ad0b4902fe05b841100423fbc2eb840f1d521b940ce896f00ca40cc0568d0d089902de010837f016e02fc7f7829301c60fdc88f90d7091e005c14643f7817e038c1fb84451cfd0fde05f837f05261b9400e896f0382113488a903282e30a4c03e84b6817f005c01081711d52103437180bf0f2a44543c940bf824a00840b88ea9017e02dc1bf846b09f6159c25280c507ee1954201888f12c5100e2a4805312c22c5401e868d13fe28c20b8c0bf12de00840a88171016e04160a883c912e240bc89140bf8042041470880be820b123c0108ea90dc6159c20687e30f2902fe4b78491091e0544010826f2182))))) (q (q (q (ReplayFast.packedGroup 6 0x18942b840538ca2014a2c5c64b00a516263268052829b053402941438286014a2c1c66f00a516063398052827f04fc0294145828a014a0a5c14b00a5157e2af80528ad71a7c02945698d36014a2b1c66d00a5158633480528ab7199c02945438ad2014a29fc55b00a514762b580528a17158c02945078a16014a282c5d700a5043e23b810e8003000446341e78daa079a1b4c9a506d104f61cc813c8a03007433544db8b52477a26cc3c71de5135e4488dee89a32f7c0e043a387460672142c2850f11130691f81ac896f1d8c6d1424781b2091a118c57d046112d644891a8895f0eac508438da35a0e32253c3d310490bae41482ea893f0cb47a3423d907e08f217ec06b05f9126e39e8cae89271b743214483800604ba233cc6502d9115e852816c888334fc116441ba832059a059c0b30331104e9c3854a8823437c0e0440f9da2152a206c4f92581065e0cb84d0880f263c1304405884a03ea201c64f00a50fde329805281f71d7411a883f25624a146658505105e03ea1dccb2103820eac5b140059d6200144fc4017802e0ee21f6c0171f810bd600b82f487d7005c5e1425d802e097214ac01705290fa600b87668543005c15043e7802e265a1f2c0171fe50f7e00b8e7487b7005c62f43cf802e28521e4c01726310f0e00b8706811f005c04743bb802e41ca1d2c01719bd0e7600b93f6872b005c5e54381802e36821bfc01727510de600b8fe285cf005c9ff429d802e0fb214bc017206d0a4600b919e851b005c9024285802e481a139c0172049001e00b800684d3005c4fa4261802e2c12121c017148d08de00b8b60845b005c5da4223802e0fa2106c01707cd075e00b83ea839b005c59b41c1802e2eea0d6c01716e5067600b8b908333005c5c14177802e2c7a0b8c01715d105be00b884082db005c5d74167802e2e9a0a3c0170ed1043613683dd009503260a88081222e072205fc01717762d3c5d48925160d024e00b8380807b08dc39840218b9a46f2001c017021a000c1e68b6080071f8405f83bb021a166c01e8093192604440018b4f00422ce2001c0c91126000a064c0170fc202fc1dd810d0b3600f40498c9302222cdc5a6802188da0082001c0170fc202fc1dd810d0b3600f40498c930222221441580c916622cb439f800313b6184442292e316562f0c0378bc880070eec3f0803d01262c9405f88851052209c05c810d04c227ac0018ca122722c2c32a8c032506441c68182850d0601b2064c0b904c2014c1cf80c90a7e2d0c5a385cd0d821cfc0a340c9984a4c5a01ec03d01920d6c088c017022103263f0810d077634740648017007a0446a4d8bae8193098436e88eb034a2f9c66182e70fe2190c2809032807b11ac08687e1077602fc08884a50b360082017c89324e9008613080530ed6008432a803d178a30940648b43167a173401740c9984a03242e6816716b600be1cf802f028d059e2e6831b0d8218544688b7516a627a44498ca081932e4c5ab8893073e49d201ec017148e0a845c88b7316c22d345dd8ba70b9a1d0429a84230d82260446888ef04e6269c4cc89e912721a2c34782d91ad221841fd863f0f4a04c41604021802e09840298117021221b40648141007a291c1508b9116e62d845a68bbb174e17343a084230d823b8c010898111a223bc111822101ea03cc4a68999127235a41fc83fb0262053c47382c1035e0a74260414f92161a9c82c8d6a807b045c1e68c25005e051c2e185cd18de2e4c5a19107112600f4422808d13b500be38a802f0d8251b20a3c1470c2a2dd459f889324da23220a3cb9317f6224c8584141802e0502064c017019205065e28b36819303241cf83cc8193005c5e58bc304c2014c08b8a4705422e445b98b61169a2eec5d385cd0a6a1d04211839b0d82260446888ef12ea269c4cc8939199a35a41fd8365044204c430680c90d122e0c85f9106824b005c1d28b37073a2d8208bc0171b79044635085bf0d661f8408683bb0d424e444418827058e43442df921509061f8413086870b0a3b1a086c017022204341978f090b7e1f847a0887f017e1da4691881a822b005c9d84111821a3c242df87e11e8221fc1868ca71cfe06f435d410d817e1f847a08829104e51c405c8457060a139c0868dcf0f1a3b1c03e8a35022248a4a274111802e17fc458410d802e1f8405c947108ae485c35080bf065e0eec130810d0f5e1e142b692a3003a3cec121410d802e0c1440a8f3b0ed102fe3f082610dae1eac086878d017e3bfc0889471017216bc35194c71a4a126c53741118fc202fc7a081110dae1eac3c68c1510fe135c9da40bf8dae1f843d5878d021a098494a85bf1a4a02fc9908013094e305205fc0170fc21eac08692950b7e1b5c3c682610b82141c2b680b9050a02fc4584111821a1f843d586470dae1e3408b826109263bfc641947121e63a8a086c7ab17e5041600b8bbb176a2e9c9fb94a881df4b4469889db136a1df45818ba51b022c72068c01717762ed455c8ba6818f20f412740c584de1c3a05bc78f022e1e32049c093049d02d6148849f0e7502b63f78012813f1f9c0154021863641a46b94019958e005e00c80211976315404f8019002e2c54966948e802f070406280170eca1d5c0468929062a00640108efd18c221342f5839107be1204803923a813f2da400c80170eca) (q (ReplayFast.packedGroup 6 0x16fc2db8685242a0e0662d8116853f045c1e38168801f00e43cb838124c6003c14f801307f30c141f4c681022d0e8628c819c870316fc2db8812853f022404386a30c564a6c0ce8eff061606b430781170332025c26c400f8daa34a441f84df036e068c63f89ed001e0a7c386400f846a003a1afc5bf0b624cfc7d342ed860a0bb440c42e9860a0ba440c40f981f205c2179d3b526050a8e2b591dc851f16fc2b486b884f34824009426d837e1eea131c599045a090c3cb87cd07da1d546948815102605f418585c1100601b40a9828884971d8c18681b719aa1f220e2c1c5033107d605285ee83b306740e2c60f035903fe1cb817081ab24e44fd83fb07f204cc098877104f20b0443d86910c7d00e60d6803901430664307819c80731e5c339803901421b543aa8f231ee1028601c80d50ce61e5c0508311054203fc1048201242a442c0e440ff899e0a7487c8449089619e42918ecf08a2092a050c22d02da1b2401c8797039a19cc06a8a4903821e7c3d08237035a090c0e28927084611b40ec87630b1e081c33483710cd605c4025812501fe02840fa821504da0c240368153033a0a24450911283eb11b43648e23125224b449b8c0f07f60fe43b882790e5214cc298864a83b30734236816d04c20e6c1e18749043e24a470f8937263907160b68237035a0734267826107361d2410f81c5049e20a41f4910701be025c33c90ba838b05b40e6822d0a960e941f68e1e81ff11b40e1822104f602041fc835f12720e444958e22807308b43cb81cd0ce6035452481c10f3e1e8411b86e9035a090c0bb839d07d60c4c07f854b005a00e4493846108da023449481c5232e078c7b8816d0786388c13082210ec60a640fa837100da23dc0a9851e838b249c121891b126a0fec1fc81310eea09ec452874d052900e601681cd06260d6c127819d02da209c2e688730d922344130891b0ec600e207fc1cd06261e8437482430f2e11dc19e888f117e235415481e3038a24ac7b8816d12a230140ae81f511ea229206ac6730f2e035407f806900d6170433c8db90d66165488585050b5e15c207fc22d0f2e19cc06a8c2f02da1b240d681cd01fe494415081d90e221c4c131876302e2098433b819c83b30afc88c8fd081ff30bc116816d0d9206b40e680f902e2098c253811b0e221c2c0bb826103c61cf4189819d0a6a21cc6268505184503e60ce80d78c2e06b206ac6730a461e5c0ec80d50a96039c65380ff01ae004c38487ef1029039e1858305242a01b45f381bd0d6d035e65380ff0776004c4a384e711121abca6340d58a4603e40b68521035a0734116886d07da035414782610e92087c6f189af181e24bc4fe80d70dfe039c179806d058a0a8c2fb838102ee09741898c0508d6139c27181bf03ad0a8e15181b7037e05c41d09199124e0a0c45c8013100a2f0435942f3837a19f4151c4e70d6e11ac6a740e78616204490a80e71d9d035e29185210e1a20b436d82a30616485406b806c8547205494d82ef05d2139c1629330851f046c3b1830d1dfe012c94d82ed04d9035643685230e121c0c06a830d1dfe12dc94d82ef1cd10356381870903c621b40b685230a42073411682610e92087c6f189af1212035440a929b05de139c27181bd037e344c0eb40d585e60c2c128806d0722035412e40f98a46148436a87551ee234a40db828f0cfa48542fb84b71a260c2c615809909d603e40eb428f9a5206dc04386b70d7a0a3c404830d0b4e2a7c39a41d9845a19cc29182a303821e7c3d081cd04861e5c20f92511cce249c1508177011a27e434181d9103e1b2436786d10eda1dd43b9816d10961a2c1ff854b12762f744ab88550c711a0e29182a30382399c0bb9251124e02344fc822d005a14142ad854b0bf644647b8816d08b61a2435990430b7e3f9c701840283b3148c92882a1035a07343cb81d90a961a2c0b6868717ce06743f788730d051a1e0d6868702e2185c0ce468b8eaa3c02343cf0325ae16fc15f83bb128e22220ecc52305460704733817724a2249c04689f90542107c0e6824303b21a340ce46839dfe09820ecc4810f3e1e842cf8eb110aa0762339c79714920f3a01fc03f071d16161fb85890b0a414a086c30d021a2b3a181c7590daa1fac11983030e6a205c206870a8cdf1d8c33544198ec6207494d881505de0ba420c8415028a20bc69d84b68cdb0c24753466b8db63872042c2d3010919a636c85210e15133e3b184ce8ccf219c75644cf840e33e426787128ca7053402946518626249c06381cc8c9f15242c5464d92a64a021d6c3ad02e1192e35887f8866b17140ce41d98faa1dc40ec83350c930ffc1fc81310da5167e43d91d313f2174c49b83fb0b3e0fe2321c16d07da4dd40d646378b9a06721cac17707220e5413980fb04c107663ea87d70ede18dc099813103b1189608b838b914e39ea05dc0bb0715006e37086df064a0f044e48fed0035187e3648061253d17ae36487d118d10a663b183091856205414c82050e4d0a6617482988bbb2a0c0bb45d78b8e3fd483b439b978e07341cd82608b7b06740e6892707ca173477145b987ba13ac0ba81228b57330c40045a9862a3e9200dc6d5003516960168fba830f20840c34001862e0002265c893099502de32380b6871b1b641c6459b80ce1ed22c6c6250d5115b6312856c8ae3) (ReplayFast.packedGroup 6 0x3b0413081d58a3206b20cac19d10c608b40b686c9018e152c14683ed035a065469989fb1352183c67a81d5033106562c581c5275e17e20c9c19d10c605b40c98927018e152c14683ed032a14d40d64195924e107c0ce81c1046e08b40ca873d03aa06640ed858b0b1205ac12081970db60964036846919f208aa12cc06b05763a542b742418abe13ec9f7806c83b7196413341d58e7a19a40d6874904c219ac0d1d08f022d065e0a68588832b249c36482430e424f1c4d38c0f135211e423d89b513fa3ed469984630d3a162c2c48199121a15240b5878104fa070c0a6855f269623f20c9c86307e211840c9819902f3441c08b402b907a221c01587ed02f1064e43183f108c20674116816d0d9217140ca8cf927f209842a581ad0e920fb429a81931f5d065619288270db60e3435b9253032e021c0ca913309aa3c6a0c9c16d046e33e49fc82610a960a343a483ed08e238da0c2c263079d04ee30b8170807f08e43cb8863007e0f3a05dc19d1a66364428c403f8f2e003c11c803901aa064c116886303821e7c3d080830a960fb44188829105a05b409d803f0b7e061439e870d0e164a6c15c84fd294209640fd8265017506162df80d50326152c36486b30d1221d40ce89fb030a06b201fc797001e08e401c80d50326152c4188829105a020c0b6822d034600fa09dc0d50a9604ec0b641b185c20bbc40a41a38d12004c0d281a307120e3c10a87c30e7a1c3412d81d48327218c146403f810600e406a854b07da05b411c800f045a1e5c43181c1051a1e843cf803f027704ec0d686c9046e090c0ce8193181e26a44fe8d331f6a14142318198832720c4414882d19ea146439e82610e1a1c2c16f81fb09fa252209dc0d50a9611ac17082ef10ee20544fd81ad0e7a26a424a403f81aa218c14681c10a960fb4116882d02da1b2400981ad007e11ac1e48877124e27ec4fc808d135205dc67c83a104c100fe06a8863051a152c1f68831105205b411b822d007e1cf43b1813b042a09046b681db181e27f46db8927083a064c35b413ba2661ada01fc831105220b494d870d0e160ae404e84fd04b207ec01f40d590523ae418740838f2e098c1e784d901aa01ac0ff808302a230bc27e85248107098c1e787970072020c36a852f185d020e13183cf09b21b543aa87970072003c2968089038220fc75287e70a9604ec0cc8083094615aa041c7970072003c11c8263079e1d5426c86d50a5a03549a48205107e3a943f381c10932021c041828d011230bc701813b033209840bb827303c6127c2c5863d124d04ee36a883f0cd2122a06ac4d90f2e00e40078263079e1b543aa852d093208e461780d5155a165c036852f036235f409d40d58f2e098c1e78039001e1b543aa84d90a5a03543f38c2f07d2152c41f82390a6220c4299872f2266103426f86b48a6706643cb8039001e098c1e786d50eaa13642968089038235f425185068a631e5c01c8263079e1b543aa84d9185e20fc2978bd10e6e34e4532452f907e13e424543e98f2e00e40078263079e1b543aa84d90a5a170403681b101aa1f9c2a580890932070441f8239033a140409d81990d6e0fa42b5413b8cd204ea06ac6d50eaa14b404480d48a5b1094842823d002616fc8ed881689b3098c29683ce89470fa40ce449984c60f3c3cb84991ee1103641f840d0e5e1c5c1c7449984c60f3c01c800f0f2e0afc24c84a3185d12663cb8039001e098c1e7819d057e12640cc81c10112021c04184d91a72080404f85070a960fa632c83e889b302242308469065a0f242b944a38eaa1b5441f8425210a3a9411e936f0a7638d224cc7550daa20fc334859709150cde00984251fd1098e3cb8863047308e433d8114847308e42df800f00721e5c1e7826301161fa436a875506fa205c281809c84c700e40078263079e152c1f68336892b36b40ce433783820a342a583370229118e4f789fb0ccd0cde32a82370ab6067469989f913d643f408b88a702ed098e23180388473003c3cb82630d5604542ad867b242a0f3c0d6849504720cdc5f34239833a1a242c6828d047112563aa93b71ee108e62a5822d02da0fb43158e55102627ec39e823887d308b40cc800f046e00e41f481c086430c8444b426384c604521f4c88f0b8a090c34691cb124e0f2424a817707d2107c21b8289093227e44bd8635025636d224cc2db12cd0fa6346888f04ce0fa442f44958d1a10cc87e826707d319344f442638caa003c01c87970ab619ec90a83cf035a070411b822d033a098c08b88a702ee0e74133854b094605e449384611112023414c87e7134e09840b687491b59099e346888f0a5d098e3e680d507da152c0bc888881ab20fc617936f1d49003e0ec8199001e4854185803907d207640cc800f0cf60f3c0d680390cfa19e42638177045a07043cf921506160a6c2ad82430f2e11ac24c848d24c6152c49382671d2a098c0468429062a05b439e8763134e0354364859f04c21c8480b92a111de1a4c2ea88c2801f003c8218116889715842b1806c87ff012c625806c84cf16fc3cb87e904ce204c3aa83ce87f3129c08b40d781ae05c2007c0390f2e003c1e783f910d638b435686ab04ce0c2c2db926309cd0fe663a867f10c50a7e3078198801f003c3b18099053e00e424a83f8853f06b401c8797033a183c0cc829f0026))) (q (q (ReplayFast.packedGroup 6 0x17de0b286f518360aac36645b7860a004a0d9c3e50b4e2342056c1b3015916c61a18cd110c1169e18a86508a2f197c28b40cb887619840659002887310e40f8916a8b3f1f6c9b845739eea412c44689eb1f223d14046897b0d1a39dc51882c112621ecc35384f323a115c621d8c8f02c6305a2b7c1451cfe0242202c00d27cd07ae00681cd0a96070412181ea830f10a45338481123e061a0f5c3a511ba08da07dc00d079608d4292840501f60a348b787cd03d5157645b891b14cd14ce09e88c115e114c65ab80b1165903660ec826b0a7a03646bf850719ad14be292826089b3111426c4525861a0f1424b840489f7052c151905d089500360068c9109d739ec08a426d84da1af2270d1c30359125e0db849709d1136624784e689ab14840a144c9844e16240a5801289472d1c5a08d4d167d12762e38e8289331a345b44029a79e1df2013c029004a009c8828a1a87770e9443b400d8776003408a4051876a014224acb15193e34ca115c1470455124e2b487fe88c722446368be308b239046598feb096a3e7c1b5867104421c7c38e871b093a0da222cc89118da2f8c7f588ac888f052c2b5858888870e7c59d4427873e2ca43a58b30883715441f34413835e456a206c4c922b213121f5c8270dc6091a1f4c39f1c450cc61988012879f15ac00943bb801a39ea0cbc507032d0eae18b88ec826704cc9c043a184c2350c0d6439b862a1d34425890f084e12c2005c06100150e6681e8c38872f03041d743898f661f543bd43658b4201ec78343358a16014c048c09102964502117c75d045e1cd20bac3ab0799003633d8863205a37fc44e81170cf6218c19a800c82d714140ba816b06ca17fa1c3cb6515da2cec5a88d6517290dce67786fa86cb014c7b4858886bb208c31c4335866a18021acc6010bf60cd627e8df6861f3aa474c835c860f20e403642f587362f2411b42e187da4dd40b642df837e0d1a161c48d037e1a044e3834706161ce485342bb9d7e2f6c5df427d8e7a1d7469b826084f7141480a858a84bb168c4c542278a86162a0c8c01d04de123441f823b070e0e3c1e38100829b15842258e6706161ec40c884ea820f20bc37286e306b103fe2858792816724dc7a8865b0baa18b425886b104f61002048c14504d63b240a640398122089c0ce81ad0072156c30780b28073089c1f5839104ba03fc0c581bf012200b477c8039038205dc13e9251124e02344d393b3020e06b4209819d0576463c77f816d08364dd41f6826b0a4e183c35b81990ad61804a1f80d28577089c1f5839104ba03fc0c581bf012200b477c8039038205dc13e9251124e02344fc846b08261f34927887a84fb1584957828f091d024612e83eb061a089c07f839104fa07040df818b1df231d4048803884fb089c13e892707d6097407f8391033a06b430781bf031606641a3925084fb089c0ce83eb04ba03fc083814102ee09f4209868d0b9a02344ba89a713f2120443d87cd231e440477f81ad02da1cf420d85350d821c941b2860c84fb0c3465383bb1df109de2ea813519d109ae28e86e30f1909963708dcc84c73f7445c425b811a478211cc1d90a164844029858b033e08e212cc543091d06e636a81b900fe4b242c541d58a86166c51081d4818b426c36e86470f1a150c28e850b091e004c92880c483b31b743f981d884831e34163850b00d906e628286690cd6065a083c3eb04ba03fc1c881b9061a3f7c03e82591df206fc54d86b70d7a01b40d285bf101616e4661826b020e488a091c1bf068e4b5c03681a502450086010819c81ff0504a2c80ff02ed08e60098ed5092503d607a80f307cd089e1138140837305040dc8227873217720dcc14104ba0fac0bb839702e233740dc811b00fa493c3cb87bd0382096c209839107d60974120817702820c4c1cb8cdd0f7e1eac1868171037208e417a811b083e098c43089cf091e249c04689f9125201f40b581530ec6090c124887b08b61f341f687d50fae099413e80b30cb201fc1138df5127223bc7c386d104ee1cd481e805284ef273c10a8cc306e605f41f380f30339089e3eb827704f61ddc113934c84fb1d8c2a280a8844f196432f82c111be23e47e7822706e509960bb8141072e09940b842638f7a07040bb824107d609740a0839702e233740dc83910626096c20987bf0f560c3411c82f5139e123c493808d13f227bc4f489351bea098c43d877711de09962e180a9066a02ca131c17707d605041cb817104ba046c03e924e827f04fc2c4425b8f7a0fac12083bb04ba0e4418687bf1b15096618382c32745048e03380dd245245dc091407f80fe141a120c14104ba0fac1c8830d0ec609040bb8397018605c2120c25d07d60c341c880c328b108e6235848109c2494449340ad861a440474a80ac83b3150c3c641d58896141c041c5430ad2162a01fc443088a36e201ccc7508b2111c65b90ff0b824ecc93490310ab900ae0a28052801f1e5c01c800f0472020c01f8185005607640cc81d50a963b845f341d5833a05b40d6868910c6070411686c9046e0fb44478e5513f626a428c8dad04c21cf433586690345065636d8ef0832727ec4d481d48057020c11687970072003c11c803f030a218c0e0879f0f42064c0ca8927048200ac2a54241833a08b40b686c9046e0fb44478db713f627e44d4808d02ee) (ReplayFast.packedGroup 6 0x29044f789e9014624ac63684771a0e21dc659818f0c0603da053c5050ab6111c21280a6804b1d742758a831a1e044c32b87df1bf60094344856b0ad20d3c43280128227166442e89ef13d227cc4548c6d115e21143a58b3f16a652345b8918b09a636dc9388cb30fae044c0aa40bfa3f6133202ec00d1506002406280110492017427585050ab6111c2128b750e9621144ed89d918da2f8c0068b630e2a2e4c05380bf1c722ce427f86c3027a213a02ec00d16c6292c5a79421062a10840bf8db71ffa32cc09c81dd23d61314167894312260be402c805d054a26241fe40bf801a2d8c5c98197014f1d7441f90852562099436f903d0ca5004600680c500122a0c275801117522d6c05f80a717b502fe0068ba90b321e5c57f855b025e08440f28b46813b1e3c543881505ba0272008c009018a0042012c55b04f5004654184eb0bc200440128211108a372c4ed899b13d642ac6138f9110ba2bd48578352804b13ac2ad85050bc21e5c2cc87a50f461b743ef812f04d6343c05f91bf0422323c5c28571004a1b3205fc83f0915004600684eb0ab62a0c2088b07283a0044268837310420572008c00d16c62a0c05f84eb0ab61e5c0978010832f2ce427f83131a0e50ac823412f8fbe0764135909b0c8e0f3c0cb4011801a5074208884513b6266c5ba8d6b16c632e452584eb07de2edc37b879b0a1a180406083450632004206cc00d26f9031606280090ca213ac114855b022e0a5c77c904313d211ac65640c589d6002454180d9001a2bfc5d485050ab62db41088f3303ca276c5a389eb018a217420f862115c606fc821828f24120f3a062c797018a166206cc00901b22a0a062c0c52136177c2b584c881b313ac2ad85e1042221144ed899b13d632e40138651011a3e4406c885b10ba0d4c857854081b313ac28287970b321b743ef878d018a404c57980d90bfe46fc1cb4009881204bc126827f108a1d2c328800915062da45158b53022e17343468433059a47341a78b3f08d611dc0a083cb1c890b362cc86eb0cae226c0a0424d84fe194400488450e9608a414b89e918da2da408b824d14610a5e42e841f0236045a13fc65100122a0c4ed88a904fe00344f582970e9628ac5a980b10866195c2604297997227ac4cd84eb0bc2009c3db82970cae2d7c2cc8c26852f02c430a853081632d4c0588b2884ff194400489db13d60c34114825d90ba107c9d1811684531d743cb85990fbe4402109c8450e962dd20b2c9d90b9a1a345fb87f68013002420440a793de22a410888448013003454184eb00122efc584840f03de029c6c08dcb06e6208432a815d8a1a14541d740a7801a2efc58483f513b627ac4cd8cb903de029c0abc0e516c9029e0068bbf16120fd44ed899b1bb62ee436e87df0f2e1e342a489eb215e3e445278e770a3e24644f0890703de178425c902b16ee00061fa89db133627ac8578f911cee168c47284b112f632e40f281ef1ad6011c1d58001075e0d043a688592105002654184eb014e055c108800881d73fac4b3880308f230d2004c7150bc215046e5865d108a276c4cd90ab0cb627ac7c884b112b6147c48c88ff05820f645ed89d917c631b44f0890712f632e40f78d8100120b3440f88472376338c34e80a50d2203ac6e94157801a029c54184eb0bc2292c2088b07283a13444228373103e208436186c70d8a276c28683af133632e44bd902302c205940ab8b630f8a12c44ad8cdb1c8d055e00680c1082221144ec8c6d13b624dc58384b902ba055a0b2c00d0af615d4326415d89d60a6c7e84157801a0584525851f058224444a286a7087e0294805840110ee0b5413f40a7950613ac2f08229014e08443d187a50e2a21144ed89d913c622a44cd89eb197225ec0468c6d115e39dc013851f07b20b0448c88e911be055c21982a91fd611e434e86911ba616740ae9171035e34bc09b863b0b9a2bea0aec1ef1b0e0d043e788230c75055e3d287a3108a276c4f58e770962256c28f891911fe27645f18c6d13c2241c65c899b15ea002409e8664814f00341148a8309d617845258411160e50745b18845017e276c4f089e307e2266c65c897b120e22bc0ae80a7001a2d8c896815709fd057602d857d0afe15e437b9105103e1b1c36290830c72238c05286b082af003441f8b63160e10443cb829b0f3a44b48408213176e11ac10a83330dba1f7c5129103052d029e006884513b231b47f589e3115e276c4bd8cb91336292c0b2825d086241fc6c383410dee029c0ab815d10460c5c1ae84c50c6a13bc23c8691029109760068feb14961ea416088032322259a0b2c00d1496059412e422995061c5427585e109720844422822913b627844ec899b1972241c6368be3004e194429985410ccb1e9442289db13d639dc3d1851f12320bec258895b11fe0f643cc89d917c631b44f089071972266c0f7800904a228a48dd821710b21a743a686910fed08a61b084b915061c5427585e1108a276c4f089d9133627ac65c890718da009c3288e770f4a1e8c28f84b111fe24644ad8541001307bc16682fb04a208a400480010d8e3b4c02486f68ca3003499b464d92fe18ca0b2c16302ca0d2212ec25d0cc904fe2b5813e806b1df43bd90510aa200d4844464b8b7e18f60de84d88c5b034c30040238c32008a315c3c7037e346c14781690025)) (q (ReplayFast.packedGroup 6 0x31c05a86c10e7e266c4f58c47018a26042e68b571ac22e3a062c31306762c9c449885c80eb1cfc6878075016b276c422807991260f3203ac9eb011a21744498b3c80bb000427580090bba194402e8117037e0f7477c92171e122f9c2df91e680bb000c2cc802300ba269c4948903143212e4001873f00ea2bec5c780f703de342495080c713462cb48f78c770626083c10f87d1068245fc1b78251031a21ba03ac6c10e7e00b42e6861500ea01e469b8af680f3031c0a04075805a000c062405d8d8200b44cd808d1a122bcc0638afb15e217347b14023801a2ec4001859900ba2d742338bdb13de22a4011405d8726017477c836680bb00340018bad17621664968802d246a2c0425689a318ee50ec5a480c7171a2ccc2e68d36800300343288001001213ac2f08075051a017439f86c1108a276c4cd89eb197233fc0bf807916462d9404682bb17b637145a887a30caa033c282856f0d9a111c2c48e73228215a459d80b50025033e39f884513b627ac5ed87a30d82266c0bf82491cee013c25888ff019e2e52072d1410169033e39f884513c2303c4ed86c10b9a3dd44c08313075614dc71482d9044901e639f884513b231b44ed82490bc201e4282855b019e2c3c04687b7167a2d7c223856f0b12014c34485690a3a21e4009826f0bc9033e39f884513b231b44f08c0f0b3e276c7a286c1133627ac0bf89e3115e033c0c1847b2242042c20640cf8e7e1b04672859f059201ec21b891902be323a03cc73f108a276463689e1181e1b04672859f13b63d144cd89eb02fe25cc09c8b0f027a2d5a02ec00d00ea0a343288009176601740048b1b16ba10cc51f84eb0bc227ac0468d5f1f22309c87e8b49175a1e5c3d1865500f2141436684470ade0cd40a9816322821624120806d117e15a4417905d1e7a2cca03cc00916362d7451f84eb0bc22e344f58f91184e1e8c73b85a311b2239402789c509620f6465c843320fe357c046897b0d1a17344c08319075601e437883490c32033a03cc8451ba6276403c8c6d026e172c2a6863a80eb4c54072873f00ea00041868651001213ac62789db133633fc0c785050ab62a0c046815d14e5063e39f86c1111a313c4ed899b13d605fc4ec8c6d13c2303c672897317c6055c0c78e77027a24c40be86932376450443c846b061a2d0c59683c5016a2144274418f82ae2c340aa945682ff1e9442e82ab0de9055e39f8c4f13b231b44f08c0f13b622340ab842d2585055e4f5888d20361cfc3608ce51e8a24c4369907a81cb19440048bb3111a03940ab89da82bb111c2b791410b12014c8eb85690a16366a0abc65100122c6c00084eb011a2d240aa836680eb1944013807482ab046c16f925080eb19442cc800925a213ac2f080750e7e372c42289db13c227644cd89eb181e31b44b98cff188e306c42e82ab06a6055459187b71771055639f8ce5092a04f43db8b8e80eb194400484eb0bc228fc58d8bad01ca01d44ed40e58012008a03acd7b0f6d01764ed80239af62112000c651004e2a0c02e8651001248d42758d3113b6266c4f58cb900022c240f781571a62276c4cd8bb3161234243cb9235011a2d4467f89e1120e12e403a8023172901d6282855b088e051c0484023933607bc7e586c113d642bc7c885cd1cee26041ec84b1075622d448a850f004640aa000c65100ba2a0c0048d3113b627ac91a899b19fe278c45789d912e631b44f08c0f09d6000403a86c119ca167c07289eb1f222bec57a8e3921fa24c431f90d90761039665c89eb133607bc7e580e50a1a05545ab407596ba2c0403a90fc8123450440988150b7e16da000c5411a62276c91a89e1120e2764636899b19fe04447a286c1181e339425c808d13d61dac2f081ef1a121e5c0ae83771686051c5b48d6b0002156c048400183de3e4473b82c107b2259448a8555000240aa0aec9db133607bc7e5850d246a33fc4ec897318da27846078155827a0552048c447012245042c488150ad216da0aac55b0a0a17e209ec6c10b9a260418c85728273313c4ec8c6d111a0acc1608437258503be6b1806c80bb194400484eb0bc2017401380ee82470b04057890b141103be2cc92d1246a34c46c089db142e1edc581405d8b32002491a8b2316362c7457791ed111a313c9558dd301de276c4ec821d0432266c4f589b518da48b4503885d186621dc1f9855280130034004805d175222344498bab065e2d6a051c3dd02463be202ec0a30012000c02e412f8a1a14541a24113a04e149a051c0a309d6044c41d87e706b6245c3ae809f02a20cbc64988830be22f9c3518e1709b64ab2089c651014617741ad802d018a03de57d8b43171e299c63884ac818b173430a8af716e22cfc361855c8147002402ec651004f223498a400980121022012c31518f500262758009004a009c3a585dd005a000c1ad8599013e46fc1ea89ef167e247c62886ed11de17345b440278bba178442289db133632e404680270f6e000c1ad8b4a804b00242ee800d00060fbc016835b169e00442e688b713b2084a008c00d172500260068009149e2eac5df8a8309d617845bb874b108a276c3db8483177100262048011018a002402e875d09d61414541855b004a111c21280a701461b740978e7f0056150c01e903d00264ab415840a38b32050408b831302120f342198bdb1bc2) (ReplayFast.packedGroup 6 0x42a4009410186261d7418681af011a1204494836b06da301c10a80e902e2043416f93a3223242f2062c001033a026c007817702ce05b406282611a1226644d28642818b026c00080af89d602bc05fc265124d02be000819d02ee059c0d7808d0147269c321409b89d6156c282800102ee059c0d7827101060674493804502da026c051826114ce24846048acb1841028e3ef86dd000206bc0bb808d125213ac3ae8525150e07347e980a281371f7c36e808302ce06bc3cb82290f1e1e341308275207a299c48d89351bea4bd4240812b039a16242b58336808b00040d78177124e02344d38429062a06740b384eb0d82026c4fb8261008a06b43d885350e4a085405786170147028c0b8409b8002059c36081af02ee249c04689a7033a14e448183150972090c27585e10f2e1e8c022826103de299c04d89211236302449a88d11f96173c2e880bf018a25643658049043235ba062c1af02ee249c21486ef0d3a04b41bf40bf94ce246c49a81ef0f461e940468903018a1b4c16089151bea228417d904e808b00040b386c1035e05dc04689a7033a14e44af8929062a090c18681ad0a6a4dd439287cd10e2085440c85bb015e07347958617114603a40b8850f1a3201142a340af861a0f14931868124fa0e1427184970202488a002c0010a96067405f84eb0bc200040bb824302ce06bc11687b713f224a4007843907ca04bc34685cd146234cc16d87cd07da1f540028927039609840f78ddb22d63e644cc843b062e0c644a980af0f6504be27585e1000205dc1218167035e08b43db89f9134e24a4481800f08720f9425c85050ab6190c0978927088e10940e5826103de376c8b589991812107c61689f11be20d4c2bb877b0efe1f5c3ea8275047e073469b8e3b0b9e1744437904f07cd08fe2468da6839700040bb84eb02aa0c343ae8525231e05c473681cd027a3a4c92882b708d642a41a5412f82ee06bc18a8429230645ac4f789e903de23bc1308abd054902fe000854b0ed600040ce817702ce06bc27580bf0e2a1b743ef81cb0d1a08fc0028927058e48540038261013206b416181cd025e196c28991af10b504be2e68d37062606bc0f7916b087610e412182c1108e03cc1238999123604bc61042478b9a1a3463689731a660b6c71d83650c19001e3ef830d0eba463c40d864b1cfd00160bb81af085200141a781cd000e14ba11fc7df0dba059c0d782430f2e08a41308099048e249c84d82c70c8e1e3445c9215207a0b0c11f873510220e020e5c00102ee059c0d784eb04e2249c04684291252072c8b581e303de09843ae8525052e04320e5c7df0dba059c0d7879704521e3c130827514ce001c48d89351be902fe3b58001033a05dc0b381af09d605b436080bf0396249c138868d0b9a0b9c32d885b209227bc2ba934685cf00040ce84eb02ce05dc3b5816d017e072c49382710b9a06bc21c86c10972090c173826103de342469b916b133210ec63689a512e623442588a311f6a167c1d589330a6e4742173c001033a059c0bb876b02da02fc0e58333124d09c62ad8074839706bc21c86c104860c5404684292306269c4fc916b13de27a429c859f03d2267447789350de6173c2e881ad0a261ac448787f928cd02fe000816702da1b043b5819d097205dc0d784eb0f4a1e8c0e5868d0b9a02fc17c833304c207bc17388f1130209c466c8957039a107c3f2863485cf0c4c173433384ca13aa17cc1af02da12e442c826504c21bf4173c1cd05ab0264161c2c3022d09960aa8116817f173434686c102ee06bc1218927017e0c54793865d221e1f6436941cb800206bc0b387a30f4a1b040bb84eb0bc2156c03a8927062a02344d389f90a72167c132826103de299c0038e15123621e40e588d10c0e1c92132c00102ce06bc0bb84eb0ab601d4493808d134e27e42cf86c10a7210a418a87a30f4a1e5c2f0830d035a4dd429a87cd0e4a09ac40c85c10a4e072c28a9002839706bc0bb892708520c5412186cd1fc2056c48d893511a24bd41bf85cf0ba2072c24283e6848f07bc0468e15000e240c4fc865d10f221dc65980c50d26236c34e40bf82ee06bc121892705ce0c5470a89ef13d207a447789350ba60e6a02ec50d00b90256196883f0e7a332c11a92b104ca1b7c04a838f048e02fa166c5531ca90aee130874f03590ac60b3816d05571d040d642a58a4a073212dc08d1252096c38d9198852f073410a9198801b00341dc4105801a0412068c00d01a10a3600691a684ff00341ef427b801a0f6a12cc00d2285094600690f0849b00342334241801a2b02112c00d26d50876006837884270034a10420f801a11920f2c00d051907760068a4a83b300345db41c1801a2ce20d7c00d0381065e0068b62831f0034590418d801a2baa0c1c00d1761058e0068bbe82bf00345ba415d801a11820a9c00d08d104f600687ca821700345d440f7801a2d3a067ce550f8627e48288e58818b1e9442940b58a0a156c2c5405993d6352c613857f111a27644f18c6d115e3ed471c84b50d3a18fc4c188e70f4e01648ad8619035d0006000840880eb14142b7807504b2014a03ac0230ade494475e8417051609bc036851d0b02014a02ec5f90bfa195406085b08047160c3d783348013182c7144001801200042ee802300060174328859900061cfc2ee802d00ea)))) (q (q (ReplayFast.packedGroup 6 0x26e3d58083022e410c88585fb0ad65024069405d8ab60004282805c80e70c340399251083233740de828f09b101763b1811700ba442c6dc80a91856068a04ac9db13c202346078b49167e2d0c6e086a51695017608b8fc7023500863b180730ab6141436b8021027e12da022c30d0ec601cc2ad83c5008a06fc0de83fe808b0a3c93184e880431eac048401d85120b0432d885a800f20fc0a5832b003a1612002c21b14163d9a000c00102ce05dc0d7800500060f940c28007046e00841ad8927011a24a41d0835b124e20ec3f382370eba027c0e68e23042a3e2c39a86df0be214f2010c00102ce05b41558001035e001c1ce8005000606141f281770b4e00b40b384eb0042249c127819d1052173402e8fa8804300040d78007073a0014001818507ca05dc2d3802d02ce13ac0ce85cd03663ea42d489e90a1a030482f8600800f00040028007065e05b2003c4b900020014001818507ca08b40bb85a7005a21b40b38243035e13ac0108261085e001c0d681cd112a1d045018a05017e10a40468929134e17ac8ea863f08fe24fc1b582210e9900862d3802d03de1d0c31b8f98800f00040028003030a06bc186800713de0972003c001000a000c0bb83e50b4e00b431b88ee800b0014000854b02ee059c0d784eb00421c5402281e505760924292809b039a249c189800702aa08b41f2810d033a05c42e68475119e21c424484871372185c61987530a9e18fc4d840458042001439e80010a9605dc0b381af09d6029c1ce8045012a0aea022c243035e059c2a58237008a249c0e683a506260344154800f07ca23bc6f0834f0c12067204ac001048606bc0b38177014e08dc1ce8045124e195c04e800f033a2f6c34689e9069e31b423588750f9a0252053c00102ce13ac15d80bf0137000429281cd018a0672010c00500020ac2005c6550041001600281e5000206bc1ce82370a9605dc0b3824309d61784022892701361c5405381cd074a07ac189833d117e0aa413088d5133a24ac3ae81e9097e0344007822d07ca1bcc3db889b129a13c400540d1848606bc45f80c1067a085436e87df03a20b1c4149228814f026c0008243035e059c0bb854b000a08dc1ce81e5008a249c275832d014e09843d68797001e1b743ef878d058e02dc80992150c0203041288d8708d60a9a053c00109d6001412181af02ce05dc2a58237073a07940228927013606742f08657001e08b41f28bdb22d61edc4f789f113d207a44a689f9123e26e44a991eb01f605c4910809d0d1a17345188d3305b61f5420d8388813b029c275409b8002001411b854b02ee059c0d7824302da1b040ce809b039a0e94189810f0552173c49589a90a72228a04dc001033a13ac12181af02ce05dc2a58005046e0e740f28045124e026c04285cd0d1a05b4057826103de1eb47ea87a301a2195404e40d190be33644f789e9062e0c6448f90c912a624141a4409d8002059c00281e502ee06bc11b84eb0486152c1ce8045124e026c05782610f5a1e5c08b84eb0456051c06891410c8e02740a8911c815f0674042854b0d1a07940d7839d015e195490a867904f60c243d8828b0f9a20643c8878f0b7e0396371856c815f045c06880e5002602bc2df906b1cfd034619684a101fa06d493786b7033e0942057d1410026191c2df86bd10321acc40981bb04be16bc1f58ec6810b14142ad8084813700040b681af073a08dc0bb8167048613ac2f0800f045a0fb4082843922d61edc61880d103d225344d389f90c3e0b32042c4470ade020c1984045862a0234238894d13f221e4871887711aa47ac4a182cf03de07c486c40058002152c0bb816709d6001404d8045033a17340578927020207340428099022e06fc16f811324a2019c18582fd09ce1f2424784250b7e22e440d87971cfe0f9413e4113a42a06fc16f925100da489c959842a810b0c4c49385cd02ce06bc114800702aa08b41f2817108ea3e644678871091207c40f489b90efa02142a78c32820300042a5800501360114057892709d6045c079c48d037e0b7c1e381de815f00040ce85cd0d1a05dc0b381af048613ac0468929015e07347e98f2b02e203a407982df018a09842ae8099030e211c913865b0cba01b414d82c0818b00040bb810109d502be00081af02ee059c275852504c2157404c83e504d2045c0df82df138e0f1c06e81691a3639fc036828700250116000854b02ee059c0d78045045a02bc1308ddb13322694321819c815f00042a580af008b00040b3816d0a96001404d81af097205dc275804504c206742e680c5039a06bc3608261033a17342ae82d5124d031636086fd10ae34da022c00102da152c0028333013600040ce85cd0d1a1dac0b386c102ee06bc1218927062a023421485f311a223bc4d38957133227a448d89390a7231440f881e9008a195443086350c661e8c0988135109613cc32482c105b2053c0d64045808a16fc1c0409b800205dc0b381af09d614142ad809b045a0314086826103de376c0d680991346242463b8c51124e111c09581cd06260d140608117037e0b7c09081130c0104ae2ad8505088e20fc246832d0c5606440b8804704a608541c79095083a014c85384cd0b82161c174410d80020674275855b0a0a05dc186875d0a4a07340808927088e10946948e6d103604f42df82b7091e) (q (ReplayFast.packedGroup 6 0x31b44578e771a962f6c49e8feb096a0acc32d88e708260b0203fc6d722820b1a039ca2b165211dc21980b111520cfc19e8c4f0caa1c6c8ae406382721a742be857911c2420c2f74021800e008473d80010496026408b8059836e03cc16f83510225008673d80070002045c00ac0f302aa06fc16f809924a2044c90487c10616098c0094007800a00540d781770a96249c04689f900e6005449381af02ee02344ba8929062a05b42a58007010e001400081b7035a067434685cd0a6a183c3068199022e03a41a38063061a16e403f40158042079400a8bb302c62c8c5a8808d13b648ca00ac02103ca001c0be800514e600540ee818f0306065c109831502be1d1442289db13b232e449b8f2d18da355401282411e9a34d40e3813502910056539802103ca001400086e9002a286c58d8b0f08e22c443a28c4f005e276c4ec89e32242196c4f58c6d115e016497b401594e600840f28005011a276c4fc8c4f002a0442010d3151506001c53980210ca101fe66e8763096e1b5c94d40218112223404689db189e027c08881171df21d1412d92631651001e0028021035e05dc2a58927011a27e4003807383ca08dc2388a310339001e0d680a1000200140bb81ad035e02344ba8929062a05b42a5819d0d1a173429a860d000e045c074867d037e337403187630cde42f433480d280c7098404c8127078e3cd40e640218ca22a0c98a80210caa0014000888d14e60c5421488ab1c2a044473d8c8f13d2078c3a2867d0e7a2da461e85cd0d7e2342030c67d187900f65a48745167d00ae4468c4f1b96323c4f089d9085a303c6368f4d131900860028a83262a19444468a73011a04444ed89f9189e001c00ac3cd1ffa1d1424c4007822e0e042df858d2085001600080210daa1d5403981af048605dc2a5803d010a0274002819d046e05c42b58015039a01840158006807b01cc0d6803d0ab6028201ec02100e606bc0bb8927011a24a42a5806302e200f40ce8fd3039a20fc000808913f20c5412187550daa0a8c0f2823708e236dc46a87cd03c649cc398403d80e606bc0bb8927011a27e44a68429062a152c121800100421d5401e86550ab6158c0cc8cdd1a52079411b827f019611c48f590e31ffa22649388943225d00f6010842500e606bc0bb808d1252152c00087550daa018c0b8807f039a08f401e801280ff3f4c0ce403d835e05dc046892900021d5436a85bf0ad206747e981cd107e13b41be803d0e6208ec201853b0286140c1058c3c80c701cc0d680210002018c0504005813a1d54212802b000a156c2b1844b012a337404580d1002500ae3aa88290a0e141428d807e800b012c21280850eaa1b5404d8013017e08f411180c5000a029c0a2802b02d600f44158118818b08cca43409b8eaa1b542df85690136162455681450a0601b204ec7550daa018c06280870ad6052c03f844707ee158c179407f80fe0272062c0630eaa109404a808b0026031405f856308963374068c2ff1029031641485650a0d02fe21286d50eaa004c11e8095010a029c0a2802b007a40f44158735255a0b9420e40a78eaa1b5466e881503620b8c17f82dd1056054c20a408b8eaa1b5404585bf0ad2027404d85030895027636a88290a0e0bac11d8f3e81371b542c4858b028a0bca04ac4250eaa01fc04a801304660c0c4668cdd207a158c01540958eaa16fc2b480950cda112a04ac755037216240a28cdc810b026c04281b70ad612440a584fb034e09bc1968102810b1d542128085037a025204dc7550daa06fc042809b0ac20d44225409b829615ac22386b3080620a495d803c810b1d542128085012b337440988150b82487a042c563088a0a3c13c40738042000408b8e7b00c72ab4282855b015217ec7b890d301ba41ba030c32d0dae1eac2b781d5213a0f24009905d0e56112c283844680bb27ac4da885b0ef619543274021804204540108e7a80b344b47568992808b2cf45a4805115e50086000802103ca01140d781770a9605b40d68237073a0164039819d045a003c1f685350d9221744f789e913e6247c4d48c6d115e277428c91eb10ee3ed4030806308ee1c8a02cc1af046e05dc121855b0a0a249c18a84711ed622f2022d31500420794000805d008a027c4f08c0f00e6021402c8b1b162a2c448f686a5163902160c1815f0022089435281d880b301cc0f280450ab6141402c811680eb1d1c3a28af680b3027c37480a921a61b6c8ca8097185607fc39e88cb042a278460789db079a04446b68059171d01ce2ad8505088e021436b87ab228205bc13590c0808b156c022405d8042079400086e900ba027c5418651012a1dac4ed808d167a2d2402c8b4280bb156c00080458a0a00fe08b8027815219bc86940218ab60004282803f004e249c0d781770a9605b40d6819d011a14d449489a713f2008413087491aea026c11640218ab6011401081cd045a116c7e98689208605c2013c651004e017201fc55b00ea01cc01f405d8002017401f8a83013e276c0468b51013a025201fc0990ab6141422380a700260c1424780bf02de465486981d7007e138a05fc0a70ab614142238013060a18f4315848d065a337405f85c10a460ba49b685fe817f49440368283093d029e2ad85050b7e15a499f858b19ba14fc1af409f908a019603281110c2a114a04ec55b0a0a) (ReplayFast.packedGroup 6 0x14142ad8083077a019c92683050a16004c2b580b4811311ac93188790d12089a043cb4321f60004042c4a726f101fe240831b18da2f8c75890a1196643144ca407d8846211401789db13b2278c890865f13d631b4457901b1ffa36dc8f586630985019e00082d1077a125c3cb81890b3100fe39f884513b6266c36089eb02fe27646e5885d245a10b41a985110582178c19040398002080c0fc9215060d00ce0ad8e42804f00041e88107004e20ac33a81fd0a1643ba013c00107a2041c18688331d5646b40cd851d21de0f8493e40258672000200fc65b0cba0b04425890b28cd005e242907a801b14747904007888e020c00940058d2e121443c4001800200e40028715002e00340038177046e0e5413983a90f9a1f7c3f3842504c20a440b8800f0a9645bc2509011124d005e00280010072149420380170a560eb40bb4017800200e40028525072206fc2758d1b05be0264094816901ba1094009806d0b7e0c2c34286bd00fa3f7a002c0010072001401680030bba031c06a8027001a05d422b8273046e0e740ae82430b4e08b4007892704c20ea4364808d02e2269c0d6819d0a6a173445b88ef119e26644f48939136e2f6c00b8861026612f401f865d04ee00940b3801f0fa61de428784f6804f0014000842f0071001608b8007033a152c0bb81af0002001413981e5046e0e741308033035a0a7c03380850a0a156c01340678ec61eac36b86690cde1c340a880d3040a48a2019c00702ee00140f2819d02da152c12181af09d6059c2f081ad0e8200cc11682e10f6e269a019c00702da0674000803902ee0014139826109d606b429a81670e8206bc11b81e50a960d8401980af124d00ce3608471062a0234019910f134e1a2434b86950ab602d430e90130a3a070c3164005800e067400083910072019c0028099038a06fc68d82df02d204a400980dd0b7e3f7466e8fa680cf06fc0028007033a152c0bb81af000200e41c884eb02ce03cc493808d134e06b404c814705c205a4094809101ba39fa003ca83000223140ba8a4d000b0c3400080391df2046c0df92630b7e3f7435e807d103100060028001000e00a636a80158eaa00da003c007035e00541ce8237000a000c007822d0bba169c016816d0d9206742e689cd11a223bc467892913d2246c4db801710c20d0c3208655018206b429a802d0b9a000c11686c90bf6180441480d502a2143412781cd0386249c2398d7301ea154427b4007802a00a40038116806f1f9c01b4007800e39ea01bc83b1926137c4414007800a0d6c0ae8003000200dc033820d000d019e3aa8545007d00a63288e7b022e000400280150bba021c014824f104e20a404b806b00ce12dc1e681410222224c219831300ea12bc7e68c8e8053021c0008005002a1774001815d237e0f340a08a73022201fc449808d007e24a44ed882d0b8620c41bb815107d2211430a866f03f6085438c871b16e21e5c0f082750051021e0008005002a177400180c701aa057401f807f879a29cc449808d13b6027a01fc0a9004e0a6490a4015800a1774000803f002a06740e6832f0b4e035c0b68003045a00b40d6887304c21d8c03f4015800a0cbc00a8e7a80ff0c3477c83dd01863c2200ac11700fe000401f80050bba00548df8111143202a478182df01ce329c0df80150006532c01686c900ea3c24273841f1f8e01b405e82b5128e222405c86ab05e217ec86982150182070c1a189211236303c5f188d10e4a1a642e685d50ba616845198b2d168611f41d1407f8002001408b830d0ec6286405480ac807f10bc002c00509d500861098a310021001e04c8020800b01fc0028001000e00fc04c820d022e008604381b50041021e55687550daa109488481bb19ba30f403682b9102900fe0008007155a1d5436a8545096e19f401f407f8002001c0028117006f1d542cb883f0daa02a43348f710a02272429680d3036a49ba002c001000e001401b811680c333740774059924634cc5ee8b42806f06dc55687550daa00dc010854502363f1c25b4021810e1d5404c8021153e0bac0f380a9012e19a461586e680431d5436a8c3d25b2008201bc7550a4a00da002c001000e001402c8116806f1b5441f8597183a20cc01b8f4a80b310943aa80591052025c0548d6280b310943aa86d50e6201642d9858c80b306fc8f392d7004216fc2d580bc80431d5436a80610d6d001e0028001000e00840d781770a9605b402c81e5046e0e7404286d70f56067434685cd00fe066432c81db0c8a1f344f4878d12a6499a03fc243046e06bc0bb854b033a173408781cd0d1a1eac03f81170942022419686d7035e0e740f281b501fa49bc06e8251033e02dc40387cd00da09ec2cd8655221615b203fc6d70f56427403f914100264854323878d02a2159c0d1408582da090c0d7822d001e0fb43648bdb13e227a44dc8c6d035219043bd8feb1caa3ab416985510c5219c41d5862e80b300840ce81c5000e000408b801582aa005404c805880e71b244ed89d913d626d4636885b0ef618a472a4021800a00040108651150639ec98a8111079a079408b810900e6021404f4073879a10cc0f28109010a313c3a28b690d1a025403980270796022a04ac6550cf219f413384b70dae074a045c82902a219bc16b879708d60d3a042c43313b627644f189eb1972))) (q (q (ReplayFast.packedGroup 6 0x11c030803d13260f6430f85eb0d3900f617b82ad04ad004e01d800d03ca00140098dfb007a2d245ae8b3308460c6c01f8b7f0cb241dc2eb921d13d224d422c87771d5d00fe0008b6f0c2a1884572858f160202ac799403d801a004c6fd803b03ca00140228057007a108c01f8073189e01644f4894b20ee44e46508a2f16562e049ef912d0cba0c6c4fc80b325e500fe000805708461ba43b58cf1007e01445788af9063641dc23189e8807b0004002800d03ca00ec0098dfb008a015c592805519e2370401e84d680af000459e8b2716aa0c6c2e393fb25e62bd46788b5e808b000400680131bf600ec0f2800500d2011402b8073189e1cf402c89e9227232843cb86550cd206540e4405780021ba46788065189e01f44f08a1f1456285c4838d04808b00040348005008a015c2c79382808b00040098b25144601a40068dfb007607940028cf1008a2bcc0328b3f13b24fec1f1818118da2084411831d063e0da43ed8feb118501a6000800d002637ec0f28005167a2c9c18d93fb15ea163c015c62315b1004e01d800d000a004c5a4949d00022d7426e8b0100ca425c5c64013807600340f28005002601a4015807500e6313c028873d00fe535c57c8659243901fe00082071d3a036c3dd407580020014006803b002601a40158b4100aa081c74e876301b64c8a015cb3d144e2d7c12c802b0e8a2d4a034c001002600ec00681e5000a1374034805700e601d4627407388e2276c4ec89e300fe27ac63688af2272328469a8ead002e3d34896857f294d015e01d800d03ca288c6e08b4b008a2bcc4f080730e8e303c3d0879f254204e201fc4710846276c4f1807f13d622bc83b9139194228bc01f4055807600340f28a231682011457986590b8e276c4ec88a90e8e323c6e5896d18da10d421b8d351fd612d409c85d901da15f447281f5026d004e00080050ed600ec00681e50dd2126c62789db13b227ac6368d3500d23fac25a85db138229cc009913900aa015c3d34069801a0f32030c46f225501666368be31c823ab48db871b1b820fa459a403b9cf6008600085050ab605e2009c47100f9003600684050002003425380d8801b00349538001010e0036446800d1cf60004002811d013e2764636801302de01643e6802100d21154070867d065205442ff8521235a4eb438188328043000401085230a4201848d68709275a17d46c6402180023374228803b000233742288711041248542ff834d1065004e0008325077a0b4476d8cdd098e148c33c845114a217fc2ca8a7f01021564388926306aa139427181b70b6d00360008005023a0194002808902de39ec000855b001a022c66e802114a2080436d85231d9e399c18582c50502020c2df82a30025020e34284930d65008600085050ab6022c0418cdd004217fc53f808c8043000429185210e120082046c0010ab6141438885ff095202042e0855f1561022e000855b0a0a06f422a80e102f617fc19484d48107000466e8d130cd21b6c0e4400d8002156c28286d71d56020c3138529001902260008c4f13b231b4446800505a2022466e84c70ac21acc34485690ad621d493180130f9a0c1417682e905e1022600083bd00d206f42b1924d051e498a010d1ad01024eb2004c00107a616b2002c00903ca00140c180f702c6042c0cb873f108a27646368ffd1b6e008434487cd044a1014042c0010a0a156c05a851d0a1651942fd87b11d323e040404005a62a00240f2800517462d6c5a38a3b284a35ec03ecc4f005e276c4ec89e300fe27ac63688af22723ab401fd12d006715fc4c94005801207940028a3f16922d7491c8b8d1af6313c017807d13b6276403f89eb18da406c89c8a310f461b32002c00903ca1b0439f8c4f13b627844ec89e3133627ac6078c6d115e33fc0bf904b00664be40ab803f000a0b24044807f16a900ce000800903ca1cfc62789d918da1b044f08c0f2096276c4cd89eb02fe33fc4f188af0066055c282803f000a0b242168c8f0caa441c6c1807f88e2448201fcb57084611c48f589868067000400481e50e7e313c4ec8c6d0d822784607904b13b6266c4f5817f19fe3d145a18b3d1c7204e41648505086e323c32a910726f100263288009111a2e541c18001001222340434009800200245c5861915c6009e2538e7a8013009401f80331766293c5ca8b5116761b0439f831b108a18444ed89d914ee2e1c4cd89eb126e26045f18b0902fe170c2e885cd0b9e002411088a10d6223cc48791e9188e449c3cb85990f46009c160841f10be056ca334033810a527401980850e7e21144ed899b19fe055c9f54033810a5274042803f0d821cfc42289db13c227644cd89eb126e303c6368cff02fe33949f5807f000a24c4216808910be00cc595408582220004045873f108a276c4cd8cff02ae02145a1408b800214142ad910706ce0004282855b220e00fc360873f108a276c4f089d9133627ac49b8c0f18da33fc0bf8ce5011601fc0028931085a217c0ad8e4315aa1884594407f80fe2cb2045c001220e4e0a01fc409293600fc5ca8383007e0004043cb95094e4d8a033c35310b900fe39f884513b6266c67f808700ce000439f884513b63d140ab803f0b320ef4168814d04d90226330902080cf1cfc42289db133633fc0ab8f4513b231b401f85990a0a156c04480010b32) (ReplayFast.packedGroup 6 0x4104145930b1f6e247406485091b9d006e000801701be00bc00291070c02478c0a8850d202613f46fb868d1442306414285991d65005e000855b0a0a441a00ac013005e079473d800107820844002832701be3c4c3098a5f03c63d0c15f841f21f2485430091e30a1a404c2c8840b0b32274ca364011804a0abc00283f116aa2d74593888b0b8e22ec69a817302c2056434985ef0c7208c434e400780020c9c2b78011000d004e0008005064e00a2003c50700a6001c2858362802300042b7829301c61b9487c87af01fd001608b80050022005401f8001000a005c00940158002004c2c780050722004400e935c802700440028015007e000400a800500222f2478980130c250056002801b00220054001935d0002006c0028011009a1664220804101be01c491485fb0bfa17b432a850d083e21844f7899d284e3acc6d8401b80020c940144017872216b200ac005002a006c00b81e51bf6011c5e48125009a1d74013935c8083109c0204027800201bc06f8071220e20ac8d692290bfa19542f684f9083e437471e40158002006c0028015004e3b6200ac0010036005c00283910eba0c34022804b06f6206c40e8425002a164c0db8a9a808b0004186875d1df2062c73385c11cda4c1c21281a50d65006e00280110722005c0228001064a1d7411a9255249212cc74281a1255a006c8fc4017800a004400b8dfb00a24d7400240518002013402381251792079403780710b1e037c8d69107245235ec2fe86550bda143420f8ecd22ba1104a548bce809b065c1cf81c0808f110c5b240178022001400b8045876e00e401fd2430c2244ec1da8af8807300043098f13114e004e1468012805301bc73d4017802e39ea00ec001064a0e3401e401780020c940378116802b000473381f718fa4ecc17784aa800b194400280170daa004400e801503c900760028017005239ec00080210022005c002875500762ab403680e1007e01144f789e9115231b442281170b1e172400e8dfb14620ddc01c40458002217420f8868807f00040028017155a1d5401d806d0f2e3c2c7b840399a06000200ec7511611005e008801d0422005c22f8038802f004400e80790422004400b8599108a372c4ed8655133627ac42e8e27008a44e45a9803f16b5011600b80110b32084442289db13d62174713899b1b96195459f8b47007f3acc2869064803b007473d40398022005c422803913b500760008005003a245c3ae87e71076151406485b51c7a045c9b78bcc803b007473d40398b32266c4f5885d1c4e00e42118b5316b62d543618d4c80732d1c36184a2803b000400881e5002e1664002801d0e7a084401f80410a8a44e44f781171256340c06f83d700de00e4914939506220c246fd814106d60854748401d804200440f280170b3221146e589db13b219744cd89eb18da1fd442e8e27003a44e41e6401d83ca2d4459e80eb086a0072020cb530e962d6a01fcb3f0e962d1a00bce7b00064c54008800303ca00fc0228211108a27643b580050e2a29cc00b80471bf6010200bc84513b231b400b89db13d6372c0b293f2808f19540098116808b000400181e50ed6001432b875d090615146fd804113d20f3408b8a73057a441a020c0050e2a31b45f18a311686011c596403f9cf6000401f85a50082084442289d917c631b400287df005a1414022855b010a441c3448eb5070d01060028e7b00021f7c28280411cfe1ec407085810bfe37dc38084f91f420132020c0010fbe1b743c6878f04d640f48d6822f009a02041198ceb1f4100fe0028e7b00021f7c020803f1cfe03842c08358807f000436e803f0f1e09ac7a191ad275a038412a8080808300043ef8041231d011e18d848121424314427404589ea000201fc5050dba01ac2c182388077000436a93488027000406f8613220e180410784fd0a4d0016328811700020014009804500c9001608b801100260014001803f008e532c088803b0d9229cc0008141079a0c6c44984cb108a19544ed91070b862602023c001008b163c73d403f80020e2c009403da51e000201dc005005a127481a913b1802224c98b89db139a2fec18d90fa805f009c00040139af6004400280030b32004c1268b4916ba3234422401380261eec0098011005e276c22f8844805f004c002800300224b442cc802d13d600ec24e898117f643ec017831b11262c9a01dc00113d616640168325078200ec22f802f9b9644e412c4013822e004c002800300224b44016802b005e34c44498b3d16b62bd4593821f06362d5c2e689811252269c302919a805f001400180110b32276c4f583cd007a29ca015c00101be03547898613057e48a2009c005000600442cc8013005600bc422402b800a000c2cc80110026276c4f58a73005600f64499138807700045a38b3d1696224c826402f912600aa009c00100e2441c32a80791b95004673d800d87f20002002c013080a00040098163001a03dc0f28005005e070410e8cf10b1e08940c68e4113f624ac7e98010805f18940004013800200ec00681e5000a004c5d98b5116ca108c0178b3b1bf60c6c9fd8b0919e22ee436485d7170e163c9d3402f96ca079401e8b870cb200bc39e874700fe2c2201ec0010846293c37484dd16121d1c028802f13b627844f1865b0cba27ac4838c0f115e44e44538aed16ee)) (q (ReplayFast.packedGroup 6 0xb2c887865d0cb60c7c25882c1024600d403b88028023002400b807500021f7c011400b800a010401f8001107e01940318057035a107c02281e3084a1d3c33c802f0c02003c28689d2801300140208047002e01d40f2854b046e059c493842308e200240e682a1033a1a3488790f72396473436186c50d8e27e43d28937003d002603a8038800f0014020807503ca01b400b806100de013400783e50622002a000c005022a00140d6819d0276001400481cd000e0004016819d0b9a012c11b816d000608b4364801300e6249c9b28260801300040158116800f001408a800501f200140208001005a06742e6804b046e05b4001822d0d92003c0158013052a024c49389e900da108c03488608003001408a800500220094003854b02da0004130800903ca007411683ed0d9202ec0d6401d800a004400386d70f5606b40ce8617003a05c2008c005033a07140028927000e152c0b68027001208dc0f284711b6e27ec4fc89a913d624dc02d80110339009e0028927004a001c2a583ed01020984004823703ca11c40ce8a3113f6045c4958079078500260028007033a00140d68009027500960028021022900460028041008e108c374876b010209840d685191042328489c8fd907f6056c0194007800a04540028041008e06742a580070d1a173401883f10096079411b816d02ce1b042f08011045a003c1f680591caa3ca432e865b13f627e44ce89a913d626d4170920b009e1df43bd805f11ee24440e7855112ba033c0248743004a1be2008c005033a152c0f281670d8200441308027032634ca013c7cd022e008e014803f0046485433c802700aa0b1c145805100ca01aa011c03f009a18040a882930e010046014806f022d001e002816d00620044003800f033a059c0cc854b07da1382008c041000a011c018819d07e2012c0f2823702da059c360854b0bc2005c0b8801104c2008c3a18fd517aa0ecc116800f07da014c3448e55008627ec0d5899d0bee0162029c041000a0fb4007822d0a0a05b4360805d0145010e72a80cf13f624444d48c5300f500460028041008e17840ce80310052012c0f2823702da059c360854b000e08b400783ed00220e941dd8c87008627e42bb89eb2416019a008c005008200440d6874126ea014c4d3406b8f2211340724031822e0014020806b04c2249c02581e5046e059c2a5810900e2067401c819921ce01040238005033a17140b687430d8207942a58517046e2f54493805b0ed600c413f91cb19421f6434b89ef13e227a42ed808f231a25ac191845d07ce155c28884f680630014020804702da1d0c360854b0a2e06745ea8fd50cc20f6401886970d2a1a72018c047008200140b687430d82152c28b8fd50cc20b044b2819d0b8a016c3b58ffd13f627e42f4899d1352023c7e58539064600c42ab830080e30104002823702da09845ea84710846073417a83c322a224a449587d9126e253c25d8e4280d7001408a8005009608dc493805b022e018601f806d00de013491480610bfa3b3403840698caa013202dc0050082152c00783ed2021016600280410a9608b41f68dae809700140068114808f00141214041800a06ba00ac04100d2337402d4001802a1d8c000837119ba01040254007800e009c014856f023e001a017c0290dba20fc04183991afd008e0148505004615bc0228059082e3d0c023802f06ea021a002c005022d007601f807d00d60074025407d80fa485403f40578942015a000c4cf0001021e1878000810b0324000408395160002040ccf1000101fe318800080fb21a40004079914e000203ac4a7000101ce2c7800080e317b4000406f80de0002036c071000101a653f800080cb184c00040639e260002030d1ad0001016e689800080b34494000405798d6000202accc70001014e826800080a33a24000404da20e0002025cec50001011e14e8000808b43e4000404181c2000201fc0df000100f61928000805f0d5c0004025804a07ca014c3270001009e2248000803b08240004015840e0002008c3bf0001001600880051cf6004e000824f10520c9c06f91072452331c7449041094a21f465240118ca24c540008005064e004c00a8011003a0192008c0050026004400ece7b0037000436a87552692037c55690f910d10046000801d000a0c9c00980150dd200bc0f28027179221144f089d9181e31b4008816f0036532c91b868d22c9006e00083270dae09149ad8a8a802300bc5e4884513b22f8c63689e1181e00445aa8a2f15f22d9c5958b7f00363fac45d821f247a3014410831f1101004630d8010804f00041c58012803b005c73d401b81e22d5200ac00107ae081c1d3803c8023009442289d918da276c4bd89eb12da22a40178109000a0fc42e38659106e47d483b82af00223fac8a580151966113c4c980ed0afa15e42f79083014a033200ac84513b627ac8a589d918da3fac8fa9077055e171c32c896d106e25ec00283f108f252bc69a8062802300944ed89eb23ea41dc15785c70cb225b441b89d918da25ec454800507e22c9c5ae801102e622ec69a805b0d261a744a0843c800f112c00340138ca239ec000802f03ca004c1088015179221144ec8c6d13b627ac4cd800501be0074883860100360544286901309fa37dc5108eba803b00040f283270caa48541658449198e) (ReplayFast.packedGroup 3 0x1408a800100061b543aa8037000a000c000875500760674010800d046e06b400a854b03ca001c0e690f713f624ac00c817100e648a400d82f505d6179c4934007800600043aa86d5007a20fc2cb88328007045c0038013000a0104023800700060f94007802d00ea08dc0b38927084600ac0d681cd054211b4004826105ea1d3c0ce85bd0b9a085c7cc88ef1f5207b449c89ef25be143c42583fa8013000400387e7107600fc3ae891700da02148ec85fc800f0014020804700ea08dc0b3854b03ca001c130801700120fc400581cd074a0bd40ce90f713f627e449589eb136a48f4905804f12220044116800f07ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2455142 : (runProg 6 (evenMask 217) (s2455142,get4 s2455142 0) p2455142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1594 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h56 h58 h59 h61 h100 h107 h112 h120 h122 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2455142 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2886 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z880,Z3886,Z880,Z880⟩,(R Z1454 u61 61),(R (R Z2169 u108 108) u122 122)⟩,⟨⟨(R u71 Z308 71),Z3257,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1031,Z3967,Z1031,Z1031⟩,Z1547,(R u112 Z2371 112)⟩,⟨⟨(R Z522 u107 107),Z3508,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1194,Z4042,Z1194,Z1194⟩,(R u65 Z1679 65),Z2573⟩,⟨⟨(R u7 Z691 7),Z3733,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1367,Z4118,Z1367,Z1367⟩,(R u70 Z1935 70),(R Z2726 u61 61)⟩⟩,⟨⟨⟨Z35,(R u57 Z2927 57),Z35,Z35⟩,⟨Z913,Z3910,Z913,Z913⟩,Z1482,(R u44 Z2243 44)⟩,⟨⟨Z368,Z3323,Z368,Z368⟩,⟨(R u6 Z1065 6),Z3985,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1572,(R u112 Z2416 112)⟩,⟨⟨(R Z575 u108 108),Z3568,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1234 57),Z4061,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1727,(R Z2615 u59 59)⟩,⟨⟨(R u71 Z729 71),Z3782,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1383,Z4139,Z1383,Z1383⟩,(R u7 Z1977 7),Z2762⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3050 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z947,Z3928,Z947,Z947⟩,Z1508,Z2306⟩,⟨⟨Z421,Z3380,Z421,Z421⟩,⟨(R u70 Z1102 70),Z4004,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1608,(R u57 Z2490 57)⟩,⟨⟨Z612,Z3599,Z612,Z612⟩,⟨(R Z1291 u58 58),Z4079,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R (R Z1797 u100 100) u107 107),Z2650⟩,⟨⟨Z786,Z3817,Z786,Z786⟩,Z1404,(R u120 (R u112 Z2051 112) 120),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3183 u58 58) u61 61),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z986,Z3949,Z986,Z986⟩,Z1529,Z2348⟩,⟨⟨Z466,Z3443,Z466,Z466⟩,⟨(R u71 Z1144 71),Z4023,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1634,(R u121 Z2529 121)⟩,⟨⟨(R u6 Z650 6),Z3654,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1322,Z4099,Z1322,Z1322⟩,Z1884,(R u120 Z2684 120)⟩,⟨⟨Z840,Z3862,Z840,Z840⟩,Z1420,Z2117,(R u120 Z2834 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2895 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z889,Z3897,Z889,Z889⟩,Z1460,Z2183⟩,⟨⟨(R u71 Z312 71),(R (R Z3261 u125 125) u128 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z3973,Z1037,Z1037⟩,Z1553,Z2382⟩,⟨⟨Z527,Z3515,Z527,Z527⟩,⟨(R u120 Z1202 120),Z4047,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u65 Z1685 65),Z2583⟩,⟨⟨(R u7 Z700 7),Z3742,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1371,(R Z4123 u107 107),Z1371,Z1371⟩,(R u70 Z1944 70),Z2742⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z2937 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z924,Z3914,Z924,Z924⟩,Z1488,Z2278⟩,⟨⟨(R u1 Z377 1),Z3333,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1073 6),Z3990,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1578,(R Z2434 u107 107)⟩,⟨⟨(R Z579 u108 108),Z3574,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u121 Z1251 121),(R Z4065 u100 100),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1743 u100 100),(R Z2620 u59 59)⟩,⟨⟨Z739,Z3787,Z739,Z739⟩,⟨Z1387,Z4151,Z1387,Z1387⟩,(R u71 Z1993 71),(R Z2777 u56 56)⟩⟩,⟨⟨⟨Z163,(R (R (R Z3099 u108 108) u122 122) u128 128),Z163,Z163⟩,⟨Z951,Z3934,Z951,Z951⟩,Z1512,Z2317⟩,⟨⟨Z437,Z3386,Z437,Z437⟩,⟨(R u7 Z1113 7),Z4011,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1612,(R u57 Z2499 57)⟩,⟨⟨Z619,Z3613,Z619,Z619⟩,⟨(R Z1295 u58 58),Z4084,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1852,Z2657⟩,⟨⟨(R u1 Z802 1),Z3830,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1408,(R u57 Z2072 57),Z2797⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3209 u122 122) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z998,Z3953,Z998,Z998⟩,Z1533,(R u112 Z2357 112)⟩,⟨⟨Z474,Z3470,Z474,Z474⟩,⟨(R u71 Z1152 71),Z4029,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1638 u128 128),Z2541⟩,⟨⟨(R u70 Z664 70),Z3668,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1336,(R (R Z4103 u100 100) u107 107),Z1336,Z1336⟩,Z1892,(R Z2697 u100 100)⟩,⟨⟨Z854,Z3873,Z854,Z854⟩,Z1424,(R u44 Z2128 44),(R u120 Z2838 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2904 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z896,Z3902,Z896,Z896⟩,Z1468,(R u44 Z2226 44)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3271,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,Z3977,Z1045,Z1045⟩,Z1563,Z2396⟩,⟨⟨(R u44 Z534 44),Z3524,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1216,(R Z4051 u100 100),Z1216,Z1216⟩,Z1701,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z706 7),Z3756,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1375,(R Z4129 u107 107),Z1375,Z1375⟩,(R u70 Z1950 70),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z2944 121),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z929,Z3918,Z929,Z929⟩,Z1493,Z2289⟩,⟨⟨Z391,Z3341,Z391,Z391⟩,⟨(R u70 Z1086 70),Z3994,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1583,(R u112 Z2476 112)⟩,⟨⟨Z590,Z3581,Z590,Z590⟩,⟨(R u121 Z1258 121),Z4070,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1749,Z2641⟩,⟨⟨(R u112 Z769 112),Z3793,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1391,Z4156,Z1391,Z1391⟩,(R u71 Z2000 71),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3104 u108 108) u122 122) u128 128),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z973,Z3938,Z973,Z973⟩,Z1517,(R Z2327 u125 125)⟩,⟨⟨Z450,Z3410,Z450,Z450⟩,⟨(R u7 Z1122 7),Z4015,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1616,(R u57 Z2506 57)⟩,⟨⟨(R Z628 u69 69),Z3619,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1307,Z4089,Z1307,Z1307⟩,Z1869,Z2667⟩,⟨⟨(R u1 Z811 1),Z3839,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1412,(R u57 Z2080 57),Z2818⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3220,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1002,Z3957,Z1002,Z1002⟩,Z1538,Z2361⟩,⟨⟨Z484,Z3483,Z484,Z484⟩,⟨Z1158,Z4033,Z1158,Z1158⟩,(R u1 Z1649 1),Z2554⟩,⟨⟨(R u70 Z673 70),Z3713,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1347 u59 59),(R Z4108 u100 100),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R Z1904 u69 69),Z2704⟩,⟨⟨Z863,Z3877,Z863,Z863⟩,Z1428,Z2148,Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u120 Z2909 120) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z902,Z3906,Z902,Z902⟩,(R Z1478 u125 125),(R u44 Z2233 44)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3318,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1056 u69 69),Z3981,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1567,(R Z2404 u48 48)⟩,⟨⟨Z558,Z3550,Z558,Z558⟩,⟨(R u57 Z1226 57),Z4056,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1715,Z2598⟩,⟨⟨(R u71 Z721 71),Z3775,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1379,Z4134,Z1379,Z1379⟩,(R u7 Z1971 7),Z2758⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z3029 121),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z937,Z3922,Z937,Z937⟩,Z1499,(R Z2301 u61 61)⟩,⟨⟨(R u65 Z405 65),Z3373,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),Z3998,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1587,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨(R Z602 u5 5),Z3593,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1269,Z4075,Z1269,Z1269⟩,Z1763,Z2645⟩,⟨⟨Z777,Z3806,Z777,Z777⟩,⟨Z1395,Z4161,Z1395,Z1395⟩,Z2005,Z2787⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3178,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z978,Z3945,Z978,Z978⟩,Z1523,Z2335⟩,⟨⟨Z457,Z3417,Z457,Z457⟩,⟨(R u7 Z1129 7),Z4019,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1624,(R u121 Z2522 121)⟩,⟨⟨(R u6 Z641 6),Z3633,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1318 u122 122),Z4093,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1879,Z2677⟩,⟨⟨(R u65 Z828 65),Z3858,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1416,(R u121 Z2098 121),Z2823⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3234 u59 59) u61 61),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1019,Z3961,Z1019,Z1019⟩,Z1543,(R u112 Z2366 112)⟩,⟨⟨Z501,Z3498,Z501,Z501⟩,⟨(R Z1186 u56 56),Z4037,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u65 Z1670 65),(R Z2566 u58 58)⟩,⟨⟨(R u70 Z679 70),Z3721,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1357,(R Z4113 u107 107),Z1357,Z1357⟩,(R u6 Z1915 6),Z2716⟩,⟨⟨Z873,Z3882,Z873,Z873⟩,(R Z1450 u61 61),(R (R Z2164 u108 108) u122 122),Z2847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z2888 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z882,Z3887,Z882,Z882⟩,Z1456,(R u44 Z2177 44)⟩,⟨⟨(R u71 Z309 71),(R (R Z3258 u125 125) u128 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z3968,Z1032,Z1032⟩,Z1549,Z2372⟩,⟨⟨(R Z524 u107 107),Z3509,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u120 Z1196 120),Z4043,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u65 Z1681 65),Z2577⟩,⟨⟨(R u7 Z694 7),Z3735,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1368,Z4120,Z1368,Z1368⟩,(R u70 Z1938 70),Z2730⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2928 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z916,Z3911,Z916,Z916⟩,Z1485,(R (R u44 Z2245 44) u48 48)⟩,⟨⟨(R u1 Z370 1),Z3325,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1067 6),Z3986,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1573,(R u112 Z2418 112)⟩,⟨⟨(R Z576 u108 108),Z3569,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 Z1235 57),Z4062,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1736,(R Z2616 u59 59)⟩,⟨⟨(R u71 Z730 71),Z3783,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1384,Z4147,Z1384,Z1384⟩,(R u7 Z1978 7),Z2770⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3052,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z948,Z3929,Z948,Z948⟩,Z1509,Z2309⟩,⟨⟨Z424,Z3382,Z424,Z424⟩,⟨(R u70 Z1103 70),Z4005,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1609,(R u57 Z2493 57)⟩,⟨⟨Z613,Z3602,Z613,Z613⟩,⟨(R Z1292 u58 58),(R Z4080 u107 107),(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1803,Z2651⟩,⟨⟨Z792,Z3823,Z792,Z792⟩,Z1405,Z2064,(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z987,Z3950,Z987,Z987⟩,Z1530,(R Z2351 u48 48)⟩,⟨⟨Z468,Z3445,Z468,Z468⟩,⟨(R u71 Z1146 71),Z4025,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1635 u128 128),(R u121 Z2531 121)⟩,⟨⟨(R u6 Z651 6),Z3656,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1325,Z4100,Z1325,Z1325⟩,Z1886,(R u120 Z2686 120)⟩,⟨⟨Z845,Z3864,Z845,Z845⟩,Z1421,Z2122,(R u120 Z2835 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2897 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z892,Z3898,Z892,Z892⟩,Z1462,Z2185⟩,⟨⟨(R u71 Z313 71),(R Z3263 u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,Z3974,Z1039,Z1039⟩,Z1555,Z2393⟩,⟨⟨Z528,Z3517,Z528,Z528⟩,⟨(R u120 Z1204 120),Z4048,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1687,(R Z2588 u122 122)⟩,⟨⟨(R u7 Z701 7),Z3746,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1372,(R Z4125 u107 107),Z1372,Z1372⟩,(R u70 Z1946 70),Z2745⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 Z2938 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z925,(R Z3915 u100 100),Z925,Z925⟩,Z1490,Z2280⟩,⟨⟨(R u1 Z379 1),Z3335,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),(R Z3991 u100 100),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1579,(R u112 Z2463 112)⟩,⟨⟨Z580,Z3575,Z580,Z580⟩,⟨(R u121 Z1252 121),Z4066,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1744,Z2625⟩,⟨⟨Z745,Z3789,Z745,Z745⟩,⟨Z1388,Z4152,Z1388,Z1388⟩,(R u71 Z1994 71),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z3100 u122 122) u128 128),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z952,Z3935,Z952,Z952⟩,Z1513,(R Z2323 u125 125)⟩,⟨⟨Z440,Z3388,Z440,Z440⟩,⟨(R u7 Z1116 7),Z4012,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1613,(R u57 Z2502 57)⟩,⟨⟨Z622,Z3614,Z622,Z622⟩,⟨Z1296,Z4085,Z1296,Z1296⟩,Z1860,Z2661⟩,⟨⟨(R u1 Z804 1),Z3833,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1409,(R u57 Z2074 57),Z2804⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3210 u122 122) u128 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z999,Z3954,Z999,Z999⟩,Z1534,(R u112 Z2358 112)⟩,⟨⟨Z477,Z3472,Z477,Z477⟩,⟨(R u71 Z1153 71),Z4030,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1639 u128 128),Z2542⟩,⟨⟨(R u70 Z667 70),Z3670,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1344 u59 59),(R Z4104 u100 100),(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1895,Z2700⟩,⟨⟨Z856,Z3874,Z856,Z856⟩,Z1425,(R u44 Z2130 44),(R u120 Z2839 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u120 Z2906 120) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,Z3903,Z897,Z897⟩,Z1471,(R u44 Z2227 44)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3277,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,Z3978,Z1048,Z1048⟩,Z1564,Z2398⟩,⟨⟨(R u44 Z540 44),Z3545,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u57 Z1220 57),Z4052,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1705,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z714 71),Z3757,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1376,(R Z4130 u107 107),Z1376,Z1376⟩,(R u70 Z1951 70),(R Z2751 u125 125)⟩⟩,⟨⟨⟨Z88,(R (R (R u121 Z2945 121) u122 122) u125 125),Z88,Z88⟩,⟨Z931,(R Z3919 u107 107),Z931,Z931⟩,Z1494,(R Z2297 u61 61)⟩,⟨⟨(R u65 Z396 65),Z3351,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),(R Z3995 u107 107),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1584,(R (R u112 (R Z2482 u108 108) 112) u128 128)⟩,⟨⟨Z596,Z3582,Z596,Z596⟩,⟨(R u121 Z1260 121),Z4071,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1752,Z2642⟩,⟨⟨Z771,Z3801,Z771,Z771⟩,⟨Z1392,Z4157,Z1392,Z1392⟩,(R u71 Z2002 71),Z2784⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3158,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z975,Z3941,Z975,Z975⟩,Z1518,(R Z2328 u125 125)⟩,⟨⟨Z451,Z3412,Z451,Z451⟩,⟨(R u7 Z1124 7),Z4016,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1618,Z2511⟩,⟨⟨Z633,Z3620,Z633,Z633⟩,⟨Z1309,(R Z4090 u100 100),Z1309,Z1309⟩,(R Z1874 u5 5),(R Z2672 u56 56)⟩,⟨⟨Z814,Z3840,Z814,Z814⟩,Z1413,(R u57 Z2081 57),Z2819⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3231,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1003,Z3958,Z1003,Z1003⟩,Z1539,Z2362⟩,⟨⟨Z490,Z3488,Z490,Z490⟩,⟨Z1163,Z4034,Z1163,Z1163⟩,(R u1 Z1653 1),(R Z2562 u58 58)⟩,⟨⟨(R u70 Z674 70),Z3716,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1348 u59 59),(R Z4110 u100 100),(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1905,Z2706⟩,⟨⟨Z866,Z3879,Z866,Z866⟩,Z1430,Z2150,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R u120 Z2910 120) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z903,Z3907,Z903,Z903⟩,(R Z1479 u125 125),(R u44 Z2237 44)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3319,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,Z3982,Z1057,Z1057⟩,Z1569,(R u112 Z2410 112)⟩,⟨⟨Z559,Z3563,Z559,Z559⟩,⟨(R u57 Z1229 57),Z4057,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1716,Z2601⟩,⟨⟨(R u71 Z723 71),Z3776,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1380,Z4135,Z1380,Z1380⟩,(R u7 Z1973 7),Z2759⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z3036 121),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z939,Z3925,Z939,Z939⟩,Z1500,(R Z2302 u61 61)⟩,⟨⟨(R u65 Z409 65),Z3375,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1097 70),Z4001,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1589,(R (R u112 (R Z2486 u108 108) 112) u128 128)⟩,⟨⟨Z607,Z3595,Z607,Z607⟩,⟨Z1274,Z4076,Z1274,Z1274⟩,Z1784,Z2646⟩,⟨⟨(R u112 Z778 112),Z3810,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1400,Z4165,Z1400,Z1400⟩,Z2011,Z2788⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3179 u58 58) u61 61),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z979,Z3946,Z979,Z979⟩,Z1525,Z2337⟩,⟨⟨Z459,Z3425,Z459,Z459⟩,⟨(R u7 Z1130 7),(R Z4020 u100 100),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1625,(R u121 Z2523 121)⟩,⟨⟨(R u6 Z642 6),Z3635,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1319 u122 122),Z4095,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1880,(R u120 Z2678 120)⟩,⟨⟨(R u65 Z830 65),Z3859,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1417,(R u121 Z2100 121),Z2824⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3237 u59 59) u61 61),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1022,Z3962,Z1022,Z1022⟩,Z1544,(R u112 Z2367 112)⟩,⟨⟨Z503,Z3500,Z503,Z503⟩,⟨(R Z1187 u56 56),(R Z4038 u107 107),(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R u65 Z1673 65),(R Z2567 u58 58)⟩,⟨⟨Z682,Z3722,Z682,Z682⟩,⟨Z1358,Z4114,Z1358,Z1358⟩,(R u6 Z1923 6),(R Z2721 u61 61)⟩,⟨⟨Z875,Z3883,Z875,Z875⟩,(R Z1451 u61 61),(R (R Z2166 u108 108) u122 122),Z2849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2891 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,Z3889,Z884,Z884⟩,Z1457,(R u44 Z2179 44)⟩,⟨⟨(R u71 Z310 71),(R (R Z3259 u125 125) u128 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,Z3969,Z1034,Z1034⟩,Z1550,Z2374⟩,⟨⟨(R Z525 u107 107),Z3510,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u120 Z1198 120),Z4045,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R u65 Z1682 65),Z2579⟩,⟨⟨(R u7 Z695 7),Z3737,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1369,Z4121,Z1369,Z1369⟩,(R u70 Z1940 70),Z2736⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z919,Z3912,Z919,Z919⟩,Z1486,Z2276⟩,⟨⟨(R u1 Z373 1),Z3328,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),Z3987,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1575,Z2422⟩,⟨⟨(R Z577 u108 108),Z3570,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u121 Z1246 121),Z4063,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1741 u100 100),(R Z2618 u59 59)⟩,⟨⟨(R u71 Z732 71),Z3784,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1385,Z4148,Z1385,Z1385⟩,(R u71 Z1988 71),Z2771⟩⟩,⟨⟨⟨Z141,(R (R Z3074 u58 58) u59 59),Z141,Z141⟩,⟨Z949,Z3930,Z949,Z949⟩,Z1510,Z2311⟩,⟨⟨Z431,Z3384,Z431,Z431⟩,⟨Z1105,Z4009,Z1105,Z1105⟩,Z1610,(R u57 Z2496 57)⟩,⟨⟨Z616,Z3603,Z616,Z616⟩,⟨(R Z1293 u58 58),Z4081,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u44 Z1814 44),Z2655⟩,⟨⟨(R u1 Z795 1),Z3824,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1406,(R u57 Z2067 57),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z988,Z3951,Z988,Z988⟩,Z1531,(R Z2355 u48 48)⟩,⟨⟨Z469,Z3446,Z469,Z469⟩,⟨(R u71 Z1148 71),Z4026,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1636 u128 128),(R u121 Z2532 121)⟩,⟨⟨(R u6 Z653 6),Z3661,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1330,Z4101,Z1330,Z1330⟩,Z1889,Z2688⟩,⟨⟨Z847,Z3866,Z847,Z847⟩,Z1422,Z2124,(R u120 Z2836 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2898 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,Z3900,Z894,Z894⟩,Z1465,(R Z2196 u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3265,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z3975,Z1041,Z1041⟩,Z1561,Z2394⟩,⟨⟨Z529,Z3519,Z529,Z529⟩,⟨(R u120 Z1207 120),Z4049,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1693,(R Z2589 u122 122)⟩,⟨⟨(R u7 Z703 7),Z3749,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1373,(R Z4126 u107 107),Z1373,Z1373⟩,(R u70 Z1947 70),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z2942 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z926,(R Z3916 u100 100),Z926,Z926⟩,Z1491,Z2283⟩,⟨⟨(R u1 Z383 1),Z3337,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1076 6),(R Z3992 u100 100),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1581,(R u112 Z2465 112)⟩,⟨⟨Z583,Z3577,Z583,Z583⟩,⟨(R u121 Z1255 121),(R Z4067 u107 107),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1745 u100 100),Z2629⟩,⟨⟨Z751,Z3791,Z751,Z751⟩,⟨Z1389,Z4153,Z1389,Z1389⟩,(R u71 Z1997 71),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R Z3101 u108 108) u122 122) u128 128),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z964,Z3936,Z964,Z964⟩,Z1514,(R Z2325 u125 125)⟩,⟨⟨Z442,Z3390,Z442,Z442⟩,⟨(R u7 Z1118 7),Z4013,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1614,(R u57 Z2503 57)⟩,⟨⟨Z625,Z3615,Z625,Z625⟩,⟨Z1303,Z4087,Z1303,Z1303⟩,Z1863,Z2662⟩,⟨⟨(R u1 Z806 1),Z3835,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1410,(R u57 Z2076 57),Z2806⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3211,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1000,(R Z3955 u100 100),Z1000,Z1000⟩,Z1535,(R u112 Z2359 112)⟩,⟨⟨Z478,Z3473,Z478,Z478⟩,⟨(R u71 Z1155 71),Z4031,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1640,Z2545⟩,⟨⟨(R u70 Z668 70),Z3708,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1345 u59 59),(R Z4106 u100 100),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R Z1900 u69 69),Z2701⟩,⟨⟨Z858,Z3875,Z858,Z858⟩,Z1426,Z2135,(R u120 Z2840 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u120 Z2907 120) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z898,Z3904,Z898,Z898⟩,(R Z1476 u125 125),(R u44 Z2231 44)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3289 u48 48) u56 56),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),Z3979,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1565,Z2399⟩,⟨⟨(R u44 Z543 44),Z3546,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u57 Z1223 57),(R Z4053 u107 107),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1707,Z2594⟩,⟨⟨(R u71 Z717 71),Z3763,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1377,(R Z4131 u107 107),Z1377,Z1377⟩,Z1952,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z3026 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z933,(R Z3920 u107 107),Z933,Z933⟩,Z1496,(R Z2299 u61 61)⟩,⟨⟨(R u65 Z399 65),Z3352,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),(R Z3996 u107 107),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1585,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨Z599,Z3589,Z599,Z599⟩,⟨(R u121 Z1261 121),Z4072,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1754,Z2643⟩,⟨⟨(R u112 Z772 112),Z3803,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1393,Z4159,Z1393,Z1393⟩,(R u71 Z2003 71),Z2785⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3172,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z976,Z3943,Z976,Z976⟩,Z1519,Z2329⟩,⟨⟨Z453,Z3413,Z453,Z453⟩,⟨(R u7 Z1126 7),Z4017,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1619,(R u121 Z2516 121)⟩,⟨⟨(R u6 Z635 6),Z3623,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1312,Z4091,Z1312,Z1312⟩,(R Z1875 u5 5),(R u120 Z2674 120)⟩,⟨⟨(R u65 Z821 65),Z3841,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1414,(R u57 Z2083 57),Z2820⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R Z3232 u59 59) u61 61),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1004,(R Z3959 u107 107),Z1004,Z1004⟩,Z1540,Z2363⟩,⟨⟨Z493,Z3491,Z493,Z493⟩,⟨Z1168,Z4035,Z1168,Z1168⟩,(R u1 Z1659 1),(R Z2563 u58 58)⟩,⟨⟨(R u70 Z676 70),Z3718,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1355,(R Z4111 u100 100),Z1355,Z1355⟩,(R u6 Z1912 6),Z2707⟩,⟨⟨Z868,Z3880,Z868,Z868⟩,Z1431,Z2152,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R u120 Z2911 120) u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z905,Z3908,Z905,Z905⟩,(R Z1480 u125 125),(R u44 Z2238 44)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3320,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1060 6),Z3983,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1570,(R u112 Z2411 112)⟩,⟨⟨Z564,Z3564,Z564,Z564⟩,⟨(R u57 Z1231 57),Z4058,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1724,Z2607⟩,⟨⟨(R u71 Z726 71),Z3778,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1381,Z4137,Z1381,Z1381⟩,(R u7 Z1974 7),Z2760⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z3038 121),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z942,Z3926,Z942,Z942⟩,Z1502,Z2303⟩,⟨⟨(R u65 Z411 65),Z3376,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1099 70),Z4002,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1594,(R (R u112 (R Z2487 u108 108) 112) u128 128)⟩,⟨⟨Z609,Z3596,Z609,Z609⟩,⟨Z1275,Z4077,Z1275,Z1275⟩,(R (R Z1794 u100 100) u107 107),Z2647⟩,⟨⟨(R u112 Z781 112),Z3811,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1402,Z4166,Z1402,Z1402⟩,(R u120 Z2040 120),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3180 u58 58) u61 61),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z981,Z3947,Z981,Z981⟩,Z1526,Z2339⟩,⟨⟨Z460,Z3434,Z460,Z460⟩,⟨(R u71 Z1139 71),Z4021,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1627,(R u121 Z2525 121)⟩,⟨⟨(R u6 Z644 6),Z3641,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1320 u122 122),Z4096,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1881,(R u120 Z2680 120)⟩,⟨⟨(R u65 Z832 65),Z3860,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1418,(R u121 Z2107 121),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3255,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1025 u5 5),Z3965,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1545,(R u112 Z2368 112)⟩,⟨⟨Z506,Z3501,Z506,Z506⟩,⟨Z1191,Z4039,Z1191,Z1191⟩,(R u65 Z1675 65),Z2568⟩,⟨⟨Z686,Z3724,Z686,Z686⟩,⟨Z1365,Z4116,Z1365,Z1365⟩,(R u6 Z1924 6),(R Z2722 u61 61)⟩,⟨⟨Z876,Z3884,Z876,Z876⟩,(R Z1452 u61 61),(R (R Z2167 u108 108) u122 122),Z2850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2892 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z886,Z3896,Z886,Z886⟩,Z1459,Z2181⟩,⟨⟨(R u71 Z311 71),(R (R Z3260 u125 125) u128 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z3970,Z1035,Z1035⟩,Z1552,Z2380⟩,⟨⟨(R Z526 u107 107),Z3512,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1200,Z4046,Z1200,Z1200⟩,(R u65 Z1684 65),Z2580⟩,⟨⟨(R u7 Z697 7),Z3739,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1370,Z4122,Z1370,Z1370⟩,(R u70 Z1941 70),Z2739⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 Z2936 121),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z921,Z3913,Z921,Z921⟩,Z1487,Z2277⟩,⟨⟨(R u1 Z376 1),Z3331,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1071 6),Z3989,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1576,Z2424⟩,⟨⟨(R Z578 u108 108),Z3572,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u121 Z1249 121),Z4064,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1742 u100 100),(R Z2619 u59 59)⟩,⟨⟨Z735,Z3786,Z735,Z735⟩,⟨Z1386,Z4150,Z1386,Z1386⟩,(R u71 Z1991 71),(R Z2776 u56 56)⟩⟩,⟨⟨⟨Z161,Z3087,Z161,Z161⟩,⟨Z950,Z3933,Z950,Z950⟩,Z1511,Z2315⟩,⟨⟨Z433,Z3385,Z433,Z433⟩,⟨Z1110,Z4010,Z1110,Z1110⟩,Z1611,(R u57 Z2497 57)⟩,⟨⟨Z618,Z3610,Z618,Z618⟩,⟨(R Z1294 u58 58),Z4083,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1822,Z2656⟩,⟨⟨(R u1 Z798 1),Z3825,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1407,(R u57 Z2070 57),Z2796⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z992,Z3952,Z992,Z992⟩,Z1532,(R u112 Z2356 112)⟩,⟨⟨Z472,Z3469,Z472,Z472⟩,⟨(R u71 Z1150 71),Z4027,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1637 u128 128),Z2537⟩,⟨⟨(R u70 Z661 70),Z3663,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1333,(R Z4102 u100 100),Z1333,Z1333⟩,Z1890,(R u120 Z2691 120)⟩,⟨⟨Z849,Z3868,Z849,Z849⟩,Z1423,Z2126,(R u120 Z2837 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2901 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z895,Z3901,Z895,Z895⟩,Z1466,(R u44 Z2225 44)⟩,⟨⟨Z315,Z3268,Z315,Z315⟩,⟨Z1043,Z3976,Z1043,Z1043⟩,Z1562,Z2395⟩,⟨⟨(R u44 Z531 44),Z3521,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1210,Z4050,Z1210,Z1210⟩,Z1696,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z704 7),Z3754,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1374,(R Z4127 u107 107),Z1374,Z1374⟩,(R u70 Z1949 70),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 Z2943 121),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z928,Z3917,Z928,Z928⟩,Z1492,Z2287⟩,⟨⟨(R u1 Z386 1),Z3339,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1077 6),Z3993,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1582,(R u112 Z2470 112)⟩,⟨⟨Z586,Z3579,Z586,Z586⟩,⟨(R u121 Z1257 121),Z4068,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1746,Z2639⟩,⟨⟨(R Z761 u48 48),Z3792,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨Z1390,Z4155,Z1390,Z1390⟩,(R u71 Z1999 71),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3102 u108 108) u122 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z972,Z3937,Z972,Z972⟩,Z1516,(R Z2326 u125 125)⟩,⟨⟨Z443,Z3408,Z443,Z443⟩,⟨(R u7 Z1120 7),Z4014,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1615,(R u57 Z2505 57)⟩,⟨⟨(R Z627 u69 69),Z3616,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1306,Z4088,Z1306,Z1306⟩,Z1866,Z2663⟩,⟨⟨(R u1 Z809 1),Z3837,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1411,(R u57 Z2078 57),Z2817⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3219,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1001,(R Z3956 u100 100),Z1001,Z1001⟩,Z1537,Z2360⟩,⟨⟨Z480,Z3477,Z480,Z480⟩,⟨(R u71 Z1156 71),Z4032,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u1 Z1647 1),Z2548⟩,⟨⟨(R u70 Z670 70),Z3710,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1346 u59 59),(R Z4107 u100 100),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R Z1901 u69 69),Z2703⟩,⟨⟨Z860,Z3876,Z860,Z860⟩,Z1427,(R Z2142 u58 58),(R u120 Z2841 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2908 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z900,Z3905,Z900,Z900⟩,(R Z1477 u125 125),(R u44 Z2232 44)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3317,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),Z3980,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1566,Z2401⟩,⟨⟨Z548,Z3548,Z548,Z548⟩,⟨(R u57 Z1225 57),Z4054,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1710,Z2595⟩,⟨⟨(R u71 Z720 71),Z3771,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1378,Z4133,Z1378,Z1378⟩,Z1958,Z2753⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z3027 121),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,Z3921,Z935,Z935⟩,Z1497,(R Z2300 u61 61)⟩,⟨⟨(R u65 Z403 65),Z3372,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1093 70),Z3997,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1586,(R (R u112 (R Z2484 u108 108) 112) u128 128)⟩,⟨⟨(R Z601 u5 5),Z3591,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1263,Z4074,Z1263,Z1263⟩,Z1760,Z2644⟩,⟨⟨(R u112 Z775 112),Z3805,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1394,Z4160,Z1394,Z1394⟩,(R u71 Z2004 71),Z2786⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3173,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z977,Z3944,Z977,Z977⟩,Z1522,Z2334⟩,⟨⟨Z454,Z3415,Z454,Z454⟩,⟨(R u7 Z1127 7),Z4018,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1621,(R u121 Z2519 121)⟩,⟨⟨(R u6 Z638 6),Z3627,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1317 u122 122),(R Z4092 u107 107),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z1876 u5 5),Z2675⟩,⟨⟨(R u65 Z824 65),Z3854,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1415,(R u121 Z2096 121),Z2821⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3233 u59 59) u61 61),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1013,(R Z3960 u107 107),Z1013,Z1013⟩,Z1541,Z2365⟩,⟨⟨Z496,Z3495,Z496,Z496⟩,⟨Z1174,(R Z4036 u100 100),Z1174,Z1174⟩,Z1661,(R Z2565 u58 58)⟩,⟨⟨(R u70 Z677 70),Z3719,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1356,(R Z4112 u100 100),Z1356,Z1356⟩,(R u6 Z1914 6),Z2713⟩,⟨⟨Z872,Z3881,Z872,Z872⟩,Z1442,Z2161,Z2846⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2926 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z907,Z3909,Z907,Z907⟩,Z1481,(R u44 Z2239 44)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3321,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),Z3984,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1571,(R u112 Z2412 112)⟩,⟨⟨Z574,Z3566,Z574,Z574⟩,⟨(R u57 Z1232 57),Z4060,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1725,Z2613⟩,⟨⟨(R u71 Z727 71),Z3780,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1382,Z4138,Z1382,Z1382⟩,(R u7 Z1976 7),Z2761⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z3040 121),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z945,Z3927,Z945,Z945⟩,Z1505,Z2304⟩,⟨⟨Z417,Z3378,Z417,Z417⟩,⟨(R u70 Z1100 70),Z4003,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1601,Z2488⟩,⟨⟨Z610,Z3598,Z610,Z610⟩,⟨Z1277,(R Z4078 u100 100),Z1277,Z1277⟩,(R (R Z1796 u100 100) u107 107),Z2649⟩,⟨⟨(R u112 Z784 112),Z3816,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨Z1403,Z4167,Z1403,Z1403⟩,(R u120 (R u112 Z2045 112) 120),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3181 u58 58) u61 61),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z984,Z3948,Z984,Z984⟩,Z1528,Z2346⟩,⟨⟨Z463,Z3441,Z463,Z463⟩,⟨(R u71 Z1142 71),(R Z4022 u107 107),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1630,(R u121 Z2528 121)⟩,⟨⟨(R u6 Z648 6),Z3653,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1321 u122 122),Z4097,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1883,Z2682⟩,⟨⟨(R u65 Z834 65),Z3861,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1419,(R u121 Z2109 121),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3256,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1027 u5 5),Z3966,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1546,(R u112 Z2369 112)⟩,⟨⟨Z512,Z3505,Z512,Z512⟩,⟨(R u120 Z1193 120),Z4041,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u65 Z1676 65),Z2570⟩,⟨⟨(R u7 Z688 7),Z3732,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1366,Z4117,Z1366,Z1366⟩,(R u6 Z1925 6),(R Z2725 u61 61)⟩,⟨⟨Z878,Z3885,Z878,Z878⟩,(R Z1453 u61 61),(R Z2168 u122 122),Z2858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2455142 ok2455142)
