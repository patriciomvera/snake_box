import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 1711436585126035516) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 12885426183) (lf 1400875) (lf 1400875)) (lf 12953559217) (lf 53332690034775)) (node (node (lf 10182981046451145187332) (lf 3375385) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 106114751783081) (lf 100066832859176) (lf 106114751783081) (lf 106114751783081)) (lf 128107668906181) (lf 195720318328900)) (node (node (lf 14698143899) (lf 3547567) (lf 14698143899) (lf 14698143899)) (node (lf 31339638497305) (lf 128655746220096) (lf 31339638497305) (lf 31339638497305)) (lf 62127843434569) (lf 13355938164705535279146)) (node (node (lf 55528088969251) (lf 3457383) (lf 55528088969251) (lf 55528088969251)) (node (lf 95507501207548606221221916) (lf 136355548954736) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 123709622509721) (lf 132507192090831))) (node (node (node (lf 92369178460297) (lf 16712081633) (lf 92369178460297) (lf 92369178460297)) (node (lf 7315267629) (lf 12080783412) (lf 7315267629) (lf 7315267629)) (lf 55531042054213) (lf 105785658223678075989245982)) (node (node (lf 47832447049751) (lf 3522851) (lf 47832447049751) (lf 47832447049751)) (node (lf 1482805) (lf 102266661453876) (lf 1482805) (lf 1482805)) (lf 120410416455883) (lf 1062977070777794724)) (node (node (lf 12684894365) (lf 3490121) (lf 12684894365) (lf 12684894365)) (node (lf 136901614297241) (lf 119860995244116) (lf 136901614297241) (lf 136901614297241)) (lf 8265082710607389065360) (lf 62129722712165)) (node (node (lf 125356406538405) (lf 3506545) (lf 125356406538405) (lf 125356406538405)) (lf 35738356244535) (lf 9150593986187843240088) (lf 9372026984762097385646))) (node (node (node (lf 1302673) (lf 3326211) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 15033573472) (lf 3288719399) (lf 3288719399)) (lf 47834058006599) (lf 140202699579551)) (node (node (lf 31337759301653) (lf 3162411) (lf 31337759301653) (lf 31337759301653)) (node (lf 828761849185206420) (lf 109963377180726) (lf 828761849185206420) (lf 828761849185206420)) (lf 13758980293) (lf 1071984270166769830)) (node (node (lf 12819112095) (lf 3359063) (lf 12819112095) (lf 12819112095)) (node (lf 1531963) (lf 14362312790) (lf 1531963) (lf 1531963)) (lf 1531274456545656852) (lf 110016824868412175078228012)) (node (node (lf 127005875364007) (lf 3441021) (lf 127005875364007) (lf 127005875364007)) (lf 106115691405471) (lf 990912328639266970) (lf 16175145137))) (node (node (node (lf 1237141) (lf 3293453) (lf 1237141) (lf 1237141)) (node (lf 16040452263) (lf 100065759117336) (lf 16040452263) (lf 16040452263)) (lf 44535120453701) (lf 15101321437)) (node (node (lf 119307280490633) (lf 3424567) (lf 119307280490633) (lf 119307280490633)) (node (lf 855785096552431766) (lf 119859250413626) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449731143) (lf 136904835899561)) (node (node (lf 53330676293657) (lf 3375457) (lf 53330676293657) (lf 53330676293657)) (node (lf 846779546229620890) (lf 139653010145376) (lf 846779546229620890) (lf 846779546229620890)) (lf 1540282755446259734) (lf 62129856929871)) (node (node (lf 101716168335497) (lf 14227767301) (lf 101716168335497) (lf 101716168335497)) (lf 9371810785588483047582) (lf 68725718556701) (lf 136904835801273)))) (node (node (node (node (lf 303109) (lf 1720444884026638398) (lf 303109) (lf 303109)) (node (lf 102816082665643) (lf 14630469639) (lf 102816082665643) (lf 102816082665643)) (lf 7121298999747529801888) (lf 53332690001999)) (node (node (lf 12147990677) (lf 3490073) (lf 12147990677) (lf 12147990677)) (node (lf 132504104607917) (lf 116559507521576) (lf 132504104607917) (lf 132504104607917)) (lf 128107668906121) (lf 128108474425541)) (node (node (lf 2214830107) (lf 3490115) (lf 2214830107) (lf 2214830107)) (node (lf 66524816023593) (lf 139650862661696) (lf 66524816023593) (lf 66524816023593)) (lf 62128917192781) (lf 130307900334251)) (node (node (lf 29140078370853) (lf 3441003) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557187757) (lf 139654620758136) (lf 106115557187757) (lf 106115557187757)) (lf 123709622493385) (lf 132507192058031))) (node (node (node (lf 368669) (lf 139654621692128) (lf 368669) (lf 368669)) (node (lf 11879686315) (lf 12483436602) (lf 11879686315) (lf 11879686315)) (lf 117111747322053) (lf 123710025195679)) (node (node (lf 12282175639) (lf 3309861) (lf 12282175639) (lf 12282175639)) (node (lf 1387141674337476644) (lf 117659824472116) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 119860593524939) (lf 196819964190758)) (node (node (lf 14832607389) (lf 3342667) (lf 14832607389) (lf 14832607389)) (node (lf 101716973658265) (lf 128657088397396) (lf 101716973658265) (lf 101716973658265)) (lf 14430150867) (lf 68726792478821)) (node (node (lf 56627600613411) (lf 3408249) (lf 56627600613411) (lf 56627600613411)) (lf 35738356211759) (lf 6376104027) (lf 62129856716849))) (node (node (node (lf 1695903) (lf 3482023) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 15436226662) (lf 4228243495) (lf 4228243495)) (lf 56630687948871) (lf 9371954918370892693662)) (node (node (lf 10330428900450345598996) (lf 3178801) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 34638307581975) (lf 123157516910646) (lf 34638307581975) (lf 34638307581975)) (lf 14832771277) (lf 128108608659657)) (node (node (lf 14966579355) (lf 3490135) (lf 14966579355) (lf 14966579355)) (node (lf 105016045559987) (lf 126458467762266) (lf 105016045559987) (lf 105016045559987)) (lf 121510330671253) (lf 130307900350669)) (node (node (lf 1384489) (lf 3359103) (lf 1384489) (lf 1384489)) (lf 140200686117047) (lf 53332555817037) (lf 1859763))) (node (node (node (lf 1269911) (lf 3244303) (lf 1269911) (lf 1269911)) (node (lf 62125695688745) (lf 116558433779736) (lf 62125695688745) (lf 62125695688745)) (lf 1477224663142154248) (lf 15101305049)) (node (node (lf 7969822186296669536392) (lf 3391803) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339772813353) (lf 128655343566906) (lf 31339772813353) (lf 31339772813353)) (lf 14027448519) (lf 132506789159081)) (node (node (lf 106113677893785) (lf 3490145) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738222026797) (lf 136354743648356) (lf 35738222026797) (lf 35738222026797)) (lf 122609976533143) (lf 69826572574799)) (node (node (lf 128104984289445) (lf 15301640197) (lf 128104984289445) (lf 128104984289445)) (lf 35738356162593) (lf 123709890977997) (lf 1024091)))) (node (node (node (node (lf 319495) (lf 140203773386943) (lf 319495) (lf 319495)) (node (lf 102266259734699) (lf 16107044871) (lf 102266259734699) (lf 102266259734699)) (lf 1613893) (lf 69825498701855)) (node (node (lf 117108525703317) (lf 3277083) (lf 117108525703317) (lf 117108525703317)) (node (lf 8855301943827497320592) (lf 125355600674856) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8560262138234951729288) (lf 130307766132933)) (node (node (lf 4093878293) (lf 3342661) (lf 4093878293) (lf 4093878293)) (node (lf 101717107974313) (lf 123158724870216) (lf 101717107974313) (lf 101717107974313)) (lf 132505178595533) (lf 131407411765419)) (node (node (lf 88253503491431971867082756) (lf 3285391) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557138605) (lf 119311307448473) (lf 131407411994831))) (node (node (node (lf 1417361) (lf 1144050660901912768) (lf 1417361) (lf 1417361)) (node (lf 11879686309) (lf 13422960712) (lf 11879686309) (lf 11879686309)) (lf 116561924391109) (lf 140202833862863)) (node (node (lf 118209782161559) (lf 3309863) (lf 118209782161559) (lf 118209782161559)) (node (lf 11363464596172608667668) (lf 126455917625396) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5167996997) (lf 1612349146650951718)) (node (node (lf 4228128799) (lf 3244369) (lf 4228128799) (lf 4228128799)) (node (lf 136902151184553) (lf 139652204838996) (lf 136902151184553) (lf 136902151184553)) (lf 1761491) (lf 62129722662989)) (node (node (lf 56628003266595) (lf 3506553) (lf 56628003266595) (lf 56628003266595)) (lf 69823350956063) (lf 122610379350171) (lf 1657386792661942320))) (node (node (node (lf 139273) (lf 3178761) (lf 139273) (lf 139273)) (node (lf 11879702699) (lf 16107315312) (lf 11879702699) (lf 11879702699)) (lf 127007486189767) (lf 53332689952801)) (node (node (lf 101715094462613) (lf 3375413) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437260579666835849238) (lf 131953610063926) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 15906611405) (lf 132506789404841)) (node (node (lf 8191210140627843104918) (lf 3195229) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103916399583387) (lf 14630748250) (lf 103916399583387) (lf 103916399583387)) (lf 972894631594852500) (lf 1080994218402152652)) (node (node (lf 10920724719606218145800) (lf 1187845) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 105015911309471) (lf 68725718605901) (lf 3080313))) (node (node (node (lf 1728667) (lf 3178773) (lf 1728667) (lf 1728667)) (node (lf 62126769446957) (lf 125354526933016) (lf 62126769446957) (lf 62126769446957)) (lf 128106595147973) (lf 15101206689)) (node (node (lf 1270046982769180699) (lf 3309887) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 35737953558553) (lf 139650460008506) (lf 35737953558553) (lf 35737953558553)) (lf 14966972619) (lf 8855486620552901755048)) (node (node (lf 8264866511433774596240) (lf 3391845) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723570860085) (lf 131956831289446) (lf 68723570860085) (lf 68723570860085)) (lf 999917878962077846) (lf 61030076833839)) (node (node (lf 128104984289417) (lf 16643981317) (lf 128104984289417) (lf 128104984289417)) (lf 11806208975238779502624) (lf 123709890928845) (lf 1040443)))) (node (node (node (node (lf 79790579942186610048679940) (lf 17114800321) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288703019) (lf 10200743953) (lf 3288703019) (lf 3288703019)) (lf 55530505150531) (lf 69825364418639)) (node (node (lf 1237015) (lf 3277089) (lf 1237015) (lf 1237015)) (node (lf 1482931) (lf 136350717116456) (lf 1482931) (lf 1482931)) (lf 58829040083011) (lf 1062977070778040516)) (node (node (lf 10537361557) (lf 3375433) (lf 10537361557) (lf 10537361557)) (node (lf 106115288719513) (lf 131954818023496) (lf 106115288719513) (lf 106115288719513)) (lf 123709085556937) (lf 1071986469458493610)) (node (node (lf 125906229469349) (lf 3408241) (lf 125906229469349) (lf 125906229469349)) (lf 864795044787617948) (lf 136904298930329) (lf 140203773452495))) (node (node (node (lf 1679533) (lf 3195139) (lf 1679533) (lf 1679533)) (node (lf 15906218149) (lf 14362484822) (lf 15906218149) (lf 15906218149)) (lf 1026937276964864197) (lf 122610245099679)) (node (node (lf 118209782210711) (lf 3424553) (lf 118209782210711) (lf 118209782210711)) (node (lf 101716973625493) (lf 12080611380) (lf 101716973625493) (lf 101716973625493)) (lf 6241755205) (lf 131407143297191)) (node (node (lf 6375596055) (lf 3424597) (lf 6375596055) (lf 6375596055)) (node (lf 9150449853405433594024) (lf 126458199326806) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 186923151433796) (lf 68726792429645)) (node (node (lf 88859811084653856798556166) (lf 3219847) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 96114251527134608856825886) (lf 122610245001371) (lf 16175194289))) (node (node (node (lf 1187977) (lf 3178765) (lf 1187977) (lf 1187977)) (node (lf 11745452199) (lf 17046683665) (lf 11745452199) (lf 11745452199)) (lf 126457663258823) (lf 12986944728738600452128)) (node (node (lf 101715094462601) (lf 3506485) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015642742935) (lf 105565599039546) (lf 105015642742935) (lf 105015642742935)) (lf 6376005711) (lf 136905372803301)) (node (node (lf 53330676293663) (lf 3211615) (lf 53330676293663) (lf 53330676293663)) (node (lf 102816351084699) (lf 128657893703776) (lf 102816351084699) (lf 102816351084699)) (lf 52232641372183) (lf 1080994217999302828)) (node (node (lf 92919941079177) (lf 12214255621) (lf 92919941079177) (lf 92919941079177)) (lf 140200551833775) (lf 53332555767837) (lf 25233924152))) (node (node (node (lf 46731190542357) (lf 3162391) (lf 46731190542357) (lf 46731190542357)) (node (lf 91882494649641645491191824) (lf 136349643374616) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 119310502125705) (lf 15772475619)) (node (node (lf 12550643867) (lf 3440961) (lf 12550643867) (lf 12550643867)) (node (lf 66524279136281) (lf 119859653066816) (lf 66524279136281) (lf 66524279136281)) (lf 16040845519) (lf 1925227)) (node (node (lf 2886000675) (lf 3539301) (lf 2886000675) (lf 2886000675)) (node (lf 68723839311917) (lf 131957099724906) (lf 68723839311917) (lf 68723839311917)) (lf 136903762043093) (lf 110621361578709332567638062)) (node (node (lf 8560081976655523119240) (lf 10200743943) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12953575609) (lf 1008927827197264028) (lf 13946306041454304903226))))) (node (node (node (node (node (lf 1161964990027055108) (lf 2089087) (lf 1161964990027055108) (lf 1161964990027055108)) (node (lf 25841543503907) (lf 13422362631) (lf 25841543503907) (lf 25841543503907)) (lf 12953559201) (lf 53332690034767)) (node (node (lf 10537345173) (lf 3408153) (lf 10537345173) (lf 10537345173)) (node (lf 132503030849705) (lf 102265856147496) (lf 132503030849705) (lf 132503030849705)) (lf 119310502109321) (lf 195720318328868)) (node (node (lf 120409073901723) (lf 3359043) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524279119913) (lf 131954281152576) (lf 66524279119913) (lf 66524279119913)) (lf 62128917192783) (lf 131407546245323)) (node (node (lf 29140078338083) (lf 3506535) (lf 29140078338083) (lf 29140078338083)) (node (lf 95509714830349899919622172) (lf 16107143280) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 136903762043081) (lf 132507192090799))) (node (node (node (lf 109961364504713) (lf 16712081601) (lf 109961364504713) (lf 109961364504713)) (node (lf 4094009381) (lf 12214255633) (lf 4094009381) (lf 4094009381)) (lf 55531042086981) (lf 123710025195735)) (node (node (lf 10256632915856673923078) (lf 3178789) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 33538930286629) (lf 105565196386356) (lf 33538930286629) (lf 33538930286629)) (lf 129206509478091) (lf 1892455)) (node (node (lf 14832378013) (lf 3539273) (lf 14832378013) (lf 14832378013)) (node (lf 106115288703145) (lf 123159530176596) (lf 106115288703145) (lf 106115288703145)) (lf 8855378520966094717072) (lf 68727060930667)) (node (node (lf 125356406571173) (lf 3539313) (lf 125356406571173) (lf 125356406571173)) (lf 35738356244527) (lf 9150593986187843141784) (lf 1974385))) (node (node (node (lf 1433745) (lf 3350935) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 15301640209) (lf 4228259887) (lf 4228259887)) (lf 56630151028807) (lf 9371954918371161194702)) (node (node (lf 18143619768329) (lf 3195179) (lf 18143619768329) (lf 18143619768329)) (node (lf 846776247694688404) (lf 116560447045686) (lf 846776247694688404) (lf 846776247694688404)) (lf 14832738507) (lf 1071983720075411622)) (node (node (lf 14966595743) (lf 3408215) (lf 14966595743) (lf 14966595743)) (node (lf 4228358203) (lf 139652339056726) (lf 4228358203) (lf 4228358203)) (lf 121510599237829) (lf 132507057873125)) (node (node (lf 100067236446375) (lf 3473789) (lf 100067236446375) (lf 100067236446375)) (lf 140200686117051) (lf 999919527894007962) (lf 16174948529))) (node (node (node (lf 1269909) (lf 3326221) (lf 1269909) (lf 1269909)) (node (lf 16040583343) (lf 102264782405656) (lf 16040583343) (lf 16040583343)) (lf 40136939708425) (lf 15101321433)) (node (node (lf 6789122479188201341064) (lf 3473719) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 855784546461073558) (lf 123157785346106) (lf 855784546461073558) (lf 855784546461073558)) (lf 7449862223) (lf 128108474212521)) (node (node (lf 87045020344130017658339344) (lf 3408225) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 855786745484361882) (lf 126459138850916) (lf 855786745484361882) (lf 855786745484361882)) (lf 122610110881991) (lf 69826572574823)) (node (node (lf 128105521160359) (lf 14362001413) (lf 128105521160359) (lf 128105521160359)) (lf 1581121) (lf 105180088500219139439820828) (lf 136904768684216)))) (node (node (node (node (lf 565253) (lf 17114718431) (lf 565253) (lf 565253)) (node (lf 129204361732267) (lf 15301640199) (lf 129204361732267) (lf 129204361732267)) (lf 4765294659) (lf 69825498701911)) (node (node (lf 14295474325) (lf 3522841) (lf 14295474325) (lf 14295474325)) (node (lf 132504104607913) (lf 117659019165736) (lf 132504104607913) (lf 132504104607913)) (lf 8560262142083443769540) (lf 128108474425509)) (node (node (lf 2214830101) (lf 3178821) (lf 2214830101) (lf 2214830101)) (node (lf 66524816023577) (lf 116561655005256) (lf 66524816023577) (lf 66524816023577)) (lf 62128917192777) (lf 130307900137643)) (node (node (lf 55528357437477) (lf 3178861) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557187741) (lf 17046683772) (lf 106115557187741) (lf 106115557187741)) (lf 136904298930389) (lf 140203907735759))) (node (node (node (lf 630829) (lf 139654621692096) (lf 630829) (lf 630829)) (node (lf 11611234469) (lf 12885426193) (lf 11611234469) (lf 11611234469)) (lf 125907840344261) (lf 123710025162959)) (node (node (lf 14429659287) (lf 3326245) (lf 14429659287) (lf 14429659287)) (node (lf 1387141674337476628) (lf 119858847760436) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 128656686547147) (lf 1612349146650951718)) (node (node (lf 8117414157133615939732) (lf 3440975) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136901614280873) (lf 131955623329876) (lf 136901614280873) (lf 136901614280873)) (lf 14698586323) (lf 59930565189709)) (node (node (lf 30239724216359) (lf 3424633) (lf 30239724216359) (lf 30239724216359)) (lf 35738356211743) (lf 12765570287955624935450) (lf 62129722499121))) (node (node (node (lf 1695919) (lf 3514795) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 15704342545) (lf 7449468967) (lf 7449468967)) (lf 98530627489893313900199942) (lf 1843297)) (node (node (lf 10330428896601853558792) (lf 3211569) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1396149973103861798) (lf 125356540198966) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 15906513101) (lf 128108608659625)) (node (node (lf 12819095703) (lf 3539287) (lf 12819095703) (lf 12819095703)) (node (lf 105016045559979) (lf 128657491050586) (lf 105016045559979) (lf 105016045559979)) (lf 990910679573217476) (lf 130307900350637)) (node (node (lf 22542605918217) (lf 3383707) (lf 22542605918217) (lf 22542605918217)) (lf 140200686117039) (lf 68725987057755) (lf 1728691))) (node (node (node (lf 1466519) (lf 3260687) (lf 1466519) (lf 1466519)) (node (lf 62126769446959) (lf 117657945423896) (lf 62126769446959) (lf 62126769446959)) (lf 1477224663142137864) (lf 15101305041)) (node (node (lf 7969822190145161576584) (lf 3178813) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339772813337) (lf 131953878499386) (lf 31339772813337) (lf 31339772813337)) (lf 14966989007) (lf 136904835670185)) (node (node (lf 123705863938201) (lf 3514795) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723839311931) (lf 15301836900) (lf 68723839311931) (lf 68723839311931)) (lf 999917878962176198) (lf 69826572574767)) (node (node (lf 101716168319113) (lf 15435874309) (lf 101716168319113) (lf 101716168319113)) (lf 35738222010417) (lf 123709890977949) (lf 1024059)))) (node (node (node (node (lf 581639) (lf 140203706269886) (lf 581639) (lf 581639)) (node (lf 128654538801323) (lf 16643981319) (lf 128654538801323) (lf 128654538801323)) (lf 46734143692867) (lf 52232909938767)) (node (node (lf 117110136316053) (lf 3178785) (lf 117110136316053) (lf 117110136316053)) (node (lf 8855301943827497287824) (lf 126455112319016) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8560262142083443769480) (lf 130307766132901)) (node (node (lf 6241361941) (lf 3162439) (lf 6241361941) (lf 6241361941)) (node (lf 101717107974297) (lf 125357748158536) (lf 101717107974297) (lf 101717107974297)) (lf 123709085573321) (lf 129207851638955)) (node (node (lf 88255274378863047984037892) (lf 3309935) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557138589) (lf 136903762026649) (lf 131407411994799))) (node (node (node (lf 1679505) (lf 136355549806784) (lf 1679505) (lf 1679505)) (node (lf 12685025453) (lf 14227767313) (lf 12685025453) (lf 12685025453)) (lf 125358017413317) (lf 140202833862815)) (node (node (lf 12282224791) (lf 3326247) (lf 12282224791) (lf 12282224791)) (node (lf 103915996995749) (lf 128654940913716) (lf 103915996995749) (lf 103915996995749)) (lf 5436448837) (lf 131407277777123)) (node (node (lf 6375612447) (lf 3342673) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184537) (lf 119861129461846) (lf 136902151184537) (lf 136902151184537)) (lf 1794259) (lf 62129722662957)) (node (node (lf 56628540137507) (lf 3539321) (lf 56628540137507) (lf 56628540137507)) (lf 34638576148527) (lf 121510733439179) (lf 1657386792527724592))) (node (node (node (lf 270353) (lf 3211529) (lf 270353) (lf 270353)) (node (lf 11879702695) (lf 16644186232) (lf 11879702695) (lf 11879702695)) (lf 127008023060679) (lf 53332555735073)) (node (node (lf 119307280507029) (lf 3391797) (lf 119307280507029) (lf 119307280507029)) (node (lf 1396149973036613654) (lf 136351656640566) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 8707854109071898132676) (lf 136904835915977)) (node (node (lf 1318945) (lf 3277149) (lf 1318945) (lf 1318945)) (node (lf 105015911276715) (lf 139652607492186) (lf 105015911276715) (lf 105015911276715)) (lf 990909030104334484) (lf 1080994218402152620)) (node (node (lf 10920724719606218129416) (lf 10200743941) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 140200551866551) (lf 68725718605853) (lf 25233924152))) (node (node (node (lf 945853788618670228) (lf 3195157) (lf 945853788618670228) (lf 945853788618670228)) (node (lf 62126769446953) (lf 126454038577176) (lf 62126769446953) (lf 62126769446953)) (lf 110514274869385) (lf 8302034753247350751392)) (node (node (lf 1270064574955225115) (lf 3350935) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 66524816023607) (lf 109964048269376) (lf 66524816023607) (lf 66524816023607)) (lf 16040714443) (lf 9150634525732254580904)) (node (node (lf 8265006124671624773776) (lf 3424613) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738221977645) (lf 136354877866086) (lf 35738221977645) (lf 35738221977645)) (lf 999917328870719638) (lf 69826438291535)) (node (node (lf 128105521160329) (lf 1015813) (lf 128105521160329) (lf 128105521160329)) (lf 11806208975238511067168) (lf 123709890928797) (lf 876635)))) (node (node (node (node (lf 79791760533807327459983364) (lf 17114734817) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7315234859) (lf 10201735192) (lf 7315234859) (lf 7315234859)) (lf 55531042021443) (lf 69825364418591)) (node (node (lf 30238650343447) (lf 3359011) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550856883) (lf 11275305000) (lf 12550856883) (lf 12550856883)) (lf 12175256455500821782594) (lf 1062977070778040484)) (node (node (lf 12684861595) (lf 3408201) (lf 12684861595) (lf 12684861595)) (node (lf 136902151184567) (lf 13422788680) (lf 136902151184567) (lf 136902151184567)) (lf 132505178579145) (lf 1062978719843958954)) (node (node (lf 125906229502117) (lf 3441009) (lf 125906229502117) (lf 125906229502117)) (lf 851282596235411612) (lf 136903761928345) (lf 140203773452463))) (node (node (node (lf 112161730035856) (lf 3219847) (lf 112161730035856) (lf 112161730035856)) (node (lf 15906349229) (lf 14630469649) (lf 15906349229) (lf 15906349229)) (lf 1630279) (lf 140202699612367)) (node (node (lf 963870386419859607) (lf 3457321) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 103915996881045) (lf 139650057355316) (lf 103915996881045) (lf 103915996881045)) (lf 7315497029) (lf 1071984270166999238)) (node (node (lf 6375858207) (lf 3473749) (lf 6375858207) (lf 6375858207)) (node (lf 9150449853405433594008) (lf 128657222615126) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 186923151433748) (lf 68726792429613)) (node (node (lf 100617059377319) (lf 3375485) (lf 100617059377319) (lf 100617059377319)) (lf 96114251522628260181950494) (lf 999920078253867210) (lf 16175177961))) (node (node (node (lf 1319057) (lf 3195149) (lf 1319057) (lf 1319057)) (node (lf 12819226795) (lf 17046839422) (lf 12819226795) (lf 12819226795)) (lf 126458200129735) (lf 1585320401457250336)) (node (node (lf 119307280507017) (lf 3522869) (lf 119307280507017) (lf 119307280507017)) (node (lf 855785096552530086) (lf 109963645616186) (lf 855785096552530086) (lf 855785096552530086)) (lf 7449747535) (lf 132506789388489)) (node (node (lf 35736342732825) (lf 3277151) (lf 35736342732825) (lf 35736342732825)) (node (lf 855787295844221098) (lf 131956428636256) (lf 855787295844221098) (lf 855787295844221098)) (lf 188022797295686) (lf 1957999)) (node (node (lf 128104447402149) (lf 12482723845) (lf 128104447402149) (lf 128104447402149)) (lf 140200551833759) (lf 68725987057741) (lf 16712016089))) (node (node (node (lf 46732801155093) (lf 3211543) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318524526761) (lf 10201563160) (lf 97318524526761) (lf 97318524526761)) (lf 128106595147913) (lf 128658297356515)) (node (node (lf 14698127515) (lf 3473729) (lf 14698127515) (lf 14698127515)) (node (lf 35737953542185) (lf 123158187999296) (lf 35737953542185) (lf 35737953542185)) (lf 8781650092566125297862) (lf 7449976939)) (node (node (lf 1306066984232058915) (lf 3359079) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 68723839311901) (lf 136355146301546) (lf 68723839311901) (lf 68723839311901)) (lf 119311441764505) (lf 110621361574202983892762670)) (node (node (lf 8560118005452542083208) (lf 12080021511) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12953575601) (lf 995415378645057692) (lf 8389501021))))) (node (node (node (node (node (lf 73733) (lf 8523735135) (lf 73733) (lf 73733)) (node (lf 10994520702001000833058) (lf 14227767303) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12953526433) (lf 69825498701915)) (node (node (lf 12147957909) (lf 3424537) (lf 12147957909) (lf 12147957909)) (node (lf 106114751766697) (lf 105564391079976) (lf 106114751766697) (lf 106114751766697)) (lf 128106595131529) (lf 195719848296484)) (node (node (lf 14698373275) (lf 3391811) (lf 14698373275) (lf 14698373275)) (node (lf 66524279119897) (lf 136352327729216) (lf 66524279119897) (lf 66524279119897)) (lf 53331750395977) (lf 131407546245291)) (node (node (lf 55528357404707) (lf 3539303) (lf 55528357404707) (lf 55528357404707)) (node (lf 95509714816837451367415836) (lf 139654083887216) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 119311441666201) (lf 140203907735783))) (node (node (node (lf 109962438246537) (lf 16711950529) (lf 109962438246537) (lf 109962438246537)) (node (lf 7315234853) (lf 12215001142) (lf 7315234853) (lf 7315234853)) (lf 97926090784102505085681668) (lf 123710025195727)) (node (node (lf 10256777031044749778950) (lf 3195173) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 31339638464533) (lf 109963242962996) (lf 31339638464533) (lf 31339638464533)) (lf 129207314784459) (lf 61029808136231)) (node (node (lf 12684861589) (lf 3162443) (lf 12684861589) (lf 12684861589)) (node (lf 106115288703129) (lf 125358553464916) (lf 106115288703129) (lf 106115288703129)) (lf 8855446076609906966672) (lf 62129722712141)) (node (node (lf 1368103) (lf 3252619) (lf 1368103) (lf 1368103)) (lf 35738356244511) (lf 9150593986187708924056) (lf 62129856946257))) (node (node (node (lf 1695889) (lf 3416479) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 15302008932) (lf 7449485359) (lf 7449485359)) (lf 56630687899719) (lf 8265145767599913156766)) (node (node (lf 31338296188951) (lf 3309867) (lf 31338296188951) (lf 31338296188951)) (node (lf 846777897163456660) (lf 117659958689846) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906480331) (lf 132506789404901)) (node (node (lf 10671579287) (lf 3424599) (lf 10671579287) (lf 10671579287)) (node (lf 4094124075) (lf 123159932829786) (lf 4094124075) (lf 4094124075)) (lf 121510599237781) (lf 132507057873101)) (node (node (lf 126455515512999) (lf 3506557) (lf 126455515512999) (lf 126455515512999)) (lf 106115691372719) (lf 1810525) (lf 8892402629997261095088))) (node (node (node (lf 1466517) (lf 3162383) (lf 1466517) (lf 1466517)) (node (lf 8781505959783715651750) (lf 105563317338136) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1477224663142154308) (lf 15101321425)) (node (node (lf 7969714099905612644488) (lf 3506487) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1515577) (lf 125356808634426) (lf 1515577) (lf 1515577)) (lf 100949364644900102929465414) (lf 136905372803273)) (node (node (lf 87046200935750735069642768) (lf 3440993) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1548349) (lf 128658162139236) (lf 1548349) (lf 1548349)) (lf 122610110881943) (lf 62129856897103)) (node (node (lf 128104447402121) (lf 14630469637) (lf 128104447402121) (lf 128104447402121)) (lf 35738356260913) (lf 105181121531399715726917660) (lf 1040509)))) (node (node (node (node (lf 73735) (lf 17114718399) (lf 73735) (lf 73735)) (node (lf 129205167038635) (lf 15435874311) (lf 129205167038635) (lf 129205167038635)) (lf 5033730115) (lf 53332690001951)) (node (node (lf 14295670933) (lf 3162395) (lf 14295670933) (lf 14295670933)) (node (lf 7084346957107568115856) (lf 119858042454056) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7969930299079227113608) (lf 130307497681093)) (node (node (lf 4093911069) (lf 3195205) (lf 4093911069) (lf 4093911069)) (node (lf 66524279021593) (lf 117661166649416) (lf 66524279021593) (lf 66524279021593)) (lf 101553310987325458780586000) (lf 131407411962059)) (node (node (lf 55528894308389) (lf 3309933) (lf 55528894308389) (lf 55528894308389)) (lf 103916399665325) (lf 123709622493337) (lf 140203907735727))) (node (node (node (lf 9887797121271134814212) (lf 139654621561024) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12684992683) (lf 12886089792) (lf 12684992683) (lf 12684992683)) (lf 125908377215173) (lf 140202833862871)) (node (node (lf 100615985504407) (lf 3162407) (lf 100615985504407) (lf 100615985504407)) (node (lf 1387139475112755220) (lf 123157382692916) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1679437) (lf 196819494158374)) (node (node (lf 1302559) (lf 3178833) (lf 1302559) (lf 1302559)) (node (lf 136901614280857) (lf 136353669906516) (lf 136901614280857) (lf 136901614280857)) (lf 1745107) (lf 59930565189677)) (node (node (lf 56628003282983) (lf 3449251) (lf 56628003282983) (lf 56628003282983)) (lf 69823350956087) (lf 122610379350227) (lf 1657386792662171728))) (node (node (node (lf 113261375897744) (lf 3547567) (lf 113261375897744) (lf 113261375897744)) (node (lf 7449600047) (lf 15704662122) (lf 7449600047) (lf 7449600047)) (lf 98531217785703672605851654) (lf 53332690051153)) (node (node (lf 10330428900450345598984) (lf 3309873) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1396149973103861782) (lf 126456051843126) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 14832738501) (lf 136905372803303)) (node (node (lf 14966579351) (lf 3359067) (lf 14966579351) (lf 14966579351)) (node (lf 105016045559963) (lf 131956025983066) (lf 105016045559963) (lf 105016045559963)) (lf 8117540287063797563540) (lf 132507057823949)) (node (node (lf 10920724719606218145828) (lf 3441023) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 140200686117023) (lf 53332555816989) (lf 15168323762))) (node (node (node (lf 1728663) (lf 3293455) (lf 1728663) (lf 1728663)) (node (lf 35737416605737) (lf 119856968712216) (lf 35737416605737) (lf 35737416605737)) (lf 114912455614661) (lf 15101304993)) (node (node (lf 7969822190145161560200) (lf 3277117) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 66524279136309) (lf 136351925076026) (lf 66524279136309) (lf 66524279136309)) (lf 16040730831) (lf 9150666052579048063176)) (node (node (lf 123708011454617) (lf 3539297) (lf 123708011454617) (lf 123708011454617)) (node (lf 33539064504365) (lf 139653278580836) (lf 33539064504365) (lf 33539064504365)) (lf 999917878962176150) (lf 69826438324327)) (node (node (lf 128105521160357) (lf 15704342533) (lf 128105521160357) (lf 128105521160357)) (lf 11806208975238779568176) (lf 121510733455565) (lf 1040491)))) (node (node (node (node (lf 1122313) (lf 17114800369) (lf 1122313) (lf 1122313)) (node (lf 128655344124075) (lf 1015815) (lf 128655344124075) (lf 128655344124075)) (lf 55530236715075) (lf 69825364451415)) (node (node (lf 117110136348821) (lf 3211553) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282405043) (lf 128654135607336) (lf 12282405043) (lf 12282405043)) (lf 8560262142083443753096) (lf 128108474179749)) (node (node (lf 6241624093) (lf 3211591) (lf 6241624093) (lf 6241624093)) (node (lf 136901614297269) (lf 126457259802696) (lf 136901614297269) (lf 136901614297269)) (lf 132505178595529) (lf 1071986469458690250)) (node (node (lf 99517413531813) (lf 3342703) (lf 99517413531813) (lf 99517413531813)) (lf 864795044787683500) (lf 136904298930377) (lf 140203773485263))) (node (node (node (lf 1417373) (lf 3162371) (lf 1417373) (lf 1417373)) (node (lf 15906250925) (lf 14228267092) (lf 15906250925) (lf 15906250925)) (lf 125358554284229) (lf 122610245099727)) (node (node (lf 14429708439) (lf 3375401) (lf 14429708439) (lf 14429708439)) (node (lf 103916265447589) (lf 131953475846196) (lf 103916265447589) (lf 103916265447589)) (lf 6241787981) (lf 128108608643271)) (node (node (lf 2080595991) (lf 3375445) (lf 2080595991) (lf 2080595991)) (node (lf 136901614182553) (lf 123159664394326) (lf 136901614182553) (lf 136901614182553)) (lf 1744981) (lf 68727060930637)) (node (node (lf 56628540203047) (lf 3187075) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705591) (lf 121510733373595) (lf 16175194345))) (node (node (node (lf 401425) (lf 3227913) (lf 401425) (lf 401425)) (node (lf 12819243183) (lf 1015825) (lf 12819243183) (lf 12819243183)) (lf 127008023109831) (lf 1585320401457348688)) (node (node (lf 101715631349911) (lf 3424565) (lf 101715631349911) (lf 101715631349911)) (node (lf 101717107957927) (lf 12214829110) (lf 101717107957927) (lf 101717107957927)) (lf 1695823) (lf 136904835915945)) (node (node (lf 35736342749209) (lf 3342685) (lf 35736342749209) (lf 35736342749209)) (node (lf 105015911276699) (lf 125359358771296) (lf 105015911276699) (lf 105015911276699)) (lf 990910679573102740) (lf 1080994218401956012)) (node (node (lf 97318121824421) (lf 11274616837) (lf 97318121824421) (lf 97318121824421)) (lf 140200551866543) (lf 53332555767885) (lf 25233924152))) (node (node (node (lf 1220629) (lf 3227925) (lf 1220629) (lf 1220629)) (node (lf 91880723694654925561987088) (lf 128653061865496) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 119311039013063) (lf 15504023779)) (node (node (lf 102815008792731) (lf 3375425) (lf 102815008792731) (lf 102815008792731)) (node (lf 31339772715033) (lf 116561118134336) (lf 31339772715033) (lf 31339772715033)) (lf 14966972615) (lf 9150666052579047833768)) (node (node (lf 8265006124671624741008) (lf 3457381) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738221977629) (lf 15436054630) (lf 35738221977629) (lf 35738221977629)) (lf 123709622509781) (lf 69826438291503)) (node (node (lf 6789194545579406164104) (lf 17046683653) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11806208974138999439392) (lf 1008927827197329612) (lf 876603)))) (node (node (node (node (lf 79791760605864921497911300) (lf 17114734785) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288703013) (lf 11275477032) (lf 3288703013) (lf 3288703013)) (lf 46734412161093) (lf 105784551419033653416149022)) (node (node (lf 47830836387863) (lf 3391779) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499315) (lf 139649252048936) (lf 1499315) (lf 1499315)) (lf 12175328513094859710530) (lf 1044961022799544484)) (node (node (lf 14832345243) (lf 3424585) (lf 14832345243) (lf 14832345243)) (node (lf 101717107875993) (lf 139651399532616) (lf 101717107875993) (lf 101717107875993)) (lf 132506252353741) (lf 1071985919098699946)) (node (node (lf 98967590600869) (lf 3457393) (lf 98967590600869) (lf 98967590600869)) (lf 864795044384964764) (lf 9150593986187843240136) (lf 8855513644349823500462))) (node (node (node (lf 647215) (lf 3227907) (lf 647215) (lf 647215)) (node (lf 8707709976289488486564) (lf 14630920282) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47833655337027) (lf 140202699612319)) (node (node (lf 1253401) (lf 3506473) (lf 1253401) (lf 1253401)) (node (lf 846777897163571364) (lf 102266795671606) (lf 846777897163571364) (lf 846777897163571364)) (lf 7315628109) (lf 1071984270166999206)) (node (node (lf 10805829787) (lf 3490133) (lf 10805829787) (lf 10805829787)) (node (lf 9150449853405433495704) (lf 131955757547606) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 186922681532436) (lf 110016382146554406048989228)) (node (node (lf 127005338443943) (lf 3391869) (lf 127005338443943) (lf 127005338443943)) (lf 106115691405495) (lf 999920078253867162) (lf 16175177905))) (node (node (node (lf 1450129) (lf 3244301) (lf 1450129) (lf 1450129)) (node (lf 16040452267) (lf 92369177608216) (lf 16040452267) (lf 16040452267)) (lf 126458200178887) (lf 1585320401323032608)) (node (node (lf 119309428007063) (lf 3359031) (lf 119309428007063) (lf 119309428007063)) (node (lf 855785096552530070) (lf 116560715481146) (lf 855785096552530070) (lf 855785096552530070)) (lf 6375989323) (lf 132506789388457)) (node (node (lf 53328528777241) (lf 3318163) (lf 53328528777241) (lf 53328528777241)) (node (lf 855787295844221082) (lf 136354475212896) (lf 855787295844221082) (lf 855787295844221082)) (lf 188022797295638) (lf 62129856929895)) (node (node (lf 101716705222823) (lf 12885426181) (lf 101716705222823) (lf 101716705222823)) (lf 7084410014100092207262) (lf 68725987057693) (lf 16712016057))) (node (node (node (lf 46732801187861) (lf 3227927) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783085) (lf 139648178307096) (lf 106114751783085) (lf 106114751783085)) (lf 119311039013061) (lf 1876069)) (node (node (lf 120409073885339) (lf 3506497) (lf 120409073885339) (lf 120409073885339)) (node (lf 35737953542169) (lf 125357211287616) (lf 35737953542169) (lf 35737953542169)) (lf 1712209) (lf 7315742763)) (node (node (lf 1351717) (lf 3408231) (lf 1351717) (lf 1351717)) (node (lf 68723570810925) (lf 15704490090) (lf 68723570810925) (lf 68723570810925)) (lf 123709622509769) (lf 132507192090855)) (node (node (lf 8560118009301034123400) (lf 12214255623) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12953575585) (lf 1008927826794610844) (lf 8389500989))))) (node (node (node (node (node (lf 172037) (lf 8523604031) (lf 172037) (lf 172037)) (node (lf 10994736881380318609451) (lf 14362001415) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 12953460897) (lf 53332690034719)) (node (node (lf 14295441557) (lf 3473689) (lf 14295441557) (lf 14295441557)) (node (lf 132503030833321) (lf 109962437656616) (lf 132503030833321) (lf 132503030833321)) (lf 128107668971721) (lf 1603340847750348836)) (node (node (lf 1286173) (lf 3457347) (lf 1286173) (lf 1286173)) (node (lf 35737953443865) (lf 12885917760) (lf 35737953443865) (lf 35737953443865)) (lf 62127843418185) (lf 130307900334283)) (node (node (lf 55528894275619) (lf 3391851) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115557187765) (lf 16644014200) (lf 106115557187765) (lf 106115557187765)) (lf 136903762043033) (lf 132507192058063))) (node (node (node (lf 368645) (lf 16175079617) (lf 368645) (lf 368645)) (node (lf 7315365933) (lf 12482723857) (lf 7315365933) (lf 7315365933)) (lf 97926681079912863791333380) (lf 140202833862875)) (node (node (lf 10671562903) (lf 3227941) (lf 10671562903) (lf 10671562903)) (node (lf 33538661720085) (lf 116560312827956) (lf 33538661720085) (lf 33538661720085)) (lf 129207314800843) (lf 196819964190790)) (node (node (lf 14832345237) (lf 3195211) (lf 14832345237) (lf 14832345237)) (node (lf 136902151184565) (lf 126458065109076) (lf 136902151184565) (lf 136902151184565)) (lf 8855446076609772716176) (lf 62129722712109)) (node (node (lf 25841275035683) (lf 3375481) (lf 25841275035683) (lf 25841275035683)) (lf 69823350956091) (lf 1794139) (lf 62129856946225))) (node (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 15435874321) (lf 3154468903) (lf 3154468903)) (lf 56630687883331) (lf 9371954918371161194654)) (node (node (lf 18143619751945) (lf 3440943) (lf 18143619751945) (lf 18143619751945)) (node (lf 1499191) (lf 119858981978166) (lf 1499191) (lf 1499191)) (lf 14027432133) (lf 136904835916005)) (node (node (lf 12819095707) (lf 3473751) (lf 12819095707) (lf 12819095707)) (node (lf 11584834534455803985946) (lf 125358956118106) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 119311307415701) (lf 132507057873069)) (node (node (lf 126456052433063) (lf 3539325) (lf 126456052433063) (lf 126456052433063)) (lf 106115691372703) (lf 53332555817045) (lf 1859795))) (node (node (node (lf 1728661) (lf 3211535) (lf 1728661) (lf 1728661)) (node (lf 1450033) (lf 109961363914776) (lf 1450033) (lf 1450033)) (lf 1477220814650114056) (lf 15101321377)) (node (node (lf 7969822190145161576596) (lf 3522871) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35737953558581) (lf 126456320278586) (lf 35737953558581) (lf 35737953558581)) (lf 14027448523) (lf 136905372803241)) (node (node (lf 106113677910169) (lf 3473761) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738222026805) (lf 131956697071716) (lf 35738222026805) (lf 35738222026805)) (lf 122609976631495) (lf 62129856897071)) (node (node (lf 97318121808009) (lf 15033171973) (lf 97318121808009) (lf 97318121808009)) (lf 35738356260897) (lf 123709890978005) (lf 1024107)))) (node (node (node (node (lf 188423) (lf 17114587327) (lf 188423) (lf 188423)) (node (lf 129205167055019) (lf 15704342535) (lf 129205167055019) (lf 129205167055019)) (lf 1450199766641705027) (lf 69825498701903)) (node (node (lf 99516339658901) (lf 3195163) (lf 99516339658901) (lf 99516339658901)) (node (lf 8855234388183685070992) (lf 123156577386536) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8560226109437932765320) (lf 125909316706469)) (node (node (lf 6241394717) (lf 3227973) (lf 6241394717) (lf 6241394717)) (node (lf 106115288719541) (lf 119860189937736) (lf 106115288719541) (lf 106115288719541)) (lf 101553901283135817486237712) (lf 131407411962027)) (node (node (lf 55528894341157) (lf 3342701) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665309) (lf 136903762026697) (lf 140203773485287))) (node (node (node (lf 1286289) (lf 139654084690112) (lf 1286289) (lf 1286289)) (node (lf 15906218155) (lf 13422362641) (lf 15906218155) (lf 15906218155)) (lf 125908377247941) (lf 123710025162911)) (node (node (lf 118208171548823) (lf 3211559) (lf 118208171548823) (lf 118208171548823)) (node (lf 1387141674136010772) (lf 125356405981236) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 5436448843) (lf 1612349146650951718)) (node (node (lf 2214846487) (lf 3211601) (lf 2214846487) (lf 2214846487)) (node (lf 106115288604825) (lf 14228095060) (lf 106115288604825) (lf 106115288604825)) (lf 14698602707) (lf 68727060930661)) (node (node (lf 56628540153895) (lf 3473785) (lf 56628540153895) (lf 56628540153895)) (lf 69823350956079) (lf 122610379350219) (lf 1657386792662171696))) (node (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (node (lf 91277957943850287122169894) (lf 16107044881) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 118211393167559) (lf 53332690051105)) (node (node (lf 10330428900450345582600) (lf 3326257) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1396146674501730326) (lf 128655075131446) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 15906480325) (lf 132506789404873)) (node (node (lf 14966841503) (lf 3391835) (lf 14966841503) (lf 14966841503)) (node (lf 103916399648939) (lf 136354072559706) (lf 103916399648939) (lf 103916399648939)) (lf 990910679573217428) (lf 132507057823917)) (node (node (lf 10920724715757726105608) (lf 3473791) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 105015911309487) (lf 68725718605909) (lf 2039929))) (node (node (node (lf 1466523) (lf 3326223) (lf 1466523) (lf 1466523)) (node (lf 62125695672361) (lf 123155503644696) (lf 62125695672361) (lf 62125695672361)) (lf 119310502125765) (lf 15101272225)) (node (node (lf 1269787) (lf 3277119) (lf 1269787) (lf 1269787)) (node (lf 35737953558569) (lf 12483264570) (lf 35737953558569) (lf 35737953558569)) (lf 13893198023) (lf 9150666052579048063144)) (node (node (lf 7084274890716363292816) (lf 3375461) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 33539064504349) (lf 128658296356966) (lf 33539064504349) (lf 33539064504349)) (lf 972895731106496662) (lf 61030076833871)) (node (node (lf 128104447385737) (lf 16107044869) (lf 128104447385737) (lf 128104447385737)) (lf 11806208975238779568160) (lf 121510733455517) (lf 1040475)))) (node (node (node (node (lf 40134926082057) (lf 17114800353) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 17046683655) (lf 1417261) (lf 1417261)) (lf 46734412128323) (lf 52232909938719)) (node (node (lf 954862087519273109) (lf 3244321) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12550840499) (lf 131952670539816) (lf 12550840499) (lf 12550840499)) (lf 1663051) (lf 130307497435301)) (node (node (lf 10805813403) (lf 3227975) (lf 10805813403) (lf 10805813403)) (node (lf 106115288719529) (lf 128656283091016) (lf 106115288719529) (lf 106115288719529)) (lf 132506252353743) (lf 1071986469458690218)) (node (node (lf 125905692598437) (lf 3375473) (lf 125905692598437) (lf 125905692598437)) (lf 864795044787683484) (lf 123709622395033) (lf 140203773485231))) (node (node (node (lf 1679517) (lf 3187075) (lf 1679517) (lf 1679517)) (node (lf 12684992677) (lf 14362001425) (lf 12684992677) (lf 12684992677)) (lf 125358554316997) (lf 140202699612375)) (node (node (lf 14429905047) (lf 3408169) (lf 14429905047) (lf 14429905047)) (node (lf 103916265447573) (lf 136351522422836) (lf 103916265447573) (lf 103916265447573)) (lf 7315529805) (lf 128108608643239)) (node (node (lf 4228112407) (lf 3391829) (lf 4228112407) (lf 4228112407)) (node (lf 7084382990303170461848) (lf 125358687682646) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 51132995510293) (lf 68727060930605)) (node (node (lf 88858040197222780681601030) (lf 3195259) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216672815) (lf 122610245066955) (lf 16175194321))) (node (node (node (lf 663569) (lf 3326217) (lf 663569) (lf 663569)) (node (lf 16040468655) (lf 1187964) (lf 16040468655) (lf 16040468655)) (lf 117661570236615) (lf 1585320401457348640)) (node (node (lf 119307817394327) (lf 3473717) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015777091751) (lf 139650191573046) (lf 105015777091751) (lf 105015777091751)) (lf 5436465223) (lf 128108608430249)) (node (node (lf 53328528793625) (lf 3162463) (lf 53328528793625) (lf 53328528793625)) (node (lf 105015911211163) (lf 126458870415456) (lf 105015911211163) (lf 105015911211163)) (lf 1761367) (lf 1067481769849749676)) (node (node (lf 101716168335525) (lf 12080021509) (lf 101716168335525) (lf 101716168335525)) (lf 140200551866527) (lf 68725987057749) (lf 25233924152))) (node (node (node (lf 29139004497941) (lf 3277077) (lf 29139004497941) (lf 29139004497941)) (node (lf 91882494582086001678942224) (lf 131951596797976) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128107668906183) (lf 15772459235)) (node (node (lf 120407194837147) (lf 3408193) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524279136297) (lf 117660629778496) (lf 66524279136297) (lf 66524279136297)) (lf 16040714439) (lf 9150666052578913616040)) (node (node (lf 2617548835) (lf 3506533) (lf 2617548835) (lf 2617548835)) (node (lf 68723839311925) (lf 139653412798566) (lf 68723839311925) (lf 68723839311925)) (lf 119311441764553) (lf 110621361578709332567834670)) (node (node (lf 8560118009301034123428) (lf 1187847) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12953575613) (lf 1008927827197329564) (lf 745531)))) (node (node (node (node (lf 110512261243017) (lf 17114603713) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094042157) (lf 12080021521) (lf 4094042157) (lf 4094042157)) (lf 55530505183301) (lf 105785658228184424664121374)) (node (node (lf 47832447000599) (lf 3457315) (lf 47832447000599) (lf 47832447000599)) (node (lf 1532083) (lf 100067638165556) (lf 1532083) (lf 1532083)) (lf 12175328519692063703115) (lf 1062975421309026468)) (node (node (lf 10805813397) (lf 3457353) (lf 10805813397) (lf 10805813397)) (node (lf 136901614297257) (lf 117661971955796) (lf 136901614297257) (lf 136901614297257)) (lf 132506252353737) (lf 1941613)) (node (node (lf 125355869667493) (lf 3482023) (lf 125355869667493) (lf 125355869667493)) (lf 1564735) (lf 8265118743802991411352) (lf 9372026984762365821102))) (node (node (node (lf 9961593105864873607174) (lf 3260675) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1433647) (lf 15033171985) (lf 1433647) (lf 1433647)) (lf 56629748359235) (lf 140202699579599)) (node (node (lf 18143619768341) (lf 3522857) (lf 18143619768341) (lf 18143619768341)) (node (lf 846777897163571348) (lf 105565330604086) (lf 846777897163571348) (lf 846777897163571348)) (lf 14027432139) (lf 1044962122311188646)) (node (node (lf 10805829783) (lf 3539285) (lf 10805829783) (lf 10805829783)) (node (lf 9150449853405299277976) (lf 136353804124246) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1531274456545656852) (lf 110016824881924623630434348)) (node (node (lf 127005875314855) (lf 3416479) (lf 127005875314855) (lf 127005875314855)) (lf 106115691405487) (lf 999920078253801626) (lf 16175145169))) (node (node (node (lf 1712273) (lf 3260685) (lf 1712273) (lf 1712273)) (node (lf 12819226791) (lf 98966247473176) (lf 12819226791) (lf 12819226791)) (lf 1646665) (lf 123710025212121)) (node (node (lf 88520954912905) (lf 3408183) (lf 88520954912905) (lf 88520954912905)) (node (lf 828762948696850582) (lf 117660227125306) (lf 828762948696850582) (lf 828762948696850582)) (lf 6375989319) (lf 136904835899593)) (node (node (lf 53330676293661) (lf 3342687) (lf 53330676293661) (lf 53330676293661)) (node (lf 855787295844155546) (lf 15033401440) (lf 855787295844155546) (lf 855787295844155546)) (lf 188022327394326) (lf 69826572574827)) (node (node (lf 97318121824393) (lf 13422362629) (lf 97318121824393) (lf 97318121824393)) (lf 9371810785588751483038) (lf 68725718556749) (lf 16711884985))) (node (node (node (lf 10182836931263069331460) (lf 3277079) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 132503030849709) (lf 98967321215016) (lf 132503030849709) (lf 132503030849709)) (lf 128107132035269) (lf 59930162274341)) (node (node (lf 12550660251) (lf 3522881) (lf 12550660251) (lf 12550660251)) (node (lf 66524816023605) (lf 126456722931776) (lf 66524816023605) (lf 66524816023605)) (lf 53331750412361) (lf 7449960491)) (node (node (lf 29139809902627) (lf 3424615) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723570810909) (lf 139653681234026) (lf 68723570810909) (lf 68723570810909)) (lf 136904298930391) (lf 140203907735787)) (node (node (lf 8560118009301034107016) (lf 12482723847) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12953559225) (lf 1826911) (lf 8389369917))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x212c49b88890a7a033c4f0816118ae279a4efccb113be32124abc9b512ad32c6005800519f5277e00580050876114c23389de993b002c0038c9c98db0a5c1c382bc988b06bc643486f92be210e01f884310dd031604c80c5013e27640048007000a31b44ee8cb113ae0bf415688d3108a220c62280ce9963329c64accb113e531c6285865a988725ec4e58918987f1f2438b40c58132278c62180c5188631c44ec8c6d192a27742bf85790b060bf44f389e113be275c67e8ca713ea1fc43f787ed0a62276c4f289ed187e18d4681c4a71a0304142e14cc78a5e331a621cc6d13ba310c0058009000e00140b080cf11062214422884711a624dc4b282ad0a7a275c4f085290af230642ff86570b8a33fe046854e99fb002c003881513e627bc2eb850b19a333442a04cf1926e26fc4b14c958016001c67e89dd104a206441189e713e627d44f78c9513c2175c2a08937108a258c32b85ff0c0a33c264accfd13ba0b9400580050a5230642b785ff0fc610ec64a89df0a16119c32d8ccf1239325636986eb13aa0bd418089d9192a275a67ec9d105e20bf418389d913ae27546538c27037614c42b7856d09ea053c0264cfb8a1611aa67cc3150fc533de082836299eb1d3401d48bf909a22fa45cc9ad117133c6678856c98e30bc46384cf398de3072678c52f13c933be00580090d0933b6216869899d70f246454ce997462352673cba3127133963b186a699c711143564ce18ec61aa266fc3bd195d33760df86bc99b70a6c1e9835c99b325c445b4cd788a61aea66accc91105334e12f804c99a324e432e8ccf908e2592666ccc911ed23ae4758382999726c43ea4cc9937e234a663c6230ad925c64df8970998b0b2c5de88b4998725ac4444cc191ba32fe4e588f4997b211c4d5488d919226d44464cbb935626b447c4cb98dd6318265bc14f07c1223e4dc888e996b1cbc3414cb385360b741ff835c99631fac3f289db07a627d2657c29b05b932b64d78cab97f61aa2654c42f0075329e14a831505b922ee42488ba994b18d4651c4a70b8532861e18c9f93b61fac4f94c9d8bae150264dc9a9193326fc4de4c978af21f8a64acc271916324e12f81c49923002c003853c991f2ef44684c8d87862eba645c295061e0b72644c5290aea18b42b64c878012001461ccc39039d321661689de9903320446e4c7d8a5631f2641cc29055132064278c7f934e1f5263ec5e70b79236e42688da98f331e449b4c7b98ee275a63cc84513521f5263bc7d7135226fc46982ac98eb212c49e4c73887615ba638cc6d13b931be29e897592ea267c49d4c6d90323102635c2ad18d324f4633c96b11b1319648d8c63937e24da630c32b0fc5317e3428c5d97da235a62dc7f113e9316626885f898af14a42ba856d0c5a188c4fa87ef13c931564d389c993962722629c6a718a3307c4d34c4f801600243428c4d98061f5a625c9ab135a266a624c6370ae5311e22186a6988b0584621c9e7102e31064fa87e513e530fe4e883d1079e013261ec009000e0ab261dc453185930e661c88ba9243212c4904c39909230de4d787d8986b11242ad84e30d4d30ce4348917934a245a618c44508cd184e30984490ab530be21d86a6985b14a42bb856e985720744f74c298fae300660088d2984f0a5418a82de984b0dc41544c2385d206bc15686ad1843234460fc9cb12f53076210868498370e4401d4c198a5215e42b64c178d3a1a6c267874f0075305634e869b1827133c2184c0f89ee303a608c77d0e39303e131804c981b1d745ab4c0b839a30264bd89cb11692f365e68c0796b230163f38b5e980725c4600c9bf13512ffe0508ba897fb238c5fdc99f13012fe603a853a979b2f345af4bf782fa1a7a5f9c06b0f992f5e1eb864110252f365eb8bcd041e083452087e50fd22d845a284a7094a14cc026803b17e6041414f83d702520d725fac35d029e16f25f9cbcd041e29043f287e916c22d145ef8bf1820a16f25f7c3c106b92f5e5eb853317a12fb6424897497d7027c1664be9884214e25f3c1af05952f862ae853b17b72f6c4a04bd797ae2f825f1c4d10e292f865f085c317a12f865e6820f17c62d143f78b61101e2f845f2c29f06b92f8e5208bdf17a92f865e6820f14820d445e98b6116be1fa45a285330b862f7e31e863b00992f7633c87cc97b7213c49a4bc58006063c5e24bcd97aa2f6c5eb8bcd0f920d8c3e38a4107ae0f540268b5f0fd22d1431d85c297b72f5c5e687c906c629045e98b6107ae0f5402684a717a12f365208bd316c22f745e6871d17ae2d7c3f48b45094e01341ea8bda97bb2f4c5b08bd707ae2f6e14f836297b31c5c38e823b098a00ea5ebc10517a12f565b08bd38fca2d7a5e8cb45179f1fa45af4bcd8f2e1e54026486790ce2f2e016883b9076216a5e4c75d0d5120d641a8002978f000c5e2c02d106a26d442c4bc38fae2f061658bbf934e2ef64e588dc9777156c5dcc941109e269c3e84bb78876156a5dac84f088a2ece4bd86a69763129c31d85ba975f0a5c1c3835c975b114c2b54bab88422c425d4c1b3036a2e9e001803f107226e44334ba590ce00fa5d1c84713812e8618e80ea973f02c42b74b9d837e1afa5cdc0930aa12e6617987d4972f024c1604b9583321a725c9c2ff157d2e461848a80971f2e3455f82ff153d2e3617682f31545) (q (ReplayFast.packedGroup 6 0x1642ae855b1b66026421d8a1b0b223804072439b94ae28843f58a2907360c6450d8cdb06ca157405f82aa87370f2402e805b006200bc1cd84089c4328843e889a7109e25046e28a2d1bee28e470285ff00ba016c0228041006200bc17282ed144a19844078645081216c41cdc39b1c3232ca6e2ce21137a21144d48e1b14a238146dd85ff0b8a389c3138a411bd2370c3ea8a31143616446e24e279c4226f442289a9006600bc2fc865f0faa3716179830b1b8a28940548a1a9c4b14ac3e64e219c0a171452b87eb1452386c5288dbb0bfe016c02c80310fce1fa45268a3d0c4e14ac5208de91b8628c450d85911c4220041b283771442024c14b80ed0aa20b0c194842d033d38862c8805f00b200c438f872f148a19dc21685510d3e125404986e30339386e52b8e051bee28e46dd85ff0b8a01140208661101e202c40a881d148219145298a2d0a5616bc2d88dc31436386c51282f30faa269c4d4884f108a25044de8e2101261fac51482971c47157404c80729c43295c5168031005e28841ce83771c3f20043f387eb0e3e293451487150f920d7270dc5ff1c0a2054529881d145a17143308a411bee370c50d8041008a19142d8880f1c36295c018802f0626387a70dca57147200c401787d1134e213c4a08e1b1c3f0e7466d8e1d8fd628a270dc29505ba386604c855c9c2f30ac4b04e158dd22872709ca411bd228c2708cc1f1375383e4e589969c1b1e8438a4e0b852e0d72704c7e514b5381e04980ec9bef37dc702ca5b0fca295a701cc9912c538062a4848c9bff1d743534dfd873e0b2a6fdc43b1b5d37ce03a8df29097212c4b44df9811a0b0a6fbc02f006618b431b85f89beb0ce4049833c9be710442a84df1831a1a0a387c70f06c537be38f86809bdb1a9c60f8934986730cc01f4deb853e1f326f4cddb1bcf333c3e84de588a61b4c2c184929bc7160c3f14de182c2195a6efc07b055937760d786a89bb7142c32a48e1935a23826ecc9cd12ff26b44bf4dd7831a0aa462e8c1c9bab01ec69c4dd38cf21c5229fc0750a7d374608586569b9f06cc354484b9b2a212c4d04dcd929225ac4724dcb888a10846e4c55b17b614e26e3c05f00b20114019845d086e123a6e2c05b00b20b9418580eb143534e669c87d49b870c2c6e0c1610faa195c667cccf13553106620853a9b7f09cc0e84dbd887612326ddc033005e19842fe4db9861a1f5a6dbc55d1b6b30ac4d34db3813e15726d6cdad055536c613987ae9b5f1d6c3534dad985623426d5c31f05bd36a668a8c1c9b4f055c32d4da58fce29326d1cd150d0536863ec8c030d05367e25585c29b3b0c2c3eb48ff8cf61f32426c84d11fd366e3ed81fe97472e8c4b94d99862a0a5415e4d978a161eb26cac50b0f65364e02e8059063e07fa6c8c75b0d51363e20f86809b1b105421e84669b17027c6c4c3a10599361e2e284110aa536160d786ac9b07175c5204bbf8fae2efc1664d818e56108c3404d7f91ba272c4404d7d8e52295a6bdc365057935e62c185791462108451a4d778e421a026bac15b00ee032241cc9b9107135ce0b083f49ae3057c433c867007d35be04f855e9a93352402f805d006600c43c287570f8935b6111821d07e935ae04f82ce9ad311142858d678f5a265c5d9c9cb176535961d580a10599358e0ac83ab07e5358619581fe9abf01dc1554d5d80f614f26adc36707dd35660fc8d578eb635560d286a89aa70bfc6a8c3670551353e0be871f0d0535363908d4090b321640164d4b8c6e28e26a4c7ed14b5351e52687e714ad351664d87d49a8701ec29d4d4188421a0269fcd150d0131be18287d4906f31bc3404835906e20d269ec4450ab534e669c89b09a77271469ccc750a7534de03d82aa9a6b108434089750a7132962978ca49a6731743414925936a24921cbc4c1086d0e561cb8035072934c629585bc9a5f06fc0fe4d2d8996131c34c4d2b862e0b6a685c4551a1534a626684309a4f133421b4d258cea1a72691c301002e033a690cb430af22cc268fc56d08ea15ca68ec4510d75346e62b88d29a331b3c35e4d1785fe1f5268acc030fa124de49b88451a2726a43e84d11997a1f4248fc99f123d343e233891f109234364d787d09a171e1c35d4d098e3e1a62683cc79192134163008656994310ec3614c9f98c626a264ac1a50d79321e0d282de98f7213c4a0855a98b7161c3f14c57937e22da622cc5d056125164d6894498832f6c2ad4c2b939625024f5c2370581275613981d29113307c4b740c5813203144f88889013e27644ea83050616275c4ee8ceb18812756444809f13b203144f880990012001c63d8c9513a9279e435899111dd278e22286a693ab0a5416e82e30622069464389d493bf19dc3e64889818a27c404c888905ca0c1417c830b13ae27644ee8cdf1916276c6508c5a911303144f887d513c6026406289f1111227744f389f51942002400389a9108a234c15689d71916277c4ec49e78016002400387ef13ca1f5429789a9108a234c49b82ad0a7a275c68289e093bf1f544f1888913ba002c0048007135226bc422884911a624dc48f82ad0a7a275c4f0852918ae279c68289f5188a27ac4ef8c2a988b311462789d513d20c8c0cc8c6d193d34163f887ef13b6279467ec29719630234642c10500e522263ea800b000e00144d489b1108a) (ReplayFast.packedGroup 6 0x3c0e22a84fa90cb219401f4f0189461c5277fc22f04253bf6126824b05953bee03b837f05552186016895d10c13be6085865c9def172c590499d933a267c4b34ef5813e0bac1678dcd0ac13bce04c82ce93cf279c01f48399072000a778c43b0ae132b665687d2907709d4016883b119530fe61f835a9ddf00b4212885d121f26944874eed828a170a42dc02d10b626e446582751dd7090c12082ca9dd3083c1ad4ee7925e24364dc890c9dcb007c0714ee3803e166c0754ee1813e29a276fc59b0fc53b763ad88129b6f36dc3e84edb8e3e1a8276cc7ed16513b5e3b28767007e279c1dc4ed58456068a769c29706b53b4637587e29d9f06646364ecd853e395a765c63710253b2629787cc9d8f1f9c5944ec5882213f42464e0f8f5a25ee707897a9b2336444094ec38bfe1572760c60b0ab93afe0d28cad0fa13af664c89989d771f945974eb986c60d6c08d8bd899eb00fc43288508ea71d3c67a47518ea200e43a94eb780e223fa489c9b512253ad65978eb38fca2cc2758c1bf05b532fe0a5814f1831250665f89409d5f11143e88db50ac107ae0f681eb09293ab6304865b1d57135c2ad4ea987fe0fdc16d43df829e0f7a753c50b0eba1c8c3d64c518fa631443564ea5878e02b416e4ea395d20dac5804ea185de3a7e1d082ca97fb06bc5fe86a69d3b1b643504e9b8a5215e42a74e99831a3a546f84e97829615ca432c9b510c93a5662e82a89d272d3c2c78b0e9d231a9c44486809d1f0bcc1664e8d90263a2e1e188329d1306241b982a89d0f00fc051886b132221fa742c53912ea1a125fecbfd05953a0e210846518ca14e2740ca57102a382273fc1a50d5939f613987b29c7f1f9471f42b985721a724b9c9ad082225cc3404e7b85360b8a739ce7314ad24e64d689389cf326b44b94885935a221273bc29f1c3939d638985c29ce7205c704491d935a247232fc5770cbd17ee2fd8e049ce31db46ee48e79202239a629c2f318a61f52737c6770d3139b662987d09b3f01a46cf45fb8bf6295a735c71306c139a638983629ccf1d8c3af8a490cf22932732c2950f99398e3978d409cc30a6c3e64e5f8eb61c5a72ec4210a81396e19784089cb333945244e5780d20d7272ac39f07e5394e28581610cb939460c682ac9c9f1114726c55b0d4e392e5fd89469c93017c02c80451c8f11742494e459c6e23ea721ca1d0dd6124a720c6c70d7938fe52d85fb8bf6387271ec4111c6138ee2ad8e399b6a1f6271bc99f133938d62228e338a161192718c7d11c5f327c29c4e2d8c0238ae2228e299bb6385c2ad4e2785321f326ddc5290ad5319e33a81990d961a7249ec93d18ce0aaa6a2c09f05e236cc1d68dcd0599333e1668bff059521a6434803e9937027c4dec4450abd25a664d87d091bb376c66787d8909f1974422c96b12d117ee52b85fb1b75197e2948bac8bf7295c2fd83d3144a0f0c516865f102e206c5298a5105e621146a287c90f8e0e6c2e287e7149a19dc0828a450b861cbc389880106ca0d82422c5331bd5197e019802f0bfa14ac6f585fb07a628941e18a2d073e211440a8a5305e61f5452b8a2d05e600bc01985fd1b4a269c42788dd0f9214ac1cd8031005e04142e1871306c20e74046865f00e521163e4802f006617f42958a4114ae28b41cd85c5006229444198da50cee041452285c30e5e1c4c1b08365073a200471389bd14362114178816111ee0fba70fc1051b3d386e2088680908f211c03a88d5055537de390868291a7326c400465f81320b322fdc29f11a60e6c0228033005e204c6fb85fb0cbe00cc01785330bf537de52b85e71b771fa451e49ab8e5e1a02469c39b008a00cc01785fd0bf214ac409865f820a170c1b1871109550e6e2e28031005e17fc6dd8e1b14a20e6c52989ab145a234c5128df7062a0a543308a411c3e258c0468845057e26f432f83989bef234c51289ab1c0a00cc018802f073a37dc5148cdb0b6219842fc4df78fd6295a469c9ab1b760e6c5298e1b14a238146fb8a390bfe171402280410cc2203c4058a410c8a16bc2d88a2d11a6387c4b0884f1282389c6d98a1a9c4f016c02c832d0b26381a70fc05b00b2195432b850b02c228c450d858f065a381a469ca2d14ae017c02d8059006200bc510839d06ee0b9c4698e1f137626f44e0884f108a211c4a0896311aa195432b82ab0a16058403a8a311436163c24980e50876388604c85609c2705f43414c578e5e2912469c37705ce384c50e827318ae0aa446888d3109e21144a088b711ee07341f682c90ab9384e37086d50dd629145248a310e5e11144008c7b1375315e0c68c57148a28c43638a49035e2606222855b1093251c42489810d59315e36986df149229140d7872f031a20040e68c57137938060b08db31b8b385c32b49ab9c0a0e6c40c8a528cbf0d946dd8e1b14a2295c2e288010fce1fa438f872f149a28f452286770b5e38941a7871a8737295c7028dc5145a0e6c32f8a2519d601a44d5465f9bee28e432f8a1b0fa2269c42789410bfe36ca4d5c3c9175e387232fc39b1b8a28b470d8a511b7617fc2e2805b00b2024c19280ed0cbe1644709439b8cc237145168e050b8a1f444d488451c4226ac423896511a6269c42789411bee28e470d8a510bfe01140208a410c8a37a432b85b114620e6c5128df7147236ec2ff805f00b6))) (q (q (ReplayFast.packedGroup 6 0x3f846a1501f91b2330c63a88d7123e01ec00b842117d2348c329846aa03b19d460a501b916e073280cc07d10b2217441a88550352405e00d81cea02b0d9c7ff501396120e8456b5011927a14ea0e5c1cb0d59403e2c284530add403622a804ca017108429e500980a201540e95007848a092c0e650058faa26a4631887d90ca21a45d288591fc220f420bc4170a7102961668efd10fa0292801c583092940063d787ad04d23e227ffc07b1e4e3ff666682aa9ff70d9c7fcc15907dd3fde03e82aa9feb005c0e84fed8cea1d0c7f64ff38cee1d2c34f4ff1802e11aa7f7c6751fdb1b1434d4feb8e6214243d64fe9831a320a7f3c18d0d0d3f962788f2c9fc71df435d4fe18bb217545e54fdf86063f127eec07b18d6350a7edc09918313f6639f802d131d37ce0c68df29faf118432a4df392e233243428df305593f56058856c9fa706b40d48ba69fa317247e7c5050ca93f3634e8699047206727e5cd2d0a413f2613983ec9f8f02c416e4fc586da06241544fc39226242a7e0c27312913efe5bc850b162d3ed636386d91f6a142c5b84fbd99e214e27ddc41102fa34927dcc6d90d353ede13982fb07d93ed636386df16293ece43880809f6313dc22b4faf8cea1b1c35d4fad963a3eae1398d949f5319d434c4fa78f920b727d2c50b08d13e8e02b80530cb53e865aa8b370c022d1a51eca3d0099249e13989268007109c0018910821304bc08480f09f3f1fdc5a9487d90fa21a27cec1631f37210444c4f998baa3e5e21185389f2b3e5418482ff14fd3e56542830315453e4e7c982f706062a7a7c9ca7f05da2a024c8c36713213e463f887ef15c118567c88f93168a185459a4f938c0a182c5994f9196c22d0c3008b529f1f082c38c4f8d89d613d42494f8b87420dac1f64f898a12140c4334f878fce2cea7c2c47d09021f127c1c09507260afa7c0c09f0ac13dfe7bf8a81061a29827bfc2f905ee29727becacf0e522b2a7bdcb610b962d4a7bcc14302e13dde3a9803b085e1a7a7bacf050e293dce02584f11ee31c744a682109edf1b3c35d4f6d8fd61f9c5744f6b94ee29cc7538a669ed3053405d4f6794ee39f452e4f6589ea11727b1c7e91ec31f9c5a54f5f874e0ed455f4f5d96fe1ca45b64f5b8e521a027a5cf4b16f21ca45b34f598a16005c2344f57953a2ddc6c28ad68c8f011c32446438c8e01243214f558f6a1eec38a4f538fd61f945784f518aba3d3e6e682ce981b30345ac402580b200927a6cf4d15020bc452e4f4d860e0bbc5304f4b8e461cbc5b24f4984b20844018804c9e8f2b2c79b8a9e9e8b29b404f8ac69e871544093854a9e830a644e5c52d0f990e6e1cd85ed13953cfe05b82dc9e7b1fa479dc7eb15c126fe14c89be9e731c544a687589e6f063461249cb8b5e17bc4a6803a937f02344dcc2c1057e26de11b819e936b14ac25285af0866152a4d2c58f133f1b4c3f1499185f625ae0c682a892bb0e8417783ec92a3163c4a7c6df0fc5253638a822f0e3925260b0830707e924ae115819c924f0e8417781af0596242666083ec920f0bbc0d781d11b66006a479c18b0d05006e028801a8033014400c401d80a2007200dc00d003500660068018803b003400e402d91e600b2001c8f30005233e47988ce915723cc45548b391e622ca42bc8f310ad00fe4ae803e90bf264442f48419322210241fc991107d20f64d2883c914f2694453487d934a21f243ac9a510e921564d288548ff326e43fc490593722542481c9b9124d230e4dc88c2914b26e44524873937221ca460c9b5118122b64da88ac90f326d443c489f937e227a436c9bf10d924064df894e91d326fc474489b9396226a431c9cb10c5231e4e5894c90d72404435488b9202222a44ec96b113922864b58948881f267c207417b933e05ea3fcc9b70ff1139649584e4881f241c207489f920a103a44ec909081d226e481840e849f231c127417b913e05ea436c89d02f521ae450817a90c7226c0bd403f90da00fa42fc86b007d00b6431802c90bb2174016484190be00b2001c841000520fe41f8002907b20f40014f2985f23ca276bc7631dad2ffe0078bfe975300445d44eb780de3ada6cfc5331b3d3cd61828dd49c3f14cc70f4f098cee3c226bac2fd1ae93cce3ae89e299670f4c6594ee3866a3b8a752c3191d49029600780a484f3015413c4c118cf2304213bc05504ed058e029816282cb014c0b24081800e020213ac05504e906460048190832700240c940a3801e028a0dcc011037106de00881b68897004c225444d80261132213c00b084d109600584248a1b015c286401b800a006a00cc0050031143e02b850e803b001400e407f800e01fa798c6df1bc53cbe1938c6c9d9f0c8c767452780be149a290c05f0a41149602f85248a47017c291428f80ba0a3a146c05d05190a4e02e829282df016c0b7417580b605d20b8c05b02e10a4602e829082e7016c0b94f2d898212aa795c6e10fc53ca604f8bbe9e4f058417e83ee9e4b04a42fe8f2380720e72790c01f01d53c7e25385ba9e3b11543614f1b894e1c5278cc4a70cf21e4438a4f179b6629a278ac4a709f53b1e7638b2e9e27007c0764f11834a10ec35f4f0f832e07fa4d6c2a911ab26b446a4f0d832e1a6a4c3c9bf130d3c2e350817d19053c263a4871509821a62783c14906b93c163a287470075) (ReplayFast.packedGroup 6 0x9b6136818b0399475e00b91d6a3cb02e417151e386fe01dc1585197838a09848cb51e1882a1a128efc4fd091d321e04c8c86a3bb06940fd51db82c203228ecc7fb1c61475e21f8466a3ab18042ae51d38bae14e28e8c4a70f021c52873c6d521cd473e2dd91cd89f21c528e5c7950c76204a8e4c7b51025471e0588cdea38b0f4c40951c392f61ec28e0c261038946fe64c88f6a37b069417151bb838a0b8a457c8af036d46de12491b6a37305dc15451b784820fb28dacc6317d146ce1cf83eea363173c29d51af84e646b628587b0a35702648c851a986e60aa48d3c21d07d946961ba815f1975468e3bf8832a08315ec82051a18da21af28cfc20f06c5467684e8018a33721748ccc8a70325465e12c8716a32b098c1f05193841e0f541b14d6585ce3592818c18920613fde1ba8ff699771f5465d83eea323054c0724d5b85ce0e846ad518f8daa1f8a8c6c6011b65462e1bb807b0bae404281dc609207524f603d893d1a8546263978800a03f01ec80f5187859e46165de8960a307070c35e518183861b0a8bfc259042545f63ea8db59b6a157a8bdc52b0aa50e0e1c19179908223b28bbcc8f05551036206849aa2eb239c167517388921a9a817c60d205d45c6050855ca2df2ef41674381908223b41c04c3797f630da8b6c1af05ee32b28b5c38706b545a61cf85ff10253fee1d28ffa821b0fcc08683eca2cf12cc25a8538a2cb458c1f7810f021614ea8b1c115022214ea8b0c5850ad9457e1358efd0f5d45763008dda878b06ec1e282e0a2b7083c38b5159875a0b2a8abc537055945563be9026a2a706346d05151829e05241af514f82c20fbc47c8cbd1b39453649088fca03f063480f82aca29707ec0ff82530521452649e8540a28f09cc0e65145835e07324b5c37712d52576139895ca28701ec6d68db2a28303b4074813f02e53ef62108fbd1bb544fe0b08d4319e2195a89ec4212277063474251398da6115a89bc161226b0ddc32e8e03100144ce211913188362f1a5edcdb317b6350a897c4f10b8144b60a383dca257050c0b951298e76449e1bc8800a17b15d485e5125831e1a0a891c74b0e9200ea890c093057d2126424855ea23f310c234511d835e027c22280171ade251c4a588bb1116239c0e880cd07d20b4288dc6e509294466274845ca22f111c2248ba687cf0f9c064511581fa1702889c6091f01444604f8a7ca21f0d8c116839ca21b0d741168362a21737c474c81af12de0ddc60f8bbd0d520b3c16581371dad091e1b58926840b1eb462587d282f3091c0bc82049dff382c1b0825b1dfd44260cc869aa20f09cc3d850fb831a43ea86cc7c721b21a02882c0650f99440e6d8910192e2266287fc37b02b60fd287ec2cd21d20eac43250fb9cf21a0a87cc52b218e179c03185bd21ef26d42e050f587a60d6a879c7eb179a2b8a878ca4100992f160c38bc49fc719e47f150ef862a0b6a876c3710b9e4042875c63f0f32204a874c2cd04920b3a873c1bf063e07ea4d6c37705fa26b2654c54f0aa204a46544c1b9f06306a872c6e321c7007c2484f718f923dc2870c77d0d79437e2b790dd89ea116286dc4f708b14366208854aa1af015c028846b145d43564138b06980301ec6378c010555434e04c90d19c721572867c0cd219b222c4a550cb8e5e1eb269bc2fd1a6d43262388432a18f14ac2f3854e8c3b21bc30e50c592fe278a6fbc18d1bed18be317862b0099430e0c681cea183015c02a87b0a01340240c68a42a17f107423250bd8a52153a85dc013001e157a85cc865216f214400d50b5805a24ca829c67520a542ce2c485e70a5640ca5d6c57d175942c636687e2a15f0c1c0b083f2a15b14bc2c28fd4a15706a4354506da0da1c5a854c4c10865429e0318552a14b0d047a990a0a147208c5c250a18fe22e2a84fc44508c9427642a885ca1370fd484cc84d12d941f683e8464a12f1954099865ca12b142425d87aca1271c6c38a825d042110f621e855aa123057c0898656a11f01d42a9508d89e212aa845c57b0a9d415e82b8164a113166c4a750878e6a1eb2842c50b150d420e34d869f0dbe10c2840cce9055541fe294852b0c293e2602b8f88a0fb30ac48c501585fa405283dc0b305b9267e2cd899ea0f30e9c7dbc3671f6d41de2748524a0eb163c81950739d36018c698505ba0b616ea838c7430d3141be43a8080a0db24ac34d506b8bb201f429d50698a66419e14e87cc9f37195c32a812f02c614247cd506586ce3c9a831c50b1bb6043c32d50618a0e1c943d64ca1834a328282fc01708cd41760a48072a0b705242e0505982c6415e42f8898a0ab196c25a86569f4b07043614a03802600347d28a02978706bc5e150538d92335a6afcfe117490dbe1b78d5ea0a305fc811504f803211a2826c4ff088211a2825c73b11e54126045812aa08f12fc290504586d605841f750439442013277bc5d71ded41062948550826b04d4079503f826e04c4066503d827618245d249538bc621044a94c2998520aaa7e7c5db1f9d40ee27f865aa07315e42c98a6a818b001c00280c5019540de3e486bca06b10b43505033885a152a7e2c2a91f8a40c60bf8bc6a05f04c432b502d82c63ab2815c4e10ab5408e4329023174940a65d28fe10a72106c41c50278d9e335a812c865174a3f8469c80792047216420b8838a043)) (q (ReplayFast.packedGroup 6 0x35ec70287c50e3e24c2702cd7914a235f63bf8e049af71ad42bf8a41149a35f44984d499af2294433e86790d9a35245264d798cfa17ec3e380331af228846bd9295201610cc7088a351c8702342a94e119af64a5452b872f201639ca6cdc7db0d6935ee35a8583146215e451a92a71af535e633e86b500ba016401882a11c86351c33c8e11034635e4342818d143a1f7c6cd4e119472292472182a10cfa1ad44fb804f006227440d1900b1462111452b872f1b1e398c65a86811be228d40c78187082a28742c5883d2482290442e81a50bba0dfc3568e111001364e01882a10cfa068c35a80430e3e37c450e9241038e1f6c6c9500b8cfa1ad42c791fe9c8719f435a85fb0066390c733900b1462160c6a3867923ff1f6c6e3500b806617ec35a867d1c86399c51a8977124210848058a1b0b0e166451c8a410a1611942228e58a01700cc2fd86b50cfa390c7338a35084225dc740cc751ab9399e3e3858f2461390e4bb892118ea25bc60f82a10cfa1ad4018802f1a8e19e452481a31c8628c473385790b26162c51c8a1b1482111428586ad08d2069400b92411439399e01782a11c8628c403a900b1469390e2cd858f012d1ad694a80330f8e17ec35a8a350a9647fc2198a451d0229442a780750822017c02c8043008201145248087011a286c821928514b64a1c73389cd1cf225fc3428ce5031a390a942c819145a295c17e872f06ee1a044bc88db0555390e21d8e42a3ff3a0452887c70bf61ad451a854f00be016c0218041008a00cc33a867720ea292422c8a4d095628c43ae806300c217042b78a3d1472393c2ff860125091ad635a8e8114a11ad69518a4525521ad4739cd7b1461396694a8a489af724c47398a4092634a6452b46b5a55200cc29a92a3086e29142fd87c900be0164018845f092a1f743758a1d0d6a296c40c8817145a295c52085d71cb223dc4cc8e7d0a12067c4988bed1386200490a8d7a9263287452287c913ee013c4e886830d0237c40c0841b144220f490589b912620dec04291ff143539663e4897119321a0c6f8880102fa35ea35ad2870d6a2fec4e78e668d6b017c02c8495091a1ad421d8e589ccf399c3f68a4d0fe24a9451452878f8e017c02d8043008201142ff92870ce628e4520856d0c0a28f4955c0690b794aa69518a45254f1cbc52b52a58f921f1c0218041008a20243f7839f147a041473485c0a54719dc6a352a1820a170294fc1c703f14a7633b8da49af735ec510529b8a1610843d691010d014a662eb8d34a52f25c44a152958cf2351a949c06d17e54a463f48a3ca51f173c51a528ba5160b9402d80590086010402285d71a7201d407280990aba475403680690bfe4a362de8a3ca517016c02c9288834f09a40d381d08ed70edc3b58808a51303b403080eaa50f017c02d85ff0c164a163398a40a50730ac69e52818126153a93fc3bd24fa04645d7527d861e0afa92ac6cb24a949ee0c68d331321405e4d38bbd059e027c1658137135e2fec45d86a9088a3bf488b88650302214480b4807900e187a39ec7e71932318c2eb853900fa1cf4400527985be324c16e527385820af40929272a4ef0a5c15e9275871a0e3c01d5273847600ea938c843132949be1ea8797102549b6195832d004149ae2cf8021091d312e13987d318961eba932c52924c949a6299863924cf04042de52658af2152a931c7e515ad498626881290075497e14b9120a4bb1b4492dc1bd0d79363e39c8d8ea4b3233413a5257960e2bbc74f8ad4a4ab1b443ac400b80160024343498f9992326417f8377242a1f9c64191d91fee1cf61128bc5097600b44c7873ca4a71f4c6018d76a25f14ac8978d30a4a301f49258cf10a75493e17382caa49b14242ea9216a497057c2ec8656a233125488c8490a493491416582cd035e027c539524794fe2ac454f8ab51546249c550524597ce2ce2921c4811a51490602e805903f21f840fa523f84e2219a8fdc18f23f5244e20887d51362211466189a7185626bc5fd88bb135225c42ab8161017a14d432587cf13ee013c021804113a201142a9854b00ea168c06480cf08be027491f8a3d0c02156c7568dc3247612e42e68425121624444898857089a484400e523f8822152c2a987d500ea155c3e780bd0c96168c22f89a7185626a4664853513ee274491c85ff1b8612e491d8425121620d4904923d811a288291dc40b0ab548e68538d30a46f0d941fa502180f605848fb80cf2042214c00e5235825204741af510b85d2442a919c4cf086548c62198552a45f25c4340522d9fd62162915c59101c948a626084a8a44f08cc14852258616453a911c22b042105c60918170a4430bb4641521f8cf21b0a90ec2bf05860cac0cf521b8c16351290cc61b0762202290bc60b0ca948561bb8800978b108c20d8bc4a423483490590072421484e2af84df0ab9482e34188f3241548467e98ba5039a08845e55007835a401c354520f813a157409980c8a41b062c905c181178d30061828c00a413061c1565207862e0b82902c09f0191480e64f853ca40319e43c9915aa3ff09cc6d88e7d1292136c28651fd92e235028fdc37d190547e63688cdc98ef063463b51f786e6063c15851f5888a47ce300855aa3e302e48f7c6390ad947b622c8572a3d7026417151e986ee320a4f3c9e70775479e04e86170ab9) (ReplayFast.packedGroup 6 0x1a0a017c5d314361d5c02d805f006219cc52087c70a9e28d42eb85fb14a61f5469c89a900f6318c64c8a210a72315c528929d006228d4208805f00b22914210802f146219ec36784948ba7016c01887c70a9e28d402c80ed01ca0b943ab805b00be00c43398a410bf6294c0558a391c724a2a02ec87500fd013e33a8a490cee29342168a31088a3ccc3538a510eb61f82018d29d0bf6294c0218041006201145228d470cf229243e889a91932174c1728a252086068c02e8d49146a21ac02749d186e20aaa027c5fb14a61f444d491fb1992318c6a5807b009d21ae2ef87391451013e2fd8a530fa226a46318cc923f6352c03e89af117627dc02789d11ab2108420d8bc510d6406450e4d5992e217ec52991d90d01352e4fb804f13a2482429d853d0bc2177c8984d49808a010c0208a25208600c40d1805d0eae1f1c2a980631a624a4202eca450bf6294c6a3867914921f444d78bfb135225c402f805d00b200cc20884330d021a14240871f0e5e06345288a1d1ab21f12512ca450bf6294c6a387d11352318c4b887c700be01740198a25005e154c20884330d02120438f872f14a21f143bf8e08805f29142fd8a530cf229243e889a918c628942e987570f92010c0208031005e01140198a35086e352c0cf82c30fd228f46a483ff0731352e2fd8a530fa226a46318a250eae1f240218041006200bc022832310d605f41618399252235263e38bf090d717ec52987d1135e2fec4d4897100be017402c8cb51b463074528871f1a91174e52285fb14a619e452487d1135e2fec4d48c6312e21f243e3805f00ba01642e9886b144a0b040be8cb51b461a14528871f0822154c51a8c1d1a9328c4374848f1bf61f12512c7570f8e010c020804500ea018c04685bd146a46c451e486b8eae1f243e38043008201144df89b9146a01d403191b12519174e52285fb14a619e452487d1135e2fec45d89a9199225c44d986f90eae1f243e38043008200c402290430346174c39787390e7629446a48a1d038a0c0c79b818d0d0a401c20888c110d6102c20d86ad146a06bc2a98a2500c20b7a435c9d1009e21744fb886b035220f2460c37f190521ae4fb804f13a2217442c883d1182081c4354d4994921f1c02e8059008601140ff81f50dd206940e38a3108b21ab42228a39016e15ca2e9c5fb14a619e452487d1135e2fec4d48c9912e21d5c3e389f700ba01640278043008227440228a291b461a046f8818f030e104425c8a1d03ea0694356840b106a21642f085d3146a48e451e47578eae38223f0c05f00ba00cc21986890d1a1f123abc5fb14a600c401987e10e3e352c6cd8d49146236943ab87071af2206c6e38d8312d228a26e3c7c700be0164020804500661174322848d0b8210dc6bec0630a9d35e63f080330062352c6cd8d49146236943ab85fb14a6291438f85ff0fa226a44d38971193230ac3408a290822360c6be8a39146a48ec2c48d791481369602f80590db61a3424784950ac63d926cdc03100661d5433b87589a9700c401986790cea1d5a6a4c81b253a17ec5298a410fa226a464c845f0fc21c7c3e38031006629143ab8433253228a451a8d830a96154c52dc0870b451f863f08a5b149219e46d24a5b8bf6294c2ff8043008201143e889a718561fa469e8d4b1479244e1bb82aa8fc3296c6a48a510fc217ec52987c7008601040228a310db61ba45228a1d1b36360c6be8a39146a152c2a985910b12286c52087d1061a26a44b8808d103a410c516818d12261a126cdc5fb14a6296c6a48a510fc228c43678a490dd2287436d8a450bfe1f1c40d8a411b3628d42a585911436370c40e8a2c9b3717ec52985ff009e010c02089d1008a1f444d489af134e26c44b88c6317f630ac422904b0caa195c3f48a3d0c6e28e429d9167186a042c6c9d0b50a1d35ee497850e9a9317ec52987c71a92152c51a8d7b1afb010c02080450bae173c5208627147935262ff85fb14a635245188d7d1b0628e43e889a7185634f472c4d838086010402286370c5a28f42e58a409afb17ec5298d7b92d2315e3f38a4d0cee315c5144d499a924a745224d498bf6294c6a48a390bfe010c02080450e5e1f444d489a712e232646158d470d0248ec5148d791482189c2c4928f147935e625c845f0bf6294c3e3804f008601044e880450bae177451a84250aa6164404689111436410c016830523f528a63e487c70086010402288010fd21fac1b28a3d1452041473585c09a93010c02080450c6e4a4252dc4110bf6294c3e38033253a291421b843314b629443f086e9090228742a787d1135225c4342818d2479296e2fd8a53082224c63978d3e8fc3017c02e880b0f891ad64268fc08bf717ec9518a448bf71ad42fd87c90086010402280330cfa35e45288d49149224c42bc858f1cce28e451880751a8e11140468061208635ec52d87e10dce287493c818d184628926bdc0450086010449880330bf61ad433e8e671a8e023482180631a9229242c78a310af228e4222858b14821f1c3838d930b8225bc51e8c2b23e5296e02f805d1afa1f12498cd491af2294433e86b5146a24c451885830dca371a498cd9b1a9229246bc8a51126228e46a384451af61d6c3bf8e4d14b6182c4108a409af7017c02e87c50e3e208469a8d8314ad24c66bc8a510d6a017c02e857f1482)))) (q (q (q (ReplayFast.packedGroup 6 0xf541ad825d10253c1e0a78f06a6e3110c27f846891d70ba40d7818d0d0a25bc4bc8c1f177a22fc46d86a90d5a0b2c1679007039a0aa415684e1026e087c1f2811110ca23aa9b7c26103854db621b803903454dae01785f10be600ea662c273215e29ec19683ed06ca295450a89f3035e4dac5778297057a05f466281cca6d7358c1f6810d05960da44718e3717f61ab435484e10ece3e245d287b30e622f2a6ecc8091bb21aa29b4c5ed0b814d9e1d68808a6cb14cc9b1d35d26c32e2c9afc7e916a54d763f2935b8fde2d429accb8326af1f945c25355a69e1c629a9c3a126a30bcc667534f84b608429a6c127057d4d2e017842d20661a6434e8f4309a208e401d5349930622843058d3ca68f11147998e4b0ac141763e487c7029a41729a2c4ef09514d0e01784a5007617ac07b85bca68302dc171533f8f36204a99ec6c50d794cee07e8360a673113c2b55337810e4cd605580e6a6670be454f53318a061eb2995d32b15414cbe42e88a705964cb60d781b303214cae3f58ab8a6530de413883ec98f726cc42689a919320dec63d88008a0f141c20f8464a64f21648af8864a64b1f9c5595323829601ca990c3351e254c7e31e9042a63b08a4146531b95721f9455d53198afe15aa98bc1c10d794c563f28ab8a6271084988c4451d214c3e40a8ab4a61b130c255530b8fd22aaa984c2e71b114c1e5758ae515062b9c5138abd13fe442a982cae5031a2a0a7a3cf471501491e5518aa106d6491a981c14b07b94c0601a85fca5ff1fac55052fd8fd64bee575872f15c94be63f58aa1242a2b6297bc7eb15b14bd65518a9f14be2a84979c2f107424112719c4211c654b0655892c116ad4bc677b8b230b9e2d12977c17d034a099c0fb52ed8c1a3f4a975d2e90b8616ec08e84c90bf94ba627384bf0a494b9e1cb85c30b76047426685fca5cb1fdc57752e38ab62d02970c1bb05b5476e03d82fd23b54b7e092839ca5bb0c7c0e252db879a0f5c583836715dd4b6622284210a1641f683e8d3ca5af0b9c04f807b02c22fac6bf80c8a2ef45dc5f552d58922124c2638436a5a7405453d52d18e3e1c547a552cf84aa07f2966c14b181d4b2e0be8cb4a5932cdc57b8b3d15160ddc39782fb1d314b1e00f81fea58b098402652c3817215b2960ca731b4a2bfa39ec2a70e79442e397910aa03f0c0480f4dc18612370280ec6c720394afe1758beaa57b1cb48924f3f853a3cfa2fbc02f023200ea2fac5f5006e17da39ec0070e793e6e7d18f9aa41b00249064bc580122f1288ec2ef2239445e00991169fa700447e952bb8606454a8a1c2eb228541660299058a03b414c80e4e8985f63a227b9c4f91ee549763c4925ca43f1e3c90f43c5862e0f1287ac29b21e94ae612c8210a56f13bc22c468d8d1a48ca95ac41109154ace24884e909294ac63f58adca55f205458c4d1d9a3a0136017804ca55b021c0394cd3805e334a954c5d718f14a9e5c58ec116814a9606492a3911624fa94ec32121114a560e381fca52310b42a94c7998f214e21dac3b505954a3e03a82be990f221445c80cd190e073a946c37725170b9c1545287875a06bc927528588862e926b8c1591ae14a0e29487cca3d30bfc8f452418a161d747078f32a47f0a6c1e982daa47b4a0c4d34e77852a02c418982de9abf1d9c6af4a578f4620ca017ca571cee00ba918c07b05d60aaa4aec36b12b9480e049917586520b026b0c1991ac1371e1d6924e808b088c10f81cc808745d44c240418d8e1f8a017c02f008601040228dc6a2f345e41c251ff8b22153a2a0c42102fa15048c5c075058931262978c48a263318c29c5113865216440498f129b8f1f343f48dc6a1df0a5c3e650b590ca40ae2249112a0330fbc1fa824304ed402e1f783f51796090c46582769e6f0c2c739c0791a7139ae3b382749ccf35b43414e5982ee1a0a724d2710ef534ae1e48d2a9a331e1468c4e1b9c36154a71fc017060e0584139850b0cb625944b388b9123a38dc0e98ff10cfe365270ec593216138562118e309c23088411383f49c1312f425b865c9c0b063402d4dfba4061f426e3c5331479369617e918a9b370a548774d8386121f4a6bcc73310b1356617781af0d52352e4c288e722b1352629887cc9a8f15ec2b64d0988664992657c1c703e931ee08783ee98af04146984c0382762ea25f8c5df083a14e25cec3210fc5294e135923e94a31cdc13887ae949b07141704a4987a632ba522c44518f62462520c099194d28e6421895f0c3d28d603d82b09463027430d855c945b0c5c7584a2989c640aa437c53317e1201e437880693ab005c18389d4944b10446844a2182fa073a50ec3771801286e26c84e30f5927de108871c926f1b2c5ce486b84e60fd23f0cbbd17d500be0178a568eaf018416043f18f4e0fc22fdc22107d9017e17181e305b9016e3e88c030d09013e1cf8f268067194c1fa402f9c7e00ba018c10506c100be2fd8a531a2a00cc3e3803100b628d42a58757009e10cc5228411005e010c02080450d0a1a04397872914a2293433c8061011a15b48218e49031a3852027c7c70a9617ec52980450cea40cc22c8dbb0fa228e44d78bfb009d016e3ab805b00be00c43398a410bae00bc03a85fb14a6174e49b853a805f17ec52987c90ba6286c01782e5060a0c2c5108a2d057e0e1c70e40598e52) (ReplayFast.packedGroup 6 0x18eca76c5330b753d765b68b31163a2e2c7ae929916c153ae01b803907313a661bb8e98a68f2c6c5be8b7516822e0c53d8ad5013e4d1a2b1c56308ad53a60a781471a61539e1398afca4a70bb49294f4b9e962dac5be8721170553969e087d2a9c75254a4354e1953a360c58454df9ea653763f88aeea9b729745e18a60a9b32bb456e8c0114c5535e131825b0e2d535654e8b8915760c0c54e8b7717122f0c56b54d3829e051c2df54d19ea6533e8528aeea99b2d0c5bb8ce31639532e240854e9aef2dac5c18d7716f9532679994c792f63a9aa62cab115522acc7998aa497032e045b88b19167a343e2228d0ea9873db457787f516f9530657687f516f552fe5ab8ae715fe2ac48328a72a97b2bac5818ab516b6405453b54bb970e2e0c5be8a9b15aa2dd43ae916ca9730f2441954b78a5e15aaa4dd49b168552d624084710ad552ce69e8b3aa917522c59254b18d0a3d6c559818d152952be7c987d2a95b1f94a4254ab864a4482a54cf950fb138167028abaa94f1f945ba54a3a9462e2aa52c05b16d538165c48a9d1c0a2db2a51cb89153a2db47ae92bb1575528619582bc91d72dac50a8a5516ea2a6c56a88eb1571527e5c58b410c162d7a885ca59142e2a745b68b771576442c56b549d970a2cf43058b5aa9372d8458e8b3116ee175c7154f6b9ed629d2a4ccb71088a2c62a4bc7ed16c952563f294938fce2dfaa48cb6123a62cc2a47ca9716ce2e0495d8ab4a91b2dec3f68b88a917175c5aa54898fca2db2a43cb8b290b1fb45be54839db22cc2a40c84d12f151fe9928ab8a8fb0bfc5e1547b8fce2deaa3cc7e70d022d92a3ad475156d51de5c18b0716fa2dac17f9252a8eb2a7c55a8ab3155e2e34929547396f651c63f38b86a8df03f40928360a8db2ea4165546b820a32927bac03b094a3dd299dd275267551a60a5814506c5519e2f78e9aa8cb2dd42e78b48a8c703b47958024a8c3063417d81cea8bf1b6c676545d83320c8c16250dd8f8e19d42b790dd0ad9055e0ab865702720332a2dc1ad0ee21aa2a2cc72f1b45405e14586d103f930ce0d789af17f61aa427089a7177a405c16782cb1dfa112c09b8c32a8af14ac8978f2d0b8151562a9945380ea30a2a28c03b27aa4f62a27c589285551363c78812a8971f2416054498cea1aec36186cb0385511e29880b50ae5511633c878f19ad289671b891f0f5a289423254438a5a15ec9405441832a0b128cec15f02c24672a1fc8c904e9231e46389a6a87b23c41dd543b82164162a1cc093208150de33a86cb0d793f261848fc8a7e3114c9f8543584be070aa19c65f2863190431f804ca76719d49d9542f81520cfaa16c3db0c66204aa15c6750d924d2aa14cdf70e42440aa13ca9b284b29ec5c18f5916bd423e2e2908ea847190431f829d009a07049a054218b8e350a99cc5772671507e0dd82e2a83b06ec170541b863a504aa0cc6d72745505e33485baa82b0f6c05982e2a7471e649d1541387b602b417051a18f0a4682876c07b15b243b4583541181724faa8f2c3db23c9503e1bb83eea81b0c7401280e4926f19d449b540b877a0d72a04c0b7280f14c42b9540589da12323c4c7930f2201323c3c7870f120132a01c8a710b9500614a83111d614ffe0e0900d0ae54ff6428801c852307f40fd823105214fee3ca8812a7f30a5418892e0a7ef00ec217854aa7eb2c6c9f9c7e7162d4fc636b86c0a7df16349b5854ea7db07041ec82daa7d71e643cd804ca7d304a42a953e7804a167407453e5804a03aa9f1c44f0ae119be01280e901c619bc2ce53438c524d0a9f0c78327bf0a0c3e253dd97b6027c6ef91430bae17642ea91db031e0e0a9edc2ed0fad42fe8b390be9b6b36d43e853d9811e0afa9ebc7c10f7608f29eac393072200ea9e9c5c71a714f3e9e785bca7a314ac69893cf8b7603f49e6c4a500754f2e3e3871d129a4ae2666c3ed199a0aa29e4c321063e00829e3c5791b754f16375858f063e1f8a9e1c311052a49ca9e0d3c114ca0bcc53053c186160be455f53bf87b24cfa9decd631f114eee13990ae9f631af47d886bea773054c1f753b78d861af43648456a76b0e2c1c4803aa7671b2468e4df58fd22cca2fdc2bd1bea0b0a113c2270bf5469e11191a6a7630d5c9a753af8f021e0c02653ad8b4e3cf29d5c08723fd49865ae85c7169d00be0179260a4db00bc9365273805e49ca93bc02f24ed49ae017926a8c5f00bc3175123805e448a654c02f19514036017900c9eef00bc7bb4f75805e3dd23a9c02f0ea53ae60178eb89e0b00bc7824c17805e305a010c02f0041008e0178022981f00bc607403b805e00ea5ecc02f17b14ea615482ad0d0a044425d885ca74f063c341822705514e9636787872747114436053a196a21fbc5c5539f805e17bc2f6803aa73b024c090812322421f2c2a74c1b8126306a9cdc23703454e6605b8c88a72f0c747e3539584720b0a5efc02f17bd4e4e7448bcaa72300bc0cc91090d3a133c939538f8ad23da29c6cc1f1b094e2e13981d1117223e44ae5275805e49d260dc02f22420b0460d9389846e4e1e0948398a70b08ec11c82c4a70714ec32b810b017e058c03f88731129364e32a90911b254b3601782df0d7e4b3435e53818fce2dba9bfc5ff1bb54df60cc82c0a6f713cc9bcc52f0b8601a4624537780c24dd6298856ca6e7)) (q (ReplayFast.packedGroup 6 0xa5c0ca9590aa9f1ba4aa782972b230afc1b0833d00d248aaac7c3d307ae0f0c1ea839f25b6553ca3ad4752b13013478ac63b0f2a3c52aa7c3410d9e1ba4475833901da553c106877f28ef55d438c5475a8ea2e4ca398f4b28ee1f4c917c7e7135248bc5b2434985260d243e6556f841a1dfc38b554fa9b651ec3e889a912e252c45658b6317862a42aa5c637296d4b6e14b954a9023534c0f98d271a521a2436486db10224b6aa5dd4d7041a1c5c38d84a70f414b6e69384110a664b6ca6b92432976129c38d83570b8552eea6b87a12a9e1c5aa41c14b00994b6e2e2948d1c62520a924cacf0e462b42408d4d31a4e34a436d86e30d921a5434481f3099a0f541e18293249220442f5803b041a0d2438d85b313bd2046408853307ae0f542fe80fd2b2149261e985c5082252ecab7947a86930d4c1a4823ca48716bc38a84f90f4110e62a1924283e75344a6184390d12535c34a94d3099a2044ac481f30db21b1c37086df2106009429585e70a92150c3e6829d1c4e49241e6956ca4930e7c1ee9303028203948c092490fd64b6caa2524995c62af45758a8315b2298c17492492ad333049dd5181a48e2ae2408c5af10221c520f9d4c308721a24a6985c5082207cc2f38d292486121436486e30a660e7c71390672302052c0a083cd067203aca6d9567229252f63f59576a303535cab441f3a9a6530cac484390d12535ca5e852b085a15242a1958f20ce4604ac981f3079a1f34ab6c06f2b2107ce1cf83dd260655b40a080e503e6039aac9d4c308721a24a6b839f0dea009440e956d06724c0c07451818d123c64365878f2a024602ac7d4bd0a5610e43448e26a97b530c21c868929a634a492184850d921b8c36d958f0a66535c26685c520ce52f41e685fd023a56462e19575894e0132a5ec39f08220ce41ee9303028203aca6d956111f252f456e8a8916562bd47db8aa6a97b536cab088f9297a38bca578aed2aea2a62ac7ce270b66203438a558d85ee2f0aac4c4390d12534c29787cd2b12150cac5c06b0ad95626694924308e252daac3cae31bb62b6aac2c5eb007545265768ab706e22cb454c8a79156e01ec1809148ab0738c45975581824e04a4161557f8622542aabec5e710595316a628ab4aaf72df458d8b4116ea3ccc5c1545da7aa5172abcc06f0b8555de7188adcaaeb2c147db8ab6aadf1f4471889af16522cac5938a8915862feca795569903e0f72a82c3132a1510e6a6194d3087216bca9894d1029e18ec0264439887253427a3c2952a0910e6a6994c32aae349c23f84cd219210e4ab483cd07963d1aab4d5692ade1bac36987dd137e55c6ab88aef160e2ae4ab9c3672a8955c692387eb260d55be2f38832aadb55b45778b5f160e2e1c55c8a7b06ce4892ab6c7eb15c62b645318aed15420ddc912556b86e20dac551556987b60f647a3cf470f2a01327a3cf15009910e6a6994c32aae11fc24284810872133486484110efe10dc2f38549273e3c5440e88150d9e1ba41cf955f2ad20f74981814101ca0cf44df94db1e8e559aa6dcf951e9a2c127a3d56111f252fcab195650fa6016ca6d89a9134e54246648bbd1e8e2fac92255698dd21b3c1cf825b29f626fc17295670fd62af45738aed17862a0aab3cad516ea2e1c5e18a9aaacb1fac57655638fd62b92ab0c8e1197a1f4c54c8b7317ce2b4aaafc3db2abb0f640265557899a10ca21cd4c329a610e40a785af0c6a54c402644398a5e534c26690c9087212042b544398a5e133421c90a90a86555aaadd3d5057d55661fc82beaaaf15c4aa6c0690b8555165778ad5160e2dd45c18927153554ae5978e31170d534ea9595450d12535ca69954d029e54baaa7c35313bd552e93a82c2aa8b552ca7494d32a9a54bca6983412a56104413183bf07aa096c1e794d7240255143e48105094a42a41b092752a9e1b94375955591d6554e3f29551a2162e12aa7c82b0dd223ac3f28e04aa9b21bca69554ba9a60e5ca9655498dca1b4c3d055458e2a1c643e383570b81534ea9594d30d12535caa2814f1ee60132aa3c14f00995516a9594d30d12535caa1d53f1e3f14cc78f804caa7f051c29985bcaa6b547ca998430a9a754fca9594d329d214acaa0804d225e13e403194cb215254d421955418a5616ec2de90a900c6532aa9fd52b29a614aca9890a90902153c0318d31101e5342a9ecc29157554ee5c495398fca2e1aa9bce79197a1a143e98acb05f229c2a69c39729a654c402685330b7613e421b953580724d52a99c039212554c61318f8f26a954aea61952b29c554be02684f12a5b14cc950552b87aa2f7c437552995da1fac5c35527853237e282fcb17152a2dbc59d905f14e954960348572aa471fac5c55521a9262e2aa8fc4c10861547605b856caa372bb43f88b88a48b2b149228a8aaa334f541615517811a022c1ca823d00754b4e9698ab8a0bf111482f4757852a1d5c16f5515818a274aa13d4271635544e56f8db314c554468528af0aa1f2ae41b38c00aa1b012c1ee550b852a0b02a84d3051541541e56b82ed1575541618789b8aa0718d4026550188e2115aa7fc7eb15d51db65be876d16e953f619482bea9f71f04374881d03420e5411e54f9834208f2a7bcb17296752cc5b754f58daa4602a79c1af179153c67fb8fd897272e4c56982e716092e4e5c68b92a9df) (ReplayFast.packedGroup 6 0x1f3403785bcaa672cd42eb8b1eaa371a2436d9534a96b18dc2dd94b52a3d5366a6c8aa0aa27016c34087332807500c0c854fb9bf6044c71854e7a9ce2a429b6cad71b6629f28a7d513157911fe6d98a64880b530c20287c70a5654ca238c5d716ad1016a7d840508fe54ec20884710fa1436638a825d0e351a1e176830514c111feaaa86270b7655041cb4405a9f610144144471935225c4a6f9594880b530c343951b29f61bb42408471080a18f423f8f15090a07cc9b69529229e1f2486c939f2b9e013286cd4fb29861a1ca8d86ed09021014238847f1e2a07cc242936d2a5210a431e854f19fe43628a7d4fb29861a1ca8d86ed03e61204242840508e211fc78a936d0c7a453cae9d39f0b5e0134a45c7971f1d453ea7d94c30d0e546c376848108e211fc78a84050c7a07cc242936d0852453c2a790d980ea022c01d8d1303e625c4664804d0f2e09ec10595cf04ca076c0dd823d06ca574caea90d915aa522c55c55d59596522c55750d98e5e4362ae9cad1156a522e17682aaa29f33fc2e28549229e4e7a9b6c63d0822349c21b839700721704ad7806900de01343cb871925720944ae488332a521f444d48c6329164db40fa832f2ba654de5978ab91aba29eaa45c323057e0b04074836502fa016ca52953729162704ae84405a9f61014414514f832a55fc8a755cba45603a41978172880b53eca6186872a361bb4973847f08e212140f984112b9610149cf55d38fa226a44b889aaa29f065416182c12a320d94172832929ca26a464c95d115de2c1c5af8ad514f60e848a755d1a5fa20024d5d4ff0fd626ac57255cf8f2e082c38b44059e2a204c3cb84052adb1c342e1810100991016419828510261e5ca9487cd2ada0a74035806f038e054420281f502fa529402d9562ab9b1fac57355cbaa824b9aa8dc6d71e3219e4ae590a90866568438a93690f2605240264687a98653ec0f984110dee1bbc23895cb0d0e3136626944c8d0f1bbc33c8f410d0d313633c8f190c7a202c90f871704b20132343d4cf214a546c5728a832a122a8497d868706063132ae5c6792a6710dc1cb9532ab9301340dd95b4ab8f1e6c0de86c2ab8b065415e55c389e63cb2ae0c22d058556fe2ae809f15a956f656c83ad157953eea6194fb0f8e14ac1cb8f54a9f753eca6855bb853201caa17c2e3285e0b6aadbc08b007556be03185c0a9f7530ca7d84cd219210cc23f8f150efe349c9cf95af03e64722ad9c77f239256be31e85af1f1e0132a7dc81d2b5e1204a6194fb0f923d541cb95a980ca153aa7dc1f3298647242ff95af0dd256a4adb848110365524238954b090a1f34ad9912b2b760ce494495bd0852153c01d806329f61c4c2e055bd882256f48a4cb5d165a175c8a455bda9b61f544d489b113663324661884d2a2a420c3f590f3144e2b9456f8abd14c64f7456e55bb99fe10dc1cb803929d617040cf95b980c60b0aadbc29d03e6530c8e4863d0efe56bc2408bb10f9a56ccadb84290a9e00ec03185c1011a1c4ca7d55b7872e013438c85c104b256d603482e2ab6700dc21b95b18116153aad7d4c32b5256842ff86372a5256b63e889a7185656ac3f58adb15be34f457355ab96822dd469e8b1aab531b3c33c90a91ea9569e223855aab4b07041714b8d971a2e4c54f4f7d95963df434055a38aea331aad0d0a9086613342dd559b95de0e9c5835599831a2ae2aaac5e71a4d55265778b8715362b5458382f70742559aa69cb1b16ea2e1c5a0844527823142a3cc3a115f94bd64708cbd295e0b2c5695083a5ea2ab2408c5ff0b850d2631284fa83e720440f994d3099a5664a3c95490d121a5436386e1210614ac9cf834929755526a3c94d3099a2044acc81f3068210448648437086614ac9cf847f0dd61b4c106959b29761f24aa484a70b6a0d8493a95552b3f0f441e7804caa931c64131954909f23402acdc3d507ae5622a3cd4d3099a20440f994790d121a54841852b1bd50d261ea83c3069151e6a6984cd102256640f983410b8a104421b84330a561bac3698f4b2b36538c1e983c311d651e499287e7242a2c02a3cc9c11cf251e2acec7e716c9566e14b88feab331b643728432ab2f096c12a823cab272e0ca46c7e716f1417e56582ed155d2046a6984cd1022179c82f948d2b2620a2acacb6d170a26ac5c555938dba1ba4219548d902214ac0f9948d0d1237aaa46c1f31022417ca46852b0dde538cac8c6791bd555be33c94e2a91b534c408905f273e07cca4686952ade0e24144823d041a538aac7cb6f152a2f0c567548da9a6204482f939f0a9207cc266841108661b3cab783bd07120a24a46829725b608ac018548d868223aca469497841a53e2a46d48d294652bca4b89a912e252c2ab7d4d320be55f4408554f8f9201caa3ac04d275e129c38c505fa9a620442f381f3078651d482f86dd1065417e40894750d2a1a240f983c307aa534c9cf852b0692534c40881f328ea1a249cf956f03e60f4ca69843910220f5ca3a8689085a00942f383c30bde05cc2a484cd0d2a4b6c19c80ed2a9e51cc36281f307a60e7c20894af135e269c48f8bbd20be1f9cac5cb4115722b5495f8a7aaa9f14ac31b958b250551d6a6988110bce07cc1e185ef07ae05cc1e983d5273e152421c84cd073e10448648433090a11fcac782370456553ca3a822b046e))) (q (q (ReplayFast.packedGroup 6 0x2a6c95d8ab89a0f341c4f052a5813e4a92b16cea1165558ae5bc8b0110d62a52b14c58b011a431ab13d0a92a59589614b83872955588e4458978ac433d2cb0e868117da25c44e189992c422a6c5ba8b8316fa2c1c3ae8db0ac431f9c4008bcd2c3f175c594561dab3a2daab0dc1030c5216fab0cc0751bf5585e3bf8f748f431c5486c87a0ac2b041470546478096191a983c52b1c1b56bc2a74c4596ea2e0c54d8b0715aa1d8c6ac4ba383820b6a5c0c06124f110e653f8ddd153d072e0e594d0886b2c045678b6f124e2a52202d0d9239e38320e5c1cb080a1b1c36990a9086610d4266852b174510160e58b810872311440c840498bf4c1c5504c458a5642a421984cd174756bc3ed854e880b10e40e58b81102a101420886eb1746317c5774ba383961bac5c08439102a101462285c50fd62b94a848aeb25f62a8456c8cb5174648527a4cb6315262bfc4c88ab0988b1bac2408815080a14ac2a780750fd62b94541950915d62a8456c8cb506ee0bec62244058a563d2485484330de21334a75832b080a56bc15f55eb95aa16ccae1c3a105de238447c8cc4ab5314ac67f4f498dd63d22ab9ca9115fa091c565513b852a0c544dc4f498fba26fa21cc1cb1032072c5c0852b0d121f3436f86e10db21a540f9881708223d041ca913b08724e7c86d95732b522b6c5778ae315ce2bac56f84450a16119448c8c1f29863d2486c875b1ee156a63f58ab9053a3bb2ab9c5af1026570c3cb8711052608f289dc1cb170214ac34487cd0fb614acad44b8183961044ab98d27086e10d41cb86e50dd620645c095eb22762b94a848e8515b944eeaf987eb16d62a6c89d8ab89703205cb0095eb17022c945978b2b15122bd4553872f24f52e065c085d718bf2dac54d8b071572063462f8990abd753ac20280392a661f1cad7921c98cb2b6c5778ae315ce2b745758c6515bd579e49d891f0fd6560aabbc471164d55ce0e586df0d1234a4a8f84052a6714cc3e6545daa662d02776d573160d3a865c185d716b511c62388b7497031fac5af44058f9601bc2e041cba9a254a40f98b810872072c20286890d9234a475086c50a56179c2a486cb0b8a1f444d789b1123e21147b6802508222a6c5c18b5f1636376c28585ff1fe21974409933f14f6054c3cc95c3009a3bb40724ea1a89a1e3c1cd41cba9a2072ca9445b3835e3a820e5c1f3170210e42029577085a436c9cf85490a561a5434484110b661b7440e81cb20ce55220e5c7d1135e2fec48f9615213e1fac56d8a8315ce2a8456c8adf088a47a40e58466a13f0a6416145b383e62e0421c84050b6655dc21690db0a921334208909f0de9436eaa590db1d95427e2e2883328ba1f444d489af1932247c5fd958329fe427c7bb95e706e257aa84fcf4910021e943f58adb15ce427c56f5615845a3d243ad87171ed9560e5ba8b4117062d7c71a8b1aaaef1044a9485c52aee1facac145b39702101434a868903e6179c69486e30db616cca945579815a01322d9c4cd0bd600ec20885b30bce189c40f94c30b8a573c149823d232e584cabc94bd2a9155e6409942f0e221f2cabc56138a66389ab08c7eb15062b9c8b68abc8b6713342f5803b045a207c1ca94c30e3616cc713560f8a5e188c2dd560d826e2e92b05cadb074e2bcab04c58d2501043e08783f4ac0f1c8c3d7560586ca01d4161560392422682809d01315e158065778ae30bae2b72affc91f1fe157f63f887e515dd473e25391ceabf709f411e51cd894e4732afccabb05fe2c22afbc29506220af2afacadd2be71fac5974b8197025342af8c4a70c4a16eaaf7caf5160e474c57d55ed8b7a170431d8f2cabd72b6c5718e3515cd57a685d86a9186a06d401f55e7954a2ab471a8ab0abcb008c19d81f4abc72ce46d98a7284431ec411087acabc329a45448fc115e92e062998b80aa032dd497acb412293278c58d50d781ee00ea632c50b088a474c63284649eef1fac56f4b81970218f49334f498fd62b6c5738d0f93c62b7a5c0c4050d124524295842f1702189c69894c3176233ee02680fb189b573c01d4b819eee452429594c31762101421686950d1207cc20887cd1066435c31b880b2a021c5c62686f500ca01347a4854f04a2168c19781f5002a2e0467d8b8716ea2d046878b1a99f755943e889af123e1fac56d8cfb15c530f661e89d6a1af01bc6984f77a9861014344877f229214ac5d8842d0dba0094362869503e610443e691c91d9617fc40e906700ca0a64035804d0a9e0ce411f95cf0b4655240718f7702a6041c86b8aed15322dcc5828ad3156e0bbc0d783a11ab64bd447c50d7a95e3e544d489af134e26c4664891f177a30ac42290d72bae57843f589db13fe2b6c5418ae315422b647e7903b1aca4e4c5d255e195822a0455e8ac913b227f454f843d1f9e55ac7e255df8672038aaeec4451b09575e56f8ac515ee0e849225535958234f456651498a66452431395d7080945262999148aa372c9c58f8d3d161552d65ba8b411d5e2c6a8a4c4050d12530c5d8953508561b8c24284812a3652d420887cd10660a74aeb85ff10161c542dc8065009a0a6403595cf007657748a48b87165e2ae453d95db80f637ea8a4d5dd2bb64522aeec16901c9576ea5789a71856577409581692bb5577609080e52bb71fac8a755d99f4628faaebc6892bab) (ReplayFast.packedGroup 6 0x45944334227936621344d48971044d5be659784232a565bde25e8680adeb0e9c18496f4874f015402881d1035e288c14a83a72deb209c51543a780aa014c1d383f2a4ff4f5414a83bd24fe0d6cb79c20d00755bc63a284a50bd2134a1d3c05500a60e7c1d383f5144e0d94b3e56ef935e2fecb7689a912e233bc45d86f90f4640243f28ab9165e262c86a56ed802600443565009943e0c0c80456eb8f42245ab74c4a509a5245e3f28b6a8353245c0d456a78a561624b534def882237bc0e54ff9979645e47fc8ba4a9e308ac0cf4227844e23ca814c611205106a600081a908961ab29d4c4230e721a0226ec15f0cb9103626e840c8e7f0c0c39f898d10c201f4156498b831a0c0c3e989a912e21a1495d84bb135e2fec45d90071366213466493a90ee6262c1d8822729e1262e181886513164e9c39f53a9831a0c0c3e989a912e21a1420d89af17f6332495d90ab1d1220f49d44059831a0162b73c577296d5b962ba854aadc7026406653c3a78653acafb56e18fd62c1ab6fc08d22f55b766ee8a82a79b2de45ac8fbf0f593bfe14b8efea12719dc38f87370e6a1a7c5e58197020e4f3484956db8b222e6ab6cc29517020b02349c6930e9249ca5cdc52b17355b5e2b984770ad95b4e38f8bf6a09f215482750a7ad7a4e7c85347a18f425b4ca8856d58fd62bc2b5dc52b012a5aeab69c7a129bd5b3e29585e72c115b2654182f715795ade34881caa2a34ed4a0547a18f42538c891874b0e925b2407e882b276a5adc2df96cf0e16129cb3b91512da30efc02656cfa6ca17022dfd3cf0b7e1f2c3858360ad9b2fec5e456c98f761e82a05c29b28155af69cf8d30a96b472436d86370bfe1f2436e96bd2cfe04141b1821304b20b8c04c947329661f9ca5a56bd8c6e17fcb5e56c5ad8a2c6ab5ed47329665af43e8558f8dba5b241cf83d30786563ab65c3d707aa0132ac7d47d28f63e54ac756c9a39218ec40e87c9020a44341ae839d006e04a4b63c4ab2a595b1658585d716215b0e1eb96c1aa5e21baac7c7e72b1d591eb23835cad5f072c34f95332d5d5af63f396bd16ea5afe58d844516815af64d78bfb0fce2dd454d8d8515a954ce14b9532ad5f1b740ce86dd1256592611b94d4ac8f16c48e4554792561c5a738c60d1a79352e0d78d4b1ce1535614f80308f43538c33b94d52d5e47343d094d72a8d1e868e687a10b6e16bc25296472c915abea7194d526ca19dc14f81052d3e21bc2e194bb29ae1294253803b2d5e0132b5dd39f0aa55a6614b81052d3221bab5cc0610aa15adeac28828ad632df46ff8b82ad3f0414437910d06ba170c9cf958502525a3e26185fca9ab072c36e94e32d3e535291ed23d0fa15356b59867723a2456c026810329aa5a3c34f54d5873e0f44a6a569fad3e54e2b47c92b2d1e0672b4fd69f29c61b6cb585451864a5142b58c5ff0cee5ac431c96b58fa2269c61587e52b555a7eb4f9538ad5f052cb57569fa9c65a7cb59c2970a66277ab58d15b23a20132b57c12700e55a7ea7186db0dba072cb4f86770fa21a7c49587170eb65ab64d78bfb0fca54028adc78322b53ba6a6b8ee8ab0b17a4ac2569fa94e1f444d38bbd0db61b740e5852f0cee4744b4f869f1f2605f449587e50e2e2a6c55c8ad50f0606bc910804d05960d94081839f06bd5aae2b980af0b495aa695b8572ad4f179c2a556a5861a29eab51c54b0aa6024c2d156a1852e14ac082886f011a5a642f6819b25b55a7eb499408ad3b44349cf569b82fe06a4431530180724c02b4cc5c3098649d4b4bce0b06c2096c109547d96ea2a6c5c38b0715aa51f455c5695846e0e72b49d2b71a015a46334856aad1f08dc1af564f864e26e2b22d44d298510de58e8b61235a2e120e5d64f099a072cb228436acaf595c0e2568d823a170a7afcf5f2025577e01295dead172a2c59c8ddd158952f6a5e952aad132c8c2858b0aad0f2a240d78ac2ad0b2dec7188b28ad0723549465655832a0b020f9d2db052e08acb2a41cbac9e4e7c0f981cb2ccb0414b325681acee20cab3fc105221959f6082835cacf708340d08289276a08f2b3cd4ff170559de9da835eaceb2b6c5718e2b15cd59ce3f38b00ace338fc53d566f95b62a1c58a8ac10b662bcab36c25d04b21b0ab2bc2592cad59ae072833cacd343ec4e056678b624e7cb32c29f2219407e80f8ab8acc7164c940501f96362cbc54d8b6b16be407c53d56619592175c561561fac3e2d62afdd3b52bf600eab2fc7bf0ce50cfe19f82dcacbb2b0c6b58a68a8f351e4572565b850210240f182648def571c37b5659934e30acad5565784a608f2b2ad27506b557ee10495faaca706ec13254b3962e2ee4a59564f8396593c4375651a692278ab27c1cb2c76072c43781cb2a5a07cc0e585331cd237aab26c5332c6d0d6638d83590f9939a63e485b91cd159263d085b917c9591eb2385b9053e0d8cb24820d029a00ecb25c12500e55926b2385b906c6083ca9756478b820d4438d56458d1214cc6f581caac8718f414f8105232654bab20c77f102558fe69e8b42ac7b16ec2de84c101fa00eab1dcfe52a5958e60a68072ac6f0a7c4ef472980b61a043949598ac6b2dec5b28ab3152a2b3c0c69220ac6713d427c86c2a23b2ddc54e8b1d16862b5c584911d14f9310eac18c432af558c60ed8264ab33566454d562f96d6)) (q (ReplayFast.packedGroup 6 0x5c3e55d95f90fa626a46318cc917d20aa458e818d0dd22a72b47c02917163d4c014886f17162c245c495210fd65a3c5784d11805234445c4568fae1e1e8cb4797112e2b129cb89c5331a015a3e081968f2e1a5af2b47c1030b8a2e2c50b89f514b22cc43e889a9131e2aec14b8e0b029614cc03985c3024e5a3ab88c04d041e5352b87d5852e1b0834a6a56fb8d0a317494556e784b60d72b72cf050f063e3aa9cc67b1bd554be17f9454a22b214cb7d4d1586ce0bfc1f6480580ae014c32e4029a9c654e4a6f880500521ba43f287d1134e30acad58659222a1f9440287d1134e30ac01486e91a2a56acb72886f24d254bc1df882cadcb4e7c106882d07ee5352b5ac4a52dcd445668a88050f4200a4374852b0bce4454b5a85e70a565b9251bc05700a228dc2228468ae1711147c05115839642a488a8f04ae131f9458d570785360ef4b82d3b522f1345668a9538ae07558c5b550298a3a40a268ac6f90f4200a437487a30fca27cc52a8b6b16362cbc68a84211b521f4411289a918c62fa4a7d84bd1fb120164029538a0131d1c8044805900a538ab80c38d032a5bfe14b82bcadcf1efc2694d159a2a5b9a0f6c1272b0207b415f518b82fa462a402c80529bd5bf63f58ae2adf7006423556f18fd62b6ab77c2992b7120163dd8804add72dacb73cb1b1a822cbab56c4a52997049c01d4805900a532c2ff813d041a53541c4882ca99717fc9e8c5e710dd20162ff880527a2532c9e7852f0fca527aa65c5ff2996083c9b296ad0bfa129468056ad824e03f42e184a726470a7cb4f93230099532e2ff96a5299617f2b52c12929a959ee01d9275024e0b12b2fc0fd0b85532e25287190e361e043c194970f8e170aa4bc10300994cee14b933b00754f46980886ea0130e341439008900b17fc01486e90f6a20148b9d58510dd20162ff820d0e2e1c643e3886f256e17fc334856b0fa22014b565009841a065411e4227a49619545e584d7125e089a6f3c5371b25369e081910d2d7919662978105053e5a7c65283630c72083c026461b853e5a7a014c0292a71147e0168bcb1266147a307c77322e5147e5d2850f1b4d0e0e91d8424844f2e9428781590cb100a63d08029122d04f69cf93d080531eec0144115a73e14acb5d8095299500a6a5394e30052147c0e5813d0f421bcc14487a3022a0f8ca6f87f10fca27cc52a8a9b044e2ae4acc830325761f4c4d4897119921a149d382ad055212ec0888382844f5b6cb52860e822b1be43f28bd313e6295454d8b071b0626bc5fd96fb022a2ae4acc8de6822b2a6c5838d83136621344d888450612295450a89f30542186cb6d8a7b1b86058482a83ef022a089a62bc29724ea45e228fc1cb0f425a9c379413d8f421bcca718029051204f4a5342898e8a129428d84290bda134a09ec7bb0f421bcca7180290bfe04f4a6f87e5100a2a6c28f8b0705121e043c1804d0782040c804967b2d79147e6c189af18ae2fec6174289a76a17fc28f965f27a20a24a4b565facf64e7a93fc05300aa0fca62bc5ff2dce527a28fc5ff24ea0a5c62b939f041a147c38c413d8a5616242f38c7d2cbe1eec4138117027a072c0b780870a9900a601494a69bcf4aec1848d83135225c466482a91d121a141ba84bb1fb1184626b86a68a3f16d41b043a7894a146c26940298f42245c3088029074e147c6f395d88a3f3aec28f83a70f42538c37994df0fca2f4c3e88b07135225c46318def1f325bac17282f706062b5455c927f0072067c63656eb935e2fec4d48cc912e228544f986f908be1e8c39f83870c1e00e43a284a50a36134c2e2819f1a7238c403a841b058a0c3c56a90d59866361239fc9f3157256646f893a70e7d183e804927f073e2f0c56a451f874e5bba113c9a713921fc44d9884d1012089c3b98ff8874f0e9c18490d4874f538c3d086f30a3e40a41d386290c4a262c30790d4a0134f5414b9009175d262e3f28a548c1f1e8c75d83e30fa626bc5fd96ed135225c467786f929be1f944c5804d1572083c93a82970c360d6c5e183cf15a90e9e3d087d3136621344d788bb29c61bcc01483a70c1e43563f290d4a2f30d74804c35b01fa5bca1d3c3a72011183e75d83e30fa626bc5fd96ed135225c4677851f20521be43d1860f20965bac113460f8fa6269c4e487f107c626bc5fd96fb2dda26a44b88cef136621346158c630a3e40a437c87a30fca262c55c861b10122f0c3b98ad50c1e2d04b7c855d22ca45e45e583ef025e2e92b75c61b13162ae2856c9b1108a26a44b881611c1219742598680805300a4a5350298e8a072cb784619a7522f2a014c0290c231f9454d460f8afa40a2014c7d10c325bac2ff87a10de600a417b830d0fca527c56a90ad14f506a6287865c805326bc5fd96ed135225c467788bb08be1f9452a8b2f16be183c30881a9005200ac0c5868508364842b7ac099019140a6297951c835326bc5fd96fb2dda26a44b88cef18c6182c3078611205206a443456ef87c620b230cc7d10f421bcc28f96eb29c626a44d789b312e222ec5fd884d1bde5bbcb7896f50fca5bec4138b070c360c2430c56fb835a1dd4354461b873e566c14b927506b60d74106819f0bee0b0a30cc9af17f65bb44d4897119de26cc4268c63044e5bec5a086190c355bee2ff857d296e10ec40286a68c372cbc5a096f90c36) (ReplayFast.packedGroup 6 0x402484f569f83965606b5a803aa13f07b40e586f3074e00ec1c6970c83db00a440e96d10052427c59795810de61fac0f68adcab03427c59796d1260200a437487eb15ba0a5c0cf9581052e4c043bf96170bfa1f1c252871927625a7c10791cb2e39427eb6885c50052427c37981ed1c625c7c2109702ae3f5bc458d567b966a2d0456f904515ed07b614b967b025207b2b3dd3010efe5c7a84fd6d1260200a43bf86e9213e59ecb9397250e2e1c542d7934f239159ee37493010052067cb938037023a04a4b3d8cdb06795c9e3df86e900424c040e580290efe585c2fe87c7094a1c649d891c91d963d94b90c5a10919427e37496d100525c8484f5723957e2f0c542509fa6025c8c0938129033e427ab92c7c9033e5602b91d3012c2e0e643e4819f010a0b0ab90c6e92da24c040cf829700521dfcac0971fac2e17f43e384a50e32083c9d891cb23925c7631e804c989f3e8c627904b186a364a9d8c80f2762170ab8dc63701565b5ab68c81b00515a3e080835707b9233e04888ceac7f2fec71b87670d5209043d7559586de2162a70c1b10d51425e3b387a5212e2e92a5bc12f02c9528e10e82a8a8171a0c5e2868090af215c48851ff9542350c5314da995420c14531496b939a202248bc5910a95233e29591fe8f43182c9b340298f4200a4377953b122e2db45c28b8b119e2d846d4896b15763cdc59893858a561fac57894e3020a4e149da84a526d14e1614f810529aa0d7412d820d07824e7cb60520f820a1964652920987825b42903d17d088e2ea41675157929a04f279bc72f0bae1f44a2c89a918c6326429d82a7100125ae5c28b6d171654ec191945902fa25aa5fcc01d02ad257e9c2939e92ab2fe416248cfaa761f443258029122e2e143d08b6d17161cbc5bb89f514b254ec37781c90dda169c4d489af134e26c44b88c99199238dc5fd8c2b1986565465a8def12aa2d0c79b8abb0fd6063c57894a307c6455c53e83051df6257c61a88cf166214ac2f385890a9a01d40318c29241e0d9430f940b1b662b5a79bc91717161e845b68029170a481c4d44e6b8bc23cda4aac7a1122e2db44d489711bde2e2c0148b85196a565464c864b0e5e54ec37686ef0b4e14bc311857d24122aec0c794a312aa29f44af8b310bce3bbc63e495f98021ffc79a48cf92b2257c5e588cf09661eb473587b292ab15f4197816d12a9528e55d89f514b22c24afc8377242a30a425c81130a6e254a904c7a10052245c5c58b6d170a481e4b88cb502fa1bbc6d4832312d731b47a94917805220a43d0896b122d3bbe031854c92d7529c6d480290f4254ec37787e512d61f445c18763135e269c5fd89c919c22024a5694df073e19642a08db7073e069404c82c9240e2b524b5c0290f4254ec376896b0fa226a44b88def2d4d25aea9d87d100523aec3f28b83142a27cc6d487a12a761bb422f86ef039226a44d789b119922fec6618ce5087625ac55c8eef0a821564223915714f601ec18280cb2412007441a8850a2af0cbc0b6859712ab007c94445e5805a25542f24eef8bfe15f4a5b496b8bfe0c8c3f88aef12d631b2702c2ed059936a6014882a8243047c09082be9a23298c3f58a7a92d706548b945418fca2d02014c54100522e2c4b586e91a223d4c5c48b77163a1f444d38c2b0bfe58fc5c586350c7201341df865929293446416896b005215043748b1d16ee188c5a18b890bfe48f24b5c02917163d4c3d086f308be00a454e8b8b0a8217fc5b68b8913ea29644b58d1116c2381429a8da91576528c0c6830325760a243e987390e764ed44d489a712e230ac3429029168648ec460c8c11ddd40a631a86392e2136a65b68297070e1f446d489a912e237bcb6f4e058a8217fc3d0802916ee2e2459885d70fa226c442286571c0a2aec181968e9c0b1f444d88845134e2ef44d48c63020a0e1c15083e30bfe502c7058ad7073e0bdc0d782d1025e4e0a688c82712d71e84379845f00522a745c585410bfe2db45bb8b8913ea29643d18b091a2253841848965135226bc4b88cc917f637bc8258e0516c2455c8148a7d2db625ac55d50299b8605842ed85dd2052196a8abc5ff13ea296459893a90bae492c32a9029979624bc28784db0c2138165c494e113522c245c596a70c4a18a402687a3166252548148e0524ea5c6a702cb6d19922a745c48309142e27d452c8abb1c0a455c4c7571b852e40a41078361267616e407e96e4aafb16449404541805254444378029171655f42a08b31273e5c66a4a971787125c322a0c5c50052150455d8b8b0f422db45c487d12d1e26a41818c63153a1ba45f48b1cad1f2db45c487d113522aec8da8b1d0dd22a7495d818d0ffa320a2a0c029171655f414b83870a8221bc6d4d39f0fce2dfc10680308a8321bc0148b312afa0e1c5c587a116da2e242e2882716c24c043e889a918c65c5c56b968f05ca0bdc54e86e9163a15046d4568f80521e845b68b892d1e1ba458e842125515a3eabe87a100522e24379845f2d1d5c5e1c3810528155a3e5bb8b6d0fa226a454e85c5135e2fec6318387142e27d452c92a9083614ec03a819f058a0c3c56b8c331ead06a642c8bcb10ca24bc0ac81a8a2af06348ab557d80521e845b68b8b2d1e55f47a9570f834a32b2abed70f2afa21bab87cb89166221bc1b285c52e1e49d426193651a01))))) (q (q (q (ReplayFast.packedGroup 6 0xfbc1a38ad51dd6057c079888d04ed30c601481150396089c40d87bf1926153437981c90b8a4e7c39f902f0092085c3e889a919325c7c4d9884d135e247c4b896fd2b9a558c3f58cef1b1e35445508ad9242a0bfc22c867f2392289c1cf940f288e46746188adea05f1f444d9884d135e2fec295877f0df21e8c401804d09aa3c54253843b0e32170c7b8845b00c601a48e59041073e5a3ca5f82c72dda1a9c356824b0ef206944c9899505be22cc17281b702ee354452a8b0715de2ae45af8ffb007d35463f5902e8e7f089c9cf8c93022a00a43e889a919920e54aa1817d2c820f645c6873f160e2bbc6a88ab88e7f25c4ab186830fd61ff4550922115791536014811519260e5440d822703961ba439f863b0c7a0684a5e804d051214acaa1803b01f6022c2a6812b0b2205d2aa1c20b27ad52f631e863b2ba51cfe113852b03961cfc91c542f80c645ea39fc0292392089c9cf8029022a324c1ca86e903424f5c10587bf285e1cfc026542f8a56072c78a84a708ee341e2e180630aa1324e113852b0052324c9cf9643279d089e014881d1a0e089c37480290fa2269c615971f285e47242ff8637204a52f4a69cd3d16e952f669e95cca85f00a44078115044e1ba4683881b0f8250bc3df81cb2dd20e7c3e889a7177a0e549c19543009614cc12d83d908b216f45c6806301f601a401d8173189208f4812859d03de03946888beb1ce950be1cf87d1134e2ef43bf930126aa4d3c29984a50b6a1c5c01d87c9024e01cc04c814b28ea0f645c690d5859a39d656a8e238fd62af2683c029103a0454014881b1a0e388cb2191c89c471dfc7928c3f041e2f7c8e44d0790360f541eb880f2d823c94299829f0f9a0e9e3e381051cea5352113c029103a00a408a86f32b12388cab381cb074e00ec22f877f0f46206c3e082268e7f0f6c39f42278a6603ec5d885c10b7a17fc31e880f009a089c38987cd053a1cfea179548844f3e54a5489a9047e26c442295d9199225c437c8265034a089c86a8b6b165e2a6cb7c873e844f3e54a5489a91a0e26c442295d9199225c4a178a1516ea2dac5978b0716be2a6cb7c8ab918a23a24113542f8fd65424817caa123d22b62711c029022a5624a549567134e30ac3bf8533205e0474093942f23923b2c2ff85af204a3d543e48e22a85f52a42998f950efe0e7c9a787170f9201cc04c814b28ea0f64a699548a05f171408a94a913523324ab3958900521bcc22f8f950efe585c01d87c9094a4d5438c94bd257250bcaa4902f2ac619fc3fe87eb05522a82ac4c1152ace565cb4f80fd0052590cac455b38e2e1f241b15597ab0a3c94014877f2b2e00dc25296170e321f1c3e493b12c8d565e014803b01fa562440785af22f21f247aa558980524724b6584a72b0314cc2e155678052206c9808c93072a06849eb820b17be550eaa191c8992700a43bf820d0e2e1c6425396cb03db39a48e441158f7600a40f681cb022a1f44ab0881d1925558601a96ba9927072c0148c93007217b4b4f4c9380765b7c0ca90090efe269c5de852b192608b45ec87190f9216bc2da808d00e659048ba957f01320e7c9e094d3059a2b52a69c9a7177a1fac1668abc99270654a93411583da00a43798289022a20746494115822a00ea649c1ed03965b7c3df80290396324c8e595b299271bccb6d852b0052324c4df808d067a154414c941507b211dcac441ed8f7607b2912c32901da07bc162514f900243563f59600a13f195cb7e502f8fa626bc5fd89a912e25524ae6956319de1a043f596ed144e2b745418abd1eff106c86a41ed805220740f68029213e3dfc3e889a71856022407d8533053216f403985ff0c6e02642ae90259eee2d027bfc1ed0396560401496d1205e1f444d38c2b213e07b43bf95610f8e3dfc5d886e9032a0a1c22c85a52a9640948e485ff0c7a0134105826527f206948a787eb29a5409610b839f2706013411f83d92b2e0d948128b2315ea489453450258fa226c466193c12a2a269c61589af17f6247c4d48c632ace11c4b62945d146e5bb422289bd13c634f4b6186ad0272138c56a8a7b16be06cc8125567ae3e2fa4b8155618efe5ad27bfc6f308be0084014877f042e5b443e889a9213e07b40e587a30f8e1f245d8971d27060e7c02683d91efe539419e9561135e269c4d889b911f222ec5fd8bbd1856018c2de85ff0c6e453caeb956715862c9c57a85b315115c7601491c91d963d943df9720a70718f4a9f502fa13e07b4014902f2706585c01d83990f8e1f2425295af29f94e0e3bf81952e3a474438b95cf045a4e0ab8ec329010a512a817d09f205e2c9c57a8add1512360c4d38bbd0b662b0c14a83132ddf02a493c502f80521dfc0e581ed0de60e9c01d8217213e40bcb5ad1d10e2e573c116822b270714ccb77804d0c7a16f2817c0292da21bcc3e889b3109a26c442289a718562ef44d78bfb117626a4631897108be0a843d187c70f925c6c04289b905ca0c4caeb8c912ace55241cf96c3239214ecae695632dfa40bc2ff8c35275257642ae8d932705559e85d8c63192221144b895672d8652f4ae695632d6a5c8c9d4841b0cfe49fc3f5916524162a0ab61c5d721e55ad685d8c912b9a558cb7e9723186a4ea493f87eb22ca06a48038a82a13f07b40148297213e00dc07e8c5723265b0a84fc1ed2d3e) (q (ReplayFast.packedGroup 6 0xd2601484a70f2a04540fa83f71e72204c0f686ed1066144c78a847708f60d243dad5cd16e90fde26894ec8693012c02483dd053a0e7c21d8833094e1f1c5d885c30b8a5614336806900c608ec11c80e505861f444d489af18c62fec68886ad2dda12240d283f705ca0b7a0fac11503da129c014879500961bb438a87190f8e1f249118211045a204c5d885c3073e1714980866b00d2018c40f83490cd219b4161847b01ca1f444d4897118c6344424487eb25f6558c4ff8a27154236a40fa4489965e350c55c43f7935225c43f592fb2ac6289c55081f595ba2b6463d940a83db129c014879500961bb4377852b1762170c2f3939f00de018c4198285102652e41fc83f7038e0afc0f6823903ea1224242855083db14ac0e587190aa23b5424481f4822b00a43da9157170e04545ef81ed28f5045608a9157205e00a28abd5290f6b045401487b522ae18ec31e926f03da0132937c0290f76203ca5a96aea2af00a408a87b5205f49bc8ab80290f76206cb5787c7205e563a937c74324de3fe402693d787ae186e299861aa36b2f5c026515780524af48ab91b52d5d4af63a7875301fa5af28dad6a12b1d455e33b877f0e861c5c106813c9ff319dc8e847b5822a00a436d87b50c6e17fcad64f7f83364e7cb5147b580521ed48e44e5182360e626f3c1391471354626185c29a071dfc3a1872c8f6b1ed43dd81152d6e1cb4a6148f3a85e34c2396c67729ae1c5c911869e822b0454014872d11e62f7ca3981ed8f76083c3c683d522b607b438c4c4f97be0f54b33964291e700a447991c8945f129c39f968d176123fe253915691e700a408a872d07aa0f5c0268b870f7651ec8e887c71a052306aab95408f8318345d4473f9e0a4742396d529022b00a440e81148e571d6c6ee4729948e28dc517440f8fce2d02113c0a1222d04563e08341022a1e8c014881b044e17fc31b840f05421ca43e889a9135e269c4d889b312e22fec6158845109a5764395845f0dd21cfc3f389f3142a2dd45b58b07165e2d7c5a096f91536492c2ae830928b630d43968bcb2c1a3fe2396c72d11e51cfe3e889b1108a269c61589af17f626a4631897116ca2dbc5be8b0116b22ca454a8b3b0de64ea41848c4f0a751cae3e889a7185626bc5fd89a912e252cc39f8d5116251ca614b852b11fd12662d8969c881f00a411386370bfe206c08a87a309321f444d489af134e26c44b88cc917f630ac42295d9081e117c3748f950e561f9c4f98b7516d62c1c5978b5f15722d04b7c8a9b0e52394495e8c351bcd1cae5be8ab3141e27b45808b290de6263a207c7d1134e30ac4d494b3081e5b14a2e87e729a5126601482270c6e17fc40d81150a6a1f444d489a7136225c46648c2b108a27a422f86e91182117c29a84991f2a18dc2ff87e713e629545838b5f15722d0454d9599257a4aeca52872b24761094488802d06ea424415848c19f2a25c45b28b7d1566292c4f68a95167652c48259153031a48ec39c88c093d327a43f3965894172ffc35649e9934e30aca7b422780521ed440d87c1022a4714113845f0dd227a450587d1236a3dfc24c8029135e2fec374845f0f6a47143f389f3142a29545ba8b0716822b5454d82f3035e1ab42238c329eff26bc5fd8b6516de292c50789ed16022ca454a8acf0de65a141798f7ea36b14bc817c86f14874c04b4c4a0b8dd21ed48e287bb03965b6c19e89be93d300a408a87c10f6a089c37491c513d252a44d78bfb09321f9c5ba8ab915aa2a6c6ee86fb257527a65be8ab30f7f2c041bb96348e7f1cfca2e87e70f7e2d7a379d61f16f9089e3e0886f022a171411387d11352318c37984990e7f1f9c5978b1b084254aa379cb6516522fa458b440f8de6103c5be8ab31496283c4f68b01131e2ca2379c9e91486282c5b58b2515fa263c557440f8fce2cbc8da8b1a844f1bcc3da802910361f0408a939f0bda085c11387d11362330c207819524ea5c0496d95f705ca0ca403a873f0fce2e365838b5f15aa2d042a68a7a8e7f1cfc59d440f936621344d38c2b177a26bc4d48971081d1dbe4d78bfb088a1ab44f1876f134e30ac4d489710df626f4340841517fd103e5fd881b0f6a47148e48b8d073e0f541eb902f081e12663f38b6a881f1f9c4f98a1514aa2dd45838b5f1636013456a8ab9168211148d284d51aca493c0da8ccf10ca1054207849910b140be5b78b3b186a40ba113c5ed273e1bcc0148bd71d9647141cf83d5044e065496d93778a8a4dda113c04d09aa085c5c687d31352269c4d98971177a213481787e70a562b541668099044e3402817cb6516de2df45598a4b141e27b45808b59162e2b3ca078d8f249e06d46b84d5196c634f459b4c9393c62c2a618c6370296051c11385c28f830454a6147bf96ea2cbc61a8b6b1b02295450a89f316365bacad5844513c61084396860d0d5a092ca7d88668e7f2c045ac8a75159e15360b09204844f5b5cb5441158f7600a440e822703960454014877f0f7e324c1ca854d0de61cfc31d863d101e52f4b74804d0f8200ec446c08b22f51f063e09543041658c239fc2270a56072c91c8c930a9a0454014881b0fa226a466486f303920e543df822703961e8c2d3939f042e1cfc8178c31160e2bbc55c8b5f06ce0bfc6a9817d27ae08048e4812d136621344d38bbd135223a41cf83db07da) (ReplayFast.packedGroup 6 0x537c37896d705321f74b50c06113715a762108b1c9abf04fc6af969d2c2f205ca6753118842278c988897d0e661cc4b0b569d9abe04fcaf5c8171ea5357ea6f813f2d3a2dac597891b0dd657aa48dcb5f16822e0c52a8a1513e62c6c21084450a164b64ac18e830c12183448d891912e2307c60e868113c608946af55ebad3a2d7c5b594df17062bbc09f8a9b299e206458396412bd55a76a6f813f2d3a1bac3f58add15b62b942108c64ad3f2cf459a8b0d163e1cbc94c569d8fca537c09f87eb13b62bac5418af113fe2b9497d8ae32c02590455e81af10322b64177968f11c225fc6ee875b1bfa204ab47c2ef04e623e44cd89c11ac636c473e918922521d9c1bd8f88ad1b2cac5448ac3048e2bd2a6fc13f102a537ca88566f998216cab2cc32d137d591e2bc962c99e7108415f82bd00ea05f467954df827e2054a6f562d8a5e58b42b65641862a0a545c0913aac6b1fac5ba563182c2033ab0bcc630a72585c29e562d8ad64adcaa654ed8bd21284a76561f91c225fc4f1966eac2f044c2f2561185d22adab06c09f05ea0b3aaf4cc1f11e9575e1d09014abab14ecae9c07d178904fe09f9528ab5b13cc255559796e22c0c56885b3152d563e59d8beb14e956265ac816114e9559e0cc957eaabb2c041798ace8a9b2b8c56c8abd15be153453155418a762b72a86c0492a1951ee1ec8812823708dc08d803a98632b9c5758a8315b209cc618537b9c4e1c34a3d44df8a06137c32a515795862a7c6a18a609d4712e4b7b44359d4610d209fc13f2985424e02480470f391bd644a8164827f04fc37a867722ae4dec3ad853321254dee37a875b027e455caae46f580521bd409f86772d6e204c39685eb0a665752942c3771f913c6e3ca8f1aa2af14cc37a813f2d6e4a14ac285bb0b7a129407d803a9b3f13dc9bd46f58dea530a5e1c0691b3e170c26185bc8deb455c3ad956716ea04fc37a86e315361f444d78bfb215600a43ca8797009a04b45778a5513e655045a0955b15aa0bdc0d78bc30d5e0ecc88b5567827e1bd437191570eb65576b08955b8a66550e33b9066aa8314bc23d96d6aa5726bca89cbfb1bb9424e54d8b750f9a0a748b68ad498632a0c8a28abc8deb00a409f96b7022a1bd4a8987d1135e2fec8ab87970f2a1d6c61895012d6e00a43ca8797022a1bd43ad909321b704b40264c31805214bc0268c3108b25aac86d55138a564a149cf96bd22f616ec25285f6a50b065c7f950938fd643cc4ed89ff15ce2bac5138adb0fa2142c4d78e3717f61ec43d686a70d5209048499284aa1f113caa54f33ac5a5b14a2e95771e661bca8abd4c3005204fc08a94bd22ae20caa5ec6770096129ca5989f6a973289c1c054b58bde4e7c8918ff304561c5aa59c4a712991cb6891872ca95352e4409541b9fe6530a376c4a71e7107b62238bfe827f1f44a598b7516d600a4a54881f160e04fc597811503da1bbc37689a9135e269c4d9897118c633245fd8bbd18562134a5e8b412df230d45ba881f160e2bbc52a8a1513e62e0c0e485a7296a1d6c40686a70d52111c0d2935315aa530c3cb804d28360a7453d82db0622543aa5aca55142a27cc3258813073e52d456a82f326a24594000841b1c62544c9d385e4a97b269c5de89af17f62dd4297857d2a9615b421d80990d4e1d6c409839f186201341ec8e8f15a952ceae694c3005252a440f813f03da045437694b30fa21d6c325845f135e2feca9594bd0f2e1d6c35481a5009a505614e9414aa5726bc5fd857d185e552aa7bcbd9045a0e62a5ec9a718562ef44d78bfb1c6e26a464c89710fd65bb457289db15d6289c56e8ad925f62b7c55e963f27521a0461a82f308364d441d58843126614343d9827107ca4c9c2f095d0a96700a4a54881f027e07b408a8813296652f43e854bf8282052c07554bd9026269c6158bbd135e2fec4d48971073e1facb768ae513b6289c56e8ad925f62b7c3408c3508364d4455e94b5a85a5572a59c39f022a1bb4014852f18625b5c04c804d07b252ccb8d94e4a967269c5de87eb15b23a3c55e54a9a986045441981ed0dde00a4a59875b0f2e20343e889af17f652a45ba804d0d521a9c21d94471682112422381a5025a29544f994a517522b52a59c115106607b48ab8028a9630c8caad54a9822a20cc09f87d113520f8c4b88c6319321fac57289db15d6289c5718add2c02516479b93a90a765744111811107012f8e2528be2827f530c09f83498bce49ba09fc1ed022a1bb43778029106604fc8178b7506921f444d78bfb22ae1d6c3cb86a9009a069409694a9294a2b52a54cb410fa226bc5fd86a7088e11243548a5513e62ea2a52c31724b30a7416d5157a05e204a09fc029022a1bbc37681ed1066455cae6834910261e5c026942f10261e5c026939f050a085c2e2812d0eb60f8c0e487d1135226bc4d38c991c6e2fec61595d106ca04fca52871f0fd61aa45758a2715be2af40da87af2bd24962a52c5c513523264ae8836512e24e7c142852b28f61c4411e817d29fe32d4ab1547b8202170a09fc317081204fca2dc29d05b950be0808d30a4df55044795157906640be1e58ed5879a01321a4c52b2dae0d246dececb0f2e11ee05a804c86930f2c618804c83db07b4a6141f5803e36f20f6c11500521e5425381ed03ea0fdc79c87590f8e2ec41a4881f2601))) (q (q (ReplayFast.packedGroup 6 0x55acb908315065657348018b66a5cf271c42692f2a00755acb90832b062a5b5c8018ae3048f091c5ad5003adae55acb90831506565a34196926d027e5ca429792e725d6400c3f58adb25f64a62b94d68d0fd6298c6018abcad1b5a345935721aac643cc09f87e32dae5c842c3859b256257342eb969f29fe3a0cb785721ab9a4ac4ab5813f2dae1fac97d8a6325322b6c6f18c03157a44ee14a85332276046c9a6c5c32602130c9c3934d0bf9300e56f8ad902c22bac97d89ff144e276c2eb809f05e25c84ae8912906f6300c4b2865d0cae140c284860d10b23e2487e963f11c5300e56f809f144e276c73c88e1128a1a0416782cd1b66484c601572195be027c51389db1382271473c88e1128a211434082cf059a3ab46d98c038836300aab5d6d72e4243cc958956b066a0c84b93556b8bae0b94b948ad915462994ab5893cae534bfc6d297238fd6298ab90d0f32dae04fc3f58add15ca4bec56c8aa12532369456d8edf14c55b5e40a94d08237018c15f82c129d6046ab55c2370075580e09f87e30b065c7289dc2950b7a1f34031944b057e44ec0ca8e50ab5b43cc5af5573866a1f8aab8cb0914fa369455d54dfa93e2c1ca63d13f14f553166e58b1aa97b527cad54e83888a142c74154259d6e4e4aa09ca7f1b622a8a9c9c5332b5a170a937c0b724f1491e5438aa524f62bca89ecabb163a44f454e4c21a77a39f209fc13f0f6929061cf8a40827f04fca6142af956a2ab455294c5298e2aca09fc13f055e5adc610852b0cee1f343ed8e0f8a5601942a84d5f810e1542647c52b2a85308609f94d1102e357ca6f813f055e53443708c8f1842383c55c4c21a9be04fc15786df29a25aac6478d5f0dc253fc92388190fd65a344ed8a2715be27fc5418abd15b62b8c632960115b259d417481af083a104c1398377202201f4484839f075240f4409883927261d6c6108dce921324249275247827e20649234c8fa986537c09f82af0dbe5344b55881924de2c6c3708a9b160e2d042228d5f15722bbc1b38c8f229b2e0c1398b5f14f650948a68948a4df04fca6888191abe0abc97f87eb15ba2b8c56c87e715d2323c847cda514c5323e09f86e10642323c3cb880d0f2a55e45264c8f902652f4aaf48c187b60132423d5432a410d26b018468855f357ca6f813f055e5344b6b9570855f04fc6478d5f29be0abc375834929a2211c5778b6b15362ae4acc88c11c1f206477648c196be2dac5c18819160e264417d927b04e60d9c66688d719923d2c1cf88bb11ee472c40981cd12921f743cb81a514f6504c0264847aac604fca6f8d5f055e1baca6894ff0e5e20643f58a8315422b6417d8e98855f323c6af94df027e55cc1a4884715de2e0c5b58b1b16822ae45af850b055e2b5440c8b0706ce23044f1897d130625fc664892113364a2cac1867f0f5923066af884715720abc56a813f29be323cab98aef10322c1c173836707422c6c5a0834916d62e0c52a8a1513e614ac3b287db24de555c2a880750556235c468891f177a383cac142af908e2c6ca6f8b83027e323cab9834916be142c5a08aef1abe2ae42228b6b14aa27cc37881c90a56206458383671182278c88f897d130625fc4b88cc9124221144cd8def2b06141c3d682210cfe4674157908f0cb92306a6f88471706323cab983490eb61d744098b7d07b20f6c937804d0bda129c293845b09f5211eab19721027e323cab98d5f11821fac55e8aa110322b6417383770a561f6c93785c52aae46242a888471381383e20a8cce91835c8409f8c8f2ae63ddc39783490fd62b6c571850b1182341e70789e2918314ac3ad875d10262ba43ed83d907b6013446084a71a0d5c86a6f94feaae704fc64794df1ea62e0c5b58b1b17162d042228ce512fa4d244b88b5f1bde5b0a647cd5f29be04fca689723191e55c6b5586eb103255c25b3d57316cd3bb67768aee991f357cb9194d129be04fcb9086eb2e522bbc5b58a9b15aa2ae417481af10322c1c92b8c8f13215ca609f86eb2e4f1fac62f5721a9a204fca6f972116d62cbc40b891aae43537ca68813f102e5c82b91d4d1027e357ca6f88192dae205cb2a56d78a5e5aac05b96d6acab595422f86eb2e462bbc50a8a5517062dac54d8b5f16822ae4acc8b0713220bec139836711ae23446648ccd11762fec61588f7074a0e8c0e98c35129242e2b91d5630dd653fc39787eb2c022a0c56c8aa121f6270490a52c9a5922aa2b2ad6552e43558c95894ff0e5e1fac571929915b55c7629785bd0b764adca92531193e629545c18b6b16362d0498896d997061d8c5c5559bab364052b68c48914f55a2e2688758acab2dac48d8b2ea837595ca9882e29abf04fc6af852b2caa5adcb6c8d5f273e5954b5b819b2835587e4bf961f2d1559566af96d1027e1bacb2a971b8a565682b2ac13f06565b7c14c808d2caa4e7ab68cd5f027e537c37896d1039610a4b7cc7592def08ecb75c2392a4d5b46295858f2da155ceab98ae4adb31f6c2a5468b8d165b62b68c08d0aa15b0e29585e70b16152ab5dc315052a49e2b55d6ab027d532659494c91615470e285827323861aba123ca8f1592091c57d568dad1a2b72a64cb2329922c7ab5ac43515d1447e88f86a69abf530c6af86772c255abe33b96a98a6639926afcd5f027e5aa437596ab8fb658b2b54c52f027e) (ReplayFast.packedGroup 6 0xbec8a94c4b8612312aa81c6392a054676029919ca8470f64a1154b58cee52d2a36c29d26814c9e16680a128d9002e0059326a0430bf4810451f9f46147a9eec2eb27b9364e7d18d92a417002c9055001a1824002483cd3d120d399e39d8e669eff14ac7bf5323820a4c8aae5c5912b953ffe17e8ffe855f1a8c157490985ce24229c5c2ef271544ee334913aa4df0a74937468b8cea1a2aa5cc9db2971352e17d8d4aad2f0a5cb4b519d800a4672a31d08928c549462ec9250a96b00d4b9254a58cee52d2517c63b145d0f1e1e394a483e700e40f9553f829e54faba2c7c72a9d5036a0680e6a6f318dc9bc51a585fe4692467c5ef119d5b9601a96e4ac87590c43753ab8a5a4eaaba1c52926714da62688754a55b14b495653378a564da27afc57b266d1cae1a08f5e89630f8c395440d896210325c9c2a11725158e27a8562805f08ec0175741979621645d294e110694b1e19792c682c7350c32a865d0c1a058aad3c859200a20d430695a6ae7f4254213573d8a06195202ac05300aa0fd2b9dc07d0bb24042b9cc60d02b2195aa70c76729c146de3b391b70d515cde3b28ba4913b228444e855b0c12127a1d7c3af0eea20223b8c7712e6b06d435457298e7a47a27fcc7431ff1582e40982dd0f1a1e2cabc50159b4a0d9c6008b869e63582c5888af3154a40545334b6396c62c9c5ab8b7116de3cc458a51df8876477aaf1d5e315995aee0f686a8aa3b160ca8e4e8396623a0c5c2566f94fa2aec80a8b089d072db45a18b7716c23a0c58e4f318e424a6a770d06519824afa5f9cee1163d2d9e5848b6114fa404c56b8a9d2cde411208dcf3102362d9c3ef962c90d72cbc4358ab896cf046c2978b670b0615b42b5844f17e62f0ab0bc7eb15b22bac55e8a8306ee06bc1398908abcf14bc2b68bf38cee2fca990c19903fe07ec14081c6a3db2b542d98a9a9e63530c08d8b671e6214bc33b87cd0a5e01bc0358ca523d94ad622c8c489e2f3c5c58f49bb938226ec49c8bb323a610ec95a52eb87f607f28bbc4b90bc9319603d82eb22ed046e08d8c6515de20648504c6598ca3d4a728c59b2641319640c811b98ca585c08d4c6598ca3d4a2ccc5991739319640b811a8e5730741788a5e82371caca67813f16ce1cac632881502362e0c5838b751ca24bac56a4e5195de530c33b8e51182a2a6c0be82ef04e616cc0d788e319d322ec0e6411b97062d7c5a08b0715de046c56a8ce91ac30e840b0809f05e2362c47288e1198623e406693bb07e6005454d82671ac14bae18a96a90f8e5ca4031806928960664b5d4e518cee5cd2674d72b14f5319639594cf16ce3194667d55b29850e8e1b3816100f60bf480a8d3720220e941d188d111b23324615884511ee3ab41fa8ba504e23f82632cb67027e1cac5978ab916ea2d7c583881510d61f8c5c18aef1682295450a89f315aa0e8496b8a7b0b362c6ca61841d0cee2d045978aef15722b541d082e706ce295450a89f3182a05f49458ccd11ae2344138826b17f62ef46158fe1186a35945d2441d87420b9c1b390111c5601f4304860d18ca23e41f6827104d62e945e5841d2bce14e2632c93911c214e42098cce8e5757347a9872b16ce04fc6748c65062a0a543f1859f2d521f1c97580632a0a0afc0cd8e5098cb04fc5b3872b102a4ac43f589db144e2b8cb008adf15b22a8456d8aeb088a142c3f38c6515d2104420e86770d321c7c90a89c11386271448e8e37108a11a46ca865d1cfa5cda674c72b16ce04fc67487eb15c62b6456d8abd102a2bac3f3850b15d2319433b84110d3a1a640be81990e3e2a0c1778e7d186222fc4d1573784e24672674c72b16ce04fc3f58ad915422af41bb94c3102a19dc63284110d3a1a640be871f251633a48a7573583323052b99d0d92e63488c38d534d81f601ca395c72b1ea54bae9a685bc8e572054975872aae570cb484452eb8a6604fc5b3811b25d65cac3ef926d2e5d1cae3f58add15b22b8c5b38aa10e564a74847472b8fd62b64550837715c62b7440a8aeb16ce04fc55e92eb05ce369453190890b360cd4b978a83002a09cc0d781d1121222d41cf8c1f0e56204a08dc315052a046c29997289ccb19dc73252eba5d61f1c696852509da5cb2b97c49308ba13dcb96d50d10255caeb94829902355ca62de85c32602130c2fe9387024e5c8614c82beadaf051c986c5bd261a170ab01c14102e957ae19a9088aaab41148eeccc11b152d9e8ee94cf102e2d9a8eed5eb16cd44ee33595550929362e1788d8aa00725fc4d686ad02fa477260ec2e705d629925b3d4d110325b5c5b38aef16ea2cbc5af8b07170630744358ab9062a0cac1968ad5153629ec1d0966f277521ae5c18b0716be2bbc1b3886b14f60cd4190954490d70d9c1728161202a01ec1d082ab15aa332418f88f710d62a6a60ecb67160e2dac5978aef2dae04fc3f1956b14f6400c60e968d22762b5260ed6d716ce2c1c09f87e3165e2dacab58a7b20062d7c0b08b831bc6580c58d85c52602142c21093870cba33444b280751cf20b140be8c1cad1b0bc41d08b7516be05845c18a5513e62d0448d8beb013e117c46f88e511c2318c66188f91f32033466283ef22ca00741b4909caad72dd42c3859b1235400e5778ab906ce2d7c597901500f60bf41cf83a105562b5446c8cc323b60264a2d4b67adae)) (q (ReplayFast.packedGroup 6 0x1f4928906b106e103449a8701183e05e45e450e3aae601326bbc97f11aa221449c8e7908be2dac5ba8b8316be29544f98b7d1aee37dc6ff84111536408421d86eb14f655ac87149ef9d0a1f3c11389ef2b3a2c96b468b19aae6291e0268a0d853e04148c949ef9d0a2c943e7822713de28345238b5715fe55dc5b883770e5e20044e0893911aa474c960853b0842574c58a928b0b362b3419087e30dd643ec54949ef93de1cbc58c89c121e61f9c2eb8801242a0d94580968d2e2255ce31e93d696331cbc73c8939196a1a0458c8afb140228ac2eb95d496332f343978e791be2369458c969f151629ac908c59b1e2f1bacab94b198bae251449c8e790a7641ac85d972493df2cf45ad8b031d420ddc4f789c10fce20045bc871f2d1a5b2c58c804d0f2e083c08295b2963318f430d49ef86ee293c50889ef1cf224e445c88d5128a25fc8e98da51f3214ec835841b084229dcb5d8b190642166c14d83d305ba1f8c04c86eb0aba484c54b860d05f64842592c7cf044e2bd45928b2b06ee1f9c594968d1e2e27048c485c52c853c5e397894521f63c5c544568d8c76472c25387950a6653bc2e193012d160d5c38c4f178f9e089cb65861b0bfe18f4a8d968d0dd62b0c78b859b2ae55c961bb872f231232d4a0589c7054a213402a56bb95a2293cae9928aa1434c04b454e85902a4c6cb5d804b009220543e782271d0a2dd45978b6b214244f62e296c0a143527c52a8a1513e62c1c5af8b8b16821e8c89e90a115a95aee3e78227102a5aec3248149029a053c9b2829f1e0e443496f8072a5bb0a6c16e92dd05c55aee40a931b102a1f3c1138e8516822e2c5af8b75165e2c1c5b5949f2d762b54a6f913cad77295450a89f30f464284a6fc5c510dd42861d68dcb214225944e686552e720ebc404877310ca24b428791672e4a24d2850c8e1128a3594927855b036a428289ed49f16be2d04a6f8dcb06425d2458d4e85902a1f943d18b7716622d0c5b08b0916da175c6d28a7d2d762b5c1909749163a11142108be91d0a44f449a893b02fa1b9c60f891f299a119c0d2801503f55d263728edead772cc45b083770bae296450b89f516860b9c808973b2d7625944e09739100244a4ba4873910b2182443281b50752493c46f8cc90e7a0aa2ba4cdcb0caa12dc6c984db09ae3932b5dcb3116c2175c8088a59142e24e446a94912ba60aa2b2fc4a72cbe1cfab3ac047020616f42e184c30bfa049c99150518fca2b524ddd0510236189c4dd549b8b2a253a2a0c54116854146828811a980706648384227844e300c5c3507183fe07ec12981c699eb05841788d8b1afe4812655d3f9052a5a8416e4c03844e5592493c67720e1089e493822687bf526c5c243a389ae364a113c7b502360e8c67a8adf15422b8c11395f315d6300c3238af107be1d8c6cd8ca7034a02647608cab128d300e08d863b0c7a01341ec93f90a662bbcba98f6c844f2b7c5718ad9144e276c08d85ff157a57cc575822715e21d8c1d68809139a25144bf8ec10ab61124b5d4227abe62bac55e8ad915be046c2ff863b0c7a013411f8c031506089c57296012cea2b8a113cadf15c6289c4ed89ff15de5804b478e79128a32d42ae855b0302089a601cad915c62bac56f8c032c0259d6b3a8e012e56298a601caeb15be2b7457292d915b632e42cd8aef1806298aaf9d74915dd33d61d195f32ea233d44174dcd9b6637346c54cf5823618f431d97510bfe33d43f58b41157201345c183d927f2366c6538533034a02642ae894717f62f245be97539cca5902b46c31f24b3203c02681bb24b133d63f58b4116be295450a8b07157201345c18ad5047e5d4c54d968d2b562c6c4a3894b128a1114285891f11ce259472684690cb6362c3b2801902b233d2ba9c2730b660bbc47188e511c222ec5fd88a111f230d44838d6319e95a365af8b4117061bac65c859b14f63584b468b6aaea320548524d459a8a29eaba7cdb112f63772ba6d3f92c810e8e1d19528ae4b2ef46158d65249e156c850c1b3222d0e8eb9283a30c4e42844dd56558826227a850d7250746414631390a49dc72c2469b8a7c999f488c38b43a38f6a0e8c493c819124e26eeafe8af0924f206485243a3ae4a26ec1d18aee883b166c00f86eb1f1a19240a681431dc50e8eb929051214226ec2ff83a316822c1cb2a8ccf083921ae5608927150d10761b382a116be27cc52a8b8310d6285456a908905ce2c6cad5841d1286251c664891f055614dcac1565585425d341908b6b2caa55ac3f1574d86ce0a845af8b8310d62dacaa292d92ad63b4458d43a3ae4a26ec82890a116be2c1c4f98a5516822e0c50a83a314f542864dd8b2e9acf1d743908d66a0a35c944dd905115dd41b633b874329ad4146b9289bb102a42824ddd7490fd62b7ca618f5315ba580457185ff15b249441bb974d0cee2bacb3a913f14c64a7455e86df0b360a8431d863d009a08fc844880b05ca0cd45418f0904e606bc2928909075626ec8a7871f20d926ee5758a8315b2289c4ed89ff138226ec49c88b911aa1d946188e8920a15d3651389ff25f62b94ae889c11cf2502aba5c4cb0a495d2640a8f52ae8f20d4449890b02c612cc2858426a24b1ccc892572582362bb43f5811b170d364e0038d92998b0bbc662568f8e5e5a3aae5c01f2b954eb61a093aca2a7) (ReplayFast.packedGroup 6 0x348e58e929d15ad32763e78bcd044d268e4288859003606240e948578e524a74511443993461e8c21c882e909f007442b84268873268c01981790f9e089c64e893915722ab48e985d713ae27ec4bf891d0cfa59746918a7f2156213c52f914912fe4a7421c484f82c2213c7acc4451eb1213e41a890b00065cfc284884f1341348e4bf8aad2cba348caf5914993c62a92691c1c913ae27ec4bf8a5f02c2546c54f89e312fe22142588dcf013e20d49fe80cc993b1f3c1138179006632745af8a5513e619f4b438a9b1a464524a4c8ad4a29325fc94e91489a4725fc8558a1513e6221449c8a7b2da254dc03d81610baa59746918002ad0f25fc44290f12bd64522878cb5f14f601ec17e91db171a026414d83d3063e0b7264ec9a30f9e089c0bc8033193a2f32759c71f0e462d6433b8a0d1e3655cc8784d778fce2a5264ec9390bae251485d91d31b4a32743e7822712fe247433e8eb32aee5974b4496bb08be111451b8d770d5e5a1c0d28321247d5aee33e80032156373cb4fca87253a2a02b44c97f2cba297485589e30005597622386a69d671f3c113891d2cba0cd4af587291d665a1c14d83d301520b72b43c97f13c62b02b2ec97f1272286475991572a370c7c6aa923e9d6725fc4a288e11aca1a9c3548c35088e2ea2524ca4915a135de4a2855b0c12157c09c8939192225fc5d486b09347268c98d87cf044e2f3401989a3127205e46488eb32a3625144708d76aa3724e48e98411292a4d64960c6d9124d3ace01989a302f2436c7594ed98baa000a759c939170654dc519c6d92581268e98781791db200cc4d18a05146624e464e897f102a293c54b949915a24a74759549992fe42ac47081af1aca1abc92783a9222d268e4d180329db33b6498d8ed902f200cca4c8bd5127232444a288e12a3635de52a8b8b293e52f42ad929d0892111c6bb8ad4aa371b8449c91d30822538c4939358a93300cc76c817911aa52645af8a6f06ee34daa4cd0db0dc224e45c195372583104449394e2a1b736943f28a7c9db300cc0bc930f12fe268caf588151d67526435349a3940a268c519c81516b5281640a8b8293473694454c81514ed00ce0bc87cf044e2c9c57a8aa71d6622a447c8965133627044e689a30eba1d943b18b29166219dc9608b2f242a2c8c2ed85dd06ee28145198a8905f609cc0198e7c946757ac76c4a059646281451989e116165a246ca8a5302b242e6306865a9db3281451989e114d2575417e81611e4e2b0c1fa83ab14a5268e57a8b231d6642e454482731b621ec4b4489a3253a2b0c96087a11661268e5918af5151209cc3d885091b622a9c33e8a692bc2268c1b9837506ee3b6459850b99d762cc49608b23134629a43d695eb2d11268e0b08aa705fa28144f08b2f258248543f38a51281e1ebc3d685dd16520e7c1358f89141a472c86d48a982f23acc55388b911aa238448e894511521f3c1138b270ec62cc49608b2f0eca1d9cb2e8af5151209cc17d837716462c9cb4f90b9161636544cc89a32a36326442692150c9e0fd285cc0bd15120bec5028a3308be4a7456196871aca42e40e8569f95ea2a2413982fb06ee28144f08a692bc223dc47d8c991c6e485477d87b30c9a1574744809d1f1159763e782270dc22c9c3b18b310eba2ca450686770f462bd4b2e83352bd62c2cb44844508d2005414895d5038d59763ad8a6905fa5754561965d22d22faab2eca6915863e04352965c915305e43e78227164e3acc4548c928a3f355428f4ed994662784430898d0e821be476c4c938f4620ba454caf51d662a9c59792c1192622a2a05c5dd0bb6294a649cb230c1a18241bb897f11aa281451989e1281629a46498a8905f609cc6d88e451332193cb21cc992429324eaf58c92a817502c1bb82fd02c2391477d8a529c8b1ebc72283f4abab14cc7304e038a12176c32a8e03242922a69608af5165e0ddc4bf8b2313c62c2c4548a891b62268c42686a92bc24a74b4352c1965e1c7c39195d4915325fc59189e3165e4b04454815f0bba195c4b18c99242a1f9c38f95d59652567633b8a0d1e36438a960c97f128a28cc4f08a51132e2ecc354855d186a111c0d2809917fe4b02454c377115255de39a940b8a12176c3d68ebd242922a60e48b0b110a28cc4f0867d1796218442988a9003a502c561829b07a64a7418f8a6905ba0bf40b096e2a81725fc46a928b1b9e064a759cb2b165e205475952c18a3e2b0a952c15d0cad440e4e6899b12ca196c40483e90f614086648897519dd1fe63fc8ba489bb13745e54dab87a25b02307d1db219a157228fc29b1b550ec60b090550a3d00b63b18e850e661cc413982fb1cf222e44bf8685200e3394307840b084a242c4888865005a0ec41ba8ccc9d0b440c6f84d77875a0b9c99349ef87563e224c4c1612e723e2403c92a50a751f0604f8e79128a25fc3408db324261aa420d87c0918719ec83448899272221446a9020909309ac3d7449b8026003c008884882f33a143e7822702f22ae43f28abb264a2834b46840daae6410a0bcce85105e3a143e782270682169c4f78b4116be2dd45978b0713e6285452a8b6b1706246c5928b7d1e9635dc3ae898913363fac3d787ad04e209ac281840d0c1a49447268861005a111c462892909361c040bc86a91112502a206c5030eba2e947c488c31206)))) (q (q (q (ReplayFast.packedGroup 6 0x23e401981a704360b9c12783770bae0154b9d97392022001c24d8e4f13c618244be8c6319922fc494588ab0e79086e222824f0bae4854b9c849b1c9e278c6d2860912fa260c6318921114232448358bf123a614ec51b855f1156104c051873d10f621fc5e5883910be086c0d8886c849f2a6c8d78a04834f05e4013805102c600cc3d082e71382266c4b288f9049e0ddc2eb92150fce015480897390e3e126c37e81a71bba25f466489dc8dfb2a1c54a86df13f5093e33e89f31536295450a8a0505ce266c47c8db104e6358c3d888a9049e24f44eb424f8a1209cc0d7837306ea21847c4898d07521d0437e824e93af140c28482e704e6358cb9d83ed075221944eb8f88915317643298e11176a3e223d0c179004e01440b1899b12ca23e401987cf044e1e842eb97391b4a29240d388a9255e4a7440a8ad0834f36942eb83772aee29440d34a49ad3e29720d3d0c109360bec139973b20221ec41fa80070ca23e245e588591c9a46dc4298447130a006c41a88bf034d1e8654d8ad513a629ec502827312920d940828cda804f058c4e68179004e2aec3f687a1086f2accaad8a9e804f05e4028803302c627044cd89650f9e089c013845f088a59445c58a9d14560ddc2eb921505f606bc3f397390e3e1abcb9d8b7f12fa19dc7278c63087218245f886d9086d28ae5c58ad705361f9c5bf936513bd009e019805102c627344e081790f9e089c013884f0f42175c90a8b1d0fce1c7c36f8b7f13f719dc21c4027939a27ec51580270c161f9440494ad17062b5453d839f0cee1d0c8ad860f01324b724fdcd230fca274a013c9cd1336259447c802713f62e2c54e8a7d143f0ddc7e049fb933643044e6896511f2182c3f29219075e4934881925113e62a6c50a8a7b0a06294c7c483731291009e69187e5218219f405e969f1a460bec6d882730c161fb490c83af249a1ec49288503093600fc432898d0e82009c4ebce891a36268a028c03302c6266c4b28051143e27ec4eb8a49154a31a49878ab90a16175c3d6865d2e72376c39a815f0c1222aa634caa52ca22aea524c05113ae27ec01981631382259447c81790f9e089c524930f2bd62ae452f85d7264a058433b865d2baa2a7c2588bb513121cdc8934bb5875209ac1f94a4980a24c6a21cc3770d3610e434c49f9a0a22b5a21cc41102fa474c634928a80a305e40198163139a266c3e7822700a210e452489f9088a324483589e31306330c49088a121e228dc85f90bb1a7a3694304860d115622a2524d6511457436c5c54439888a1f3c1138335087220546f68445192241ac51589e312fa260c4c28cc9124222844738a37217e42ec69e8d650c1222ac7508b830a760ddc4ee4a2ba0d6324422289e3130624844508a37217e42ec69e855f0c12183404c8a491157142c4554439887227e65da8934887341acb288a59142e111422f843915ae0b9c4f1897d1306261466489211142239c85f8d3d1aca182421b87a3109e0ddc2eb901113bb1cf4945443794b2285c4fa8b8514a610da21cc7cf044e0a6c29989df29c50146019817902c627344e0899b12ca1f3c1138051017a031421c89351856277485d860b1d8248642ad8fa3075e202422483ad1d0d10e63e7822702f200cc0b18965133627044e68051018a0cd44fc8d230c1620241cf8439128e2fec35481a5140257ac5604a0185360b6a4e9cad5253a2c6a21cc7cf044e0314691860b075e486405e90bb0872260c49088571d82274c2ad49f98f422776af58b1c887342ec05e84391a46182c76092190ab63e8c1d789d388923a1a21cd65d217619f46e78439109d22ae52987b0909f2e2ca4f9366887332442eb921523a612ec00140c5abd62c6cb6292150fce1c7cace8b1680a3072421c884f00f60bf40b08051126a24fc60f8c2b1116236cb2e90bb018a033c00e8851106a1aa40bb8dde80a3213c0b082fd00f6072433e8051128e252c5fd888b2cba4522427ca7d0c161fb44048a75075a19dcaea8a6080a3436c64881c90cfa29ec03d82fd02c2350c6ae85c50baa10444ee8ead1156260c66180cf00a20074427885324763f843268221293922ae0b082fd00f6072433e965d109e109c0678911110622ac66489d313f20a6c18f86a9034a0b6c1e78daa93f342ec56b8a230c1628c41d7884293bb4b04a4349d385fa373c69b8ddf06e6064a21cc67d13a6250c4a3894b18c62fec445951b21e236944fc843893a7277449a893f183e222c46d965d2a3643c41bb85d72e721aa461a8d3713a628645d48a6093bb1b844ee8983198643c46d285d723a648543f384110e3e39bc53a49dd902a42ec33e965d2a3610e417e8da502c235745c190f114aa2b54756973f1102027c4858bbd21f910e6b2e8c91115229ec530957723a6373c0014163806605e43e78227127223844a2897f0872058a28fc8151611058e57d8a2b14022774551867d2cba058c584860b1d8234f42ad8af30876147c54290ab1db2299494e8abf05d202840d782cb076e445a76ccd431db2357228fcaf30a3e29942cd90e5082257ba28fc099013e147c55f4163acba2bec5518a2b1402277458395ef0bae350c53293fd150a20548558b03106a224c4858163088a34f4357860925d9058eb2e906b0cfa5aecb9f8509134221140b153fdabd6278c57951499a86357406785d5109d) (ReplayFast.packedGroup 6 0x402408280db0c8e083c2e184a52675036e3e78227000e0a5c3078a1913f61c24082832b0dce1f8c3e387a30fc24ebc1f0804d2d82315c30d835d0b8a349c01784ad0a2217fc7b287c51d6a079c838944b01b6008c03a845f0a761dd449a8c2b26da157451880a114c1079e0f3848f0ff21f945bb8b6d1b962c723fccb75298a2daa3f0c7cf044e001c14b860f143227ec384810506561b9c3f190090f8e1e8c024812d14561fe4519859f20e249dc03a845f0a36120c00a84ad0e8a1294b7485c30b8a17fc3ba8af516622b0c5f98a69075a0bc43f0888101951dd64278c410a76004c270893518c630ac4b1936d2bb2578c3ba8865125a143c90b8bcc8e131f3c1138709079e5d32384ca4f275e0cac14b804d2d82129c38494a1289600bc03087190696329a384ca4f009a04143e384a70b8613ac9d786e706560a5c63494d5057e1c2403087c503aa309a634ca4f009a041425385c309d65b049d786e7005e51d43e2834b03aa366a527c3d10166329a524cb75160e2e2c54d8d5915a9213e29d8935139230ac42787e526d928de08283e1009a5b041ae802f23a11fe60828533052e01245158a330576535478387f89467041429980731ed24c8a515c085014e01ca427cb07109e2b5250cc60f0f9e089c592882e942353c4b24819e93bb55ac5b5493d988a2e2a454c4a524e91fe60828533052e4f3c30d85c306961294a6582be81b7021406d80728c1f183c40a860f0f9e089c003821b127a27ec3e38a1114321b7c45487f90f8e0a5ca2582bd00ea02141b2838d13ba5a642ff9347249228ac7598b5a9457175c29d8935127630ac71b8db31ed51bf63ae86fc94331f1c3e78227000e286451587f9865a1fe401c93012a5a42344374a2b8f8e1f3c113829728960af493b87e3010a0e342cf969908563d9435084cb24d52866082829729420cac1c696990c7618f4407804d06c6094412c81f6942327ec3e3893d0f9e089c003860f04362f340cd87cf044e0a5c08296992d2e17fc31e82bb00e6026405d855d2e56251c4a28bfb12ca55ec79986550fce3efa4fdc7cf044e54cc00349dd979a21ec4eb85d71a7620024ebcb83163649045be498d95aa1f9c567493d8f9e089c003860f04360a5c18a83d3247e329c030810503e645fc1b148a9964e2caca648b2e90ff4904579487b96de1f9c5ba48578bae38023fcc2972d3204147b49697056e01ca3d0c0350336305a3a6d275007603f4b4b460f8c1e538a3a0c74d08563a7237ed4f312f636c2307c7cf044e001c14b86772ab620bc36c8ff925821d0c8ad869b0336183c62b927500760f84783853301124c8a307c4a5099a54b221bc32d02f1107633b8749094a436420292431a010fc6370832b272105e614b927524ee0afc0cd808f0075031634f81cb0d35001e3e7822702f2001c062824f9682086c7c340c58a82001e0bc87cf044e001c0138b7504364e02013d4a716ed001e3e78227179a1f3c1138179004e001c5838033102a086c581875d160100ce3f28b08800f1f3c1138179004e1d6c019824f10060314003930f06ee0fc421b841d0c12183440a8a4f1422210c4ca87e70ef110de122824d0496242220ec3770bae0b9c8088803083a235447089452516359485d87e7034e20544b18a4f0e79107640189652e721f9c20e81a687e30fc431d863d009a2054506948c883b205450843f1902a471456841a79f46195426d8057a4e21de2003c7cf044e1d6c33e875d07e2001c5598677141a015c31d931e80af283440983d7034e410a003c7650ece175c3ad837705ce5cec8088007083a24e44708945086e015c02980552132197221bd0bb1aca474c1bb85d705ce4044003973b10d2243c21b85ff10260e7c92781b320461cdc99491bf242910de2eb8e2b2476109c25d8e02883b0ddc3b388f912ca270402a92150f4e1e9439b873507da19545e5849b20790fc63ae87cf044e10dc3b287670eba175c3ad841d127224744a291d31b4a42ec20886fd07e2183c2ae86770bfe471456746fd90ae2862307c41d128a42ec49c87650ece1d6c1f8855d0abe17fc22291c522ae2b0436f95eb1f990fc61bb8e8702b25ce409b896312da326442683f1242910763b287670eb625944e09739242a1e9439b87350cba195424d805302be17fc5d291c513b22f2a062ca05142a295455c88030eb60d042d3875d0ece1d945be867720d22b5406288e11aca1fe2062cb7d0cee41a456a8a1514aa200c1a085a712ca0314b9c87f8881b0dcc7c440c591f22ae42068a7b05ce285452a89f30baa176430780c5153609cc0d78d63174a3f84744818919d2235a062c9c112ca0724062850b0839183e2ff860d0c9e204c5298e54883b111469e865b128e056448f904f10d1103604f92d722d2183a127c0330f9e089c0bc8c93049e1f9455d8b850db228ac20689c1127228cc8e9440d8bae485438f89fb2929093e3e7822702f2009c3ad96d91716527c36c876d1e1219dc96087431ff2456c34d8717009a10c449585331cc259d456a841d1a89009e0bc87cf044e009c58387e5161259cc10dc67702c65b2c3ca81a7a966129c38e85332761058e50691cb21c5009e0138c9c80a3443410940278f9e089c0bc802700a2058c4cd81a714fe4c3c55c8db1264a1c7c33b8a0d1e3610320d3c02700a2058c4e0899b12ca)) (q (ReplayFast.packedGroup 6 0x324e32c810503ce329431c8cd3009a0a0c0fe48379926303441794e31d76001c3738a3117a61be43f287a313e629ec55c8b6b160e2b5458d8a55193a01ec1d684210baa17647ff83731fb220da64ec9f314f62ae45b58b0715aa2c6c52a807b084205841d68e5d19a23ffc49d850506e60dd45f68fd90d01324e003824f29c531a6499850e981b001c297963729c5300e297856b0ada113c5e14bf3a9c60d66297867725821d0ca8f83591a5217025f0c7e514f52f6e2498491098e1492592d59715d5293e1968c5a94872bc48098b312cde2d82519c6eb14630cd462d4a1995ea29a41788ac294031b841958c0293f73cc456d49ef863e3b424eecadb150638fc53149cf8fe22b624d1c0070a5e290cb8e498996fa2ae45838b8328522a6a4bacb592b123efc32d496b96b22de458b8a751c7e2a52427c29b079e4b823fcc2e705de29fa3f0c2e70599025e082852f0e1202dc1e7807306ba049404b47c18a5e15ac95b85ba8eeb095c0fe476b84760e72384c29b01620c8493c424f85360c7c79f8105016e0f44652802799a60b7a003c0071032009c2a040dba9e20d6a013c0071046001c40c824f000e1f3c11380270ed6036c003824f1d6a2f5419387cf044e0a5c1c382bf00ea3cbc0be87090bae14ec49d8bed291232d49ac4709800e093c06d8eb5064e1f3c1138297070e0afc7978b6b1716527c56a96d912361dd438494f115360d6c0d7839f1bb11dd60318a7b175e36cc1cf894512d51dae1938297070e0afc1de8061194d093e0038819049d18666158ec2849f036c0038bd51d6a093c2eb87cf044e0d0430c87e515762ddc5b6955113ea285c52c8b851d062b5c39783310e1229f403d82eb17b6350c41b90110c12183449d842306fe0df4b1f88668e131bac76f461997aa175c18d87e515762db45c2872f19be0ef40548ecd14fa0d946a18ce71001093e06d8eb517aa001c3e7822706822dd455c8b6b13e62e2ca4f8a55142a2e0cb6c92d916361864828876b14f60ccc127870915351dae6d989431296332444593dc8e131bac75a89dd0fc518665c583bd0636337c5008099034a4a9c7258ce081b7001c41180071032001c3e7822701b63cbc0cd8327052e0e1c15f94e3070e0a5c1ef9179007617dc1e083bf024e0134288c4a7083b14cc2e040db800e208c003881929c6001c40c8eb501b6009a1efc5330839036e06d87cf044e001caad90f30fca2aec56b83df153a06bc14f85108c1f0ccc84445118fca2aecaad8ad7153a0ba433b9365083a4ed48bc839f0596237c4718c6317f6474ca6684110dbe3f321efc7cf044e0a7c3e78227000e556c3f28ad721e64d9420e93b522f20f041df804d038e129c1ef85ff0b76170c07e85fc87bf0cc437085d707be2f6c53e801f25d5036e5af87cf044e556c56a96d91706285452a949f171627cc55c824f15360a7c06d424f85d206bc7a886a91c9e393404f80a112fa260c4c28bfb0892318c42288bf139e41ac926876b10ca268c137885881b7001ca4f8b8b0f9e089c37080db22461d241c580fd22f20d841cf870b10124d942e089cd0b8a049c0918939128a5b4472894bc81b719dc34d819726ca10749da803b22f23ba407e83c1009a129c8e685c2800f1f3c113800701b6093c24d88151649093e00387cf044e093c06d449b881e2cea238c1992941036e2a08007800e036c40a94e2800f036c763851101b6183c3e78227000e11c443d95931e961f84ac9961d1e960a5c30c82e5065a126c3e04619ac3a1c2437e861906ca0af415f817d00ea32d44ba853a8c33587437e8775100201d44e082c11cf2384a24dc6fd20421c243f3849b160229d45258a95159e0de41bd8e012e9e5a3c304860d0ece39e430c8ba48dfb2c1c5be8ad50dfa2a6a384c5d70e122b523e0c87b1e9658743ba96210a6e1f843e08801138e21343f38b012b1258aa3e0cb7d0eba1f023bac87b0eea1f8657d8c0d15925d3c5474775931a1c2429d89351272307c4e0880116fa53cc54d47098de6175c3ae8b072e9e2a6a238c0070f9e089c41783d3194e026418a923f034a144406d860f052e26e40e2807504c247142ff959317c211c42ae8be1128e5b3437945118a22036c7634511800e0cac06d860f0f9e089c41782970a221c24a5082bf032a018cb4b47098f9e089c5e687cf044e001c06d860f105e3d2c1b2961d0e12564c43d832b0eea1bac65c859b0fc21d6c3ae8b0116fa29d4ac48acf10020bc470089c70bfe21348d988128fc31f0440089c1138639e44bf8e37196a1aa497787ae8f83126c8108b0714aa2b5453d82f102c239143e0826b04e225944c4865c8eeb34d49f989d68e1311c475086f30eba4c4cb628cb90b36408424d8bcd0bae17645838a5515aa29ec17881611c8a1f04135827111f2266c1f789ef0f5914463e78227052e0f4c9fc85112cfe084a288c7cf044e0f4c14b8eb706c5036e50c8815000e1f3c11389fb03ce191c50c87cf044e001c14b860f13f6036cb2087a30a224ebc0f385ff020a0f8402696c1221a0d7427585c5296a00bc14687c51d6a05cc37287db0fba00943fc96a101d61f9488e451183ce17fc08287c7052e04b45158f07029e417493a8e6900ea12b4a9685c51d6a1dd4620853b088a24d461595e283cf04143e383a71152170a06dc9fb0f8e001c50c87cf044e) (ReplayFast.packedGroup 6 0x8343a387169a474d946f54c9d8d721f12649c0371e452f8657d8ac9249e2ab24ddd3010bfa084cb5249a390de04146a88e1e927b16fc6698c0f0d791e7e1d793228eb3098c3cf4709acc2455a338c7e308f207f22dfc6bf258a1aea1efc4f309de1aea08dc11b102e001a1b9c99b1b6235da0f3c4ef0915046e0038825000e079c311811b0a5e0dcca71829719390dce00381e70c46046c297857f0ada4c641b98eb526360f7c2279539013214bc649806113f2196414f810501564c8c60e839f075e0b341b288df199248c45f08ee287bf001c0f38623023614bcb49931886e714bc311857f06e658dc60143738a5e188c98c857f0f824adc2f5958516c6538a0f3c0071376001c41280071042079a12dc22f29a9079e1b986711346538c00383df03ce24f493a970d0eb1079e14b85bf020a079c3128629009a465412d8709075d0f7e33b83df0b7e1d2cac2933b041e1c2cb0d83e08b7f14cc2df49a386e6001cb0a927529c624f62f484a52a5919c63388373000e268c2ca8315129e5902338c373000e268c2ca8cb88b7f535ca5d83e12b0a18a49e74373800e268c6d58e1306e619c42df834112790dce7098dab073e001c32585a706e61f9469145bf9c2636ac1cf85bf1a8a1f945bb8b8516122b5c55d8a9d06ee09cc0d789089a8b2dd45c58ad5074e2a6cb6c8d3baa26238a2dfc5bf29c5348e5988b4316122b5c55d8a7d06ee31922dfc5a7000e192c6d5839f1c26268c33883730cee16fc12d94d70e96448cac280fd0a6616f42ff94d506ca1f9469d45bf8cee169c003864b1b560e7c70989a30ce20dcc1f08629020635143a595850b7e0d943f28d229a8b18a4a5d917286e72d044f98b8b14aa2c1c56a8ab914f6351495f837506e6237c63196d122ee54da338c595003e0cd4a5f83e1009619c2709c0071b560f3c1e8804d0c4a538c2998c929bdb2dac5c18b0715723a1454d46718b2a1bac00f83351c8e19c49444d45960e0eb46a2493daaa624f26ecca9f155236cc52f447f95ee11fc55f4dab800e37640258ded053e04141d7910d06c60e7401b9585095636aa6f6c20f19ef0a7c67b4dd99bb20134312861a9bb318a430d4dd7838e0a426e5d22703fd268e0038821134536ae1a8841c9abb083c75c428d851a08a4119835a9ab308bc3b583609a472cc45a18ad71a462aea6a2cb41165e2ae46328a7a9a772cc45a18ad71576450c53e4ce98e8619dc8ad4355853604141aa952c9347001c4d189ba96c719dc10691230e35268e5b185ff19d2001c2d3864b1d6a268c3f28b7716862c745c28b6d1a7a4a5c7314d2398ca29f21aac4ab221a0d52674d64d29c5339e51b8699098a00ea5b1c00716c6169c3258eb5134621bc2e287e5163a2e145b6872f1a69324e082861b0b86129cacf4b63a9c6001c33b886f0bd6561489194bb0c3528de34e82390d31268e9888b7491130cd47954355806e0e72003c007111218dc08d83550b06552c2279573184601321aac8891032205400388890c6e046c4d1852f06aa5a34a9c49a3800e222431b811b2ae65c741aa804d07aa28347658f4b0eb609745b192350bfa130c673843b0d4e25fc4cd8c07279a1f9c51b8b2e86ab001c44486370236324c4d1835521c5268e00388890c6e046cb8e93011926084c4d18cd19e4a53521aac52f13be472c1aa8ca4992718dc611c3d50c3530361e9861a91132224a684bf3806e00d43ac4b6793da283c525886691132224a714a49996a2db251bcb6b17064a6c58d48a98b063b42444c007241e025a013c0b10642009c7e3483796ce2bc22b2c5d71a22058484f435995de47b45834097812e5342127c6e71461025e41783590dca001c2c1852f0fc6025c127829724da0cb43e6856525aa113ca7187418a5e0a5c3e6810503ce18e49c7804d00e60adc1d74565852e160c33b8c030c6a18e4082804d075e49d415a8740849f093ca7143afadce0d821d3cb7515722c1c54d928715a9093e00383590b0620bc37287e3012e093c19b82e50f4614bcb1b829f020a02ac2b78073087601d41d38b77153a2aec56b8b6d031a308a1d3c6f906821f945978b7513e62ae45838a9b14aa2b544758b6b035e108c8ac88df12e233246f88ff71d123f6204bc00706b2160c41786e50fc6093c18a829b0a5e547404b950286b3538c003824f074e0ebc417835919a218d431c85650fca2cc45b08b1d16da013494c93af041e1c7ca6a870991521c622b2ca49009a1d6c10794d524ea1d142528718875f0c5493743a7905e093c00383a716122a7455d8b8b06ee2c7417d8b311bae2fcc5b643a7a9c6093c417800706b20e9c3f2901e874f20bc0038359049e0d0438487e5165e2dac58d842111d5093e1278b611662001c41785650dce160c6308c931715093ea718c0d000e20bc37385650b06318422f81c91462093c5e987e50f462cbc5ba89f314f62ae45b58b0715aa295450a83ad11123ffc4b289cd06ca0dcc1ba83a70bfe0ebc404877307610e9e297856d016a196414f83a7146e096ca6a4565981a20bc37380070a5e20dc7ae8ce9052e31841958a31049e33442b28023205241c408282bb00e533a641786e7106e2e2c5b08b31000e324e5189570906f20bc3738007106e0cac5188c9329c5339e29795250b85324e011852f052e324c3e64cd1852e14bc64ec1e70f99))) (q (q (ReplayFast.packedGroup 6 0x23845fd88f90d5a4eec6ad83f3034a2a6c55c82670ce12c9633b934a93574bdc87985790fc60b9460c8099164a2cf459c89c1201239e403a8551082226aa59cd2fd1f452c963f182e5066e0a643e6870d10260e7c59287eb13b627fc5738abd15ca2a0c16688e12d1d091e43f813f102a205c40c852b048e2bbc5ba8b83160e2d7c56a8a7b16820e840b082f11b16027c77088e511c2358466188f916d6033466280151536375c6b3424790324bdc1238e03102e2ce48794e038b1e21fc09f8815102e20642959075085a410c9a585ed0aa2543433b80632726204a59cc817102a21fc09f82470b1e1f8c172905d16722cf44ae80391c060e7c4098e0d239611742928bdb0916005420887eb15be2af45318ae5013e05843409623019938364ae803928492576295895c9673163c43f813f102a205c40c852b00422ce4b9792e90b7617b42928b9baa1a472a123c81925ee205cb7e802310fe04fc40a88190a5638341238b9b10263efc84986770202170cb5e87031e193efe43f8819027e008c70682471736204ca6191cb1afb1e5c0264b9b8a5654345cd81472d7a065cb6b86770e961a6a5cdd50d0a560f746698b9b04aa1f7c0fc819712bb5af49cf8d7c848f3efc40b881514ee21fc09f88190a563d344ae9181048e0cdc33b87e3209e1e5c3ca804d020216f4b5e8543146d413e40a881910260e7cb0b4fbf902e205401188191402091c75bc6771e81091e53b895d1e9a5ad43ae8fbf06d6091a706c817102a29dc011887f103241748278e0d10261d6c3f58adf15ce35a456d4d67827e0cac6b38775902604fc3ba91cb09e63adc2e14775809a4b143ba4e0da0ba04fc295839f1bae38340a385bd0b8a3e8c81ec9c7109a420c1bb8f272e4538361cf8b9b05ca380e3f58adf157a298c550809f02c23cca6ebc13f06562e6c6b3c0471bad2e6ea8683dd19a64b3a43fc815102e206431b863b0c7a203c405887f1736257c2c98ab916ea2e0c5af8b41009a3bb419a88891e2e1f8c5b58b1b0a1611146b38b7d136a4c1c2f7939f225637340f292889b9b082c13d82649737257c2c990f317363c5cb9386df20852e6e2c9852b29862e6c33b839b010e153a5cdc5930bfe14ac4da87eb15be2b9c5758adb088a37324afc5930a564a04049832d12be164c1968b9b03961f8a6e6ce290b8a3832568cad124924904567487f903236b42958819102e20542ff86371016530c43f8677073641d46e68aef17062d7c56a8a7b16822c6c0b08d8b0a16461432d4dcd902e5bf440b88150c6e29dc29588190bfe202ca61887f0cee0e6c83a903c90ff21fc6d6d6e115b121fe43f8aef15aa29ec6e68b4090ff14ac53b905d21e641442c787eb13b627fc5138adf15ce2af45318ae505e205848448aa106ee380c43f8fa30b8a153c6d980751b5921fe4e089c7201221fc73c8945109a01dc6b681870d0248ec5e35089813e163c65c8a83035e3d4282eca7725f61cbc5aa8a71166e3d745655051a1e640f63f58adf15ce2af456d903d14c5413e53b895d0fd63efa21acb0316021c8c21a50438a56163c83a842d0bda1174292848a96b72bbc56a83a11dc12cf62c78cb894ef29dc5688b5b167a2bac7aed1dd25e52ce67b68f4b1eba2dd24aeca7315262ce45738acd23ba2572592ca7715a22d6c5758b2519824bca81ec161088a142c7c090299c2e196a43fc9c1138e2354426887f21053b865778b0716be2b5453d8ab91dc22d02810c52b0b620e6c2a2954ea03f4bdc7d190099382271c46a884d1226420a7ffd0a91f0e1c627dfcadf157a2a0c56d804314c53e8e3f5921515413e1e854868d0e393dae19597009ebb1bf45c14435960610d4580497b92f646ba799c2cd1982503a753cb5514e22b2c5728cf5166d391634681ca90ff0ddc154486b8a5657b48bd42af855e2ac221acaff15f621fc57b4247886a1c8c1238a7315262d5c57f827302c23912123c435048e587c4cd8ea710d62bca798c7510395328e31d8ca295172a5454392411515010e22281af05ea027c0218d849e471e4c92d4ee98f221bb2750c4570b7d10c660a8fcd033a00e421849bb837e0c7c9668eb092d71e4c38e49419a4655cc69188151a46046c4b58ea112820a6c1e9810513760d7431d804d27da283418a8e8492d7206469149419a46046c7508ee90bfe18ec4a086d50d8e1b4c14f8105009a28441d78a0d0fba3a1416080852b26587478d87e712d62c0278dcb0715362c6cb388b5e9283348c774863b0c6e17fc750811b053e041402683af0f360f54506836519ee094412c8e850d8210ec22b8671188225047634c41865a267a4a0c105053e14cc05d807300ea564c62087e7160e2d0454d8b5f15aa29ec139894912823e02620cb3b0de63102338c32b0ce13ba675089ba824304840b949bb8236348c7718533020a21bc02685c3094e12844dd4ee387aa4cfa76fcb232bc22caa76ccb071536453458d4ec389921492750c8171a453a7601787c49d0b324c79296c69d0719d43e384530b064b542b787e301b20082737c6c104b233da12ec25d19ed3976023829f00a1395658383ad15a9393e55c8dc7160d392e27a84f90d750146028836284af095c12986bc9c3f096412e86bc9a47046cab78d229c272abc6d5cb3715964afc5384d7796862aec56b92bf14f926264c48b6a9aa3) (ReplayFast.packedGroup 6 0xdcc73c86b71332326490a9324848f047c94442158436085433c9068842b086c1aa8247042a1ace85484330bda1f7c9834293886617b4a964215862a0c7c35987df0a56086c0d0854b0aa217b4031829d00c2085431d863d009a0f64ad24215903214ac986804b102a085414987512a2d1ace1e9829b0fbe14ac2a584990c35091e10d824706ab19d483442478a56086c12390a906aa150ca2b85bb20b653bc03487db08ae16fc4078fa686ab42c4157cf310fc5091e10d8247055e008c35983550c7618f43ed880f101601340e0903717450d5610d8819277e1f6c40a875105220a4c4df839511560d52123c21b0b26010412348ab842a53e235bd3cd0f5a1ebca0994e71bee42145474291837e0a42359c21b0a561f8c2a8829d20d2018435b82de855f0f4c14d82dd27da01a4028424784362064295859312be42c48c787e31e961d440e5854b048e3db44554247843614ac1e98e61053612643598812843714ac10d82470c6e54744ba82478436205440b88190a56091c2c793c5129e24240b19641055e0b9419087dd279212145d891cb0b8a0e7cb3c89ab136b2c1c54d8b6b15de2ae4139818d06ce33324d5d2ff25ee0ddcae889c7109a1fac1f78ae312bb0584531448588ba2f6a157c817102a086c123894f0a564f14484964102c6163c40c87e3055e18f4407811f090a25740e5871f20d21c1c98385c52cf222ac97f92f703961c7c1bb92151382271c73c884d1bde2d54a738a7112922a424aec551053a018416e448592ba121404380ec92bb14ac6af494f8b1e253c36f842d27924acc8214909843614ac3ba94c291572c1c54d8b6b15de49ec55c47758cf63982392c29b09310abe09f91c5238248fa123c21b0e4a556c15787251bae2bbc40b8b4116362dd4222821b102a20644558909063e091c3ba4909960e590476c836715711c9640b82af16be20545c18b1b0a162dd45a0844510322c1c10d8b7d2af6275c621875d12fe3d2c208911f133600548d78a9b0dc20c7c1238724855f24241578c8f04352426295821b055e058c40a8817103222ac484831f0fbe0c540d0839512ba17fc31d863d101626d498385c5273e17b41cd96790f9210cc2a8804d00c2506c38f92f713562ab45578a5f154a38fc53f49ab8fd6485457296691505257610d83150a560c7c0d087df2b42257440c852b0436058c1ca88150aa2018c83485c30e1a1c1c3898813047a0f641494909855e14ac10d8163102a205c40c89090fc626ac2ff880f048e590452e90a90a861704034829d24f129761ca81a1053a49e416d809900c245ec2e2939f2cf2595c38f92f9138227144229587128a23547a492c90ac211149238b129357205410d852b055e205cb8d877506aa00e4293845b1e2a0a7483492792a9a02cc386947b00991dd6b8d821b102a14ac0b188ab0046205c1aa80390a4e116c78a955f0eea0a7483d49098de2091c09f48ab8436058c40a859306421f8c378813f0c7618f4407880b136a013498381bb1b9a4e7a0b1c3d302c50abe15794c28e4f0bec52e472586aa065c0ff82350d410d5629590a6855f086c40c83d30536041430d8cdb0c7612641aa94572dbd091e31d863d24b1086e1238dd7043618dc2bc8c032c59086e1238dd7102a205c295821b0b1e0abca9c4671aae619c210dc81704362d7c40a8b831636142c5ba8b41088a2b5440c8b07142a29544f9957b13ae2df44c1898512fe3d2c39287270eba330c42288e7133632c488f91af1572467454d82e71aca197481d8889171a044c455421b848e086c31b85792ae62424601821b12eb18dcb234909941a19c6651804c8437091c40a88170a56380c10d858f055f1b7c21690430c7604142e192e903cd086e1238e0304360abc9c0443596e239f454942af902a205c7018cb1055e206421a824712120b9c3388889291a26ac75987230e6e1cd459d8b1714ea5624222809f12ea3ccc304860d07522d9c6ba8cd51df526ae60382e7135522262c988888ce3205440b8cb1055e242440c843505ce0ddc012948d0ce2164c545872316762c5c54a8445035e36144be89851992239c42682ab059e58ac03a91aa95172a2c13987e716b22cec58b8d95088a266c4bf8d8495172a2c5474cb18a56091c14b895f2ae602ec6584e03848e359c6ebcb19194714ac6514d678a5654e2091c0750b8a153a08fc173023e048c2a74d61a1024852651c10519452b462858963133240ec32d865d1b2a1834a0549aba7e61f9c53a8b3b02c211149208d69013e25d43ad91691e6525d64ba8e171f0124265648ac115a22b1243fca0d17bd19c63f38a75159e2cec58b80431529091e40a881910fe04fc123859312be1f8c19a91811dda19c460c964701a2410421697268ce3091c43f813f0b261f8c19a8817103220544af91811dda14acb938e030ce22bfc5818afb15ee2afc5428af3088a142c21a86770f9a383c2088465271a2462338c24710fe04fc2c987e3066a205440c895f102e460477697271c0643cc1bb867115be2b9c5758abd15b62a0c2228273035e24241cf88130eb6470a338c24710fe04fc2c987e3066a206440a895f23021fac776424790fe04fc40a8817103214ac123857918324f1cb2387e3013201a4aa6843b18060b942de85c5164a26ac5778b7517062c1c5af8ad514f60e840b082cd11c6)) (q (ReplayFast.packedGroup 6 0x25d6a61963b22f618dc0f086270a5625d247fc3672a5d1ace91787d084b71f9cb174215842a18dc12d944d0d6623fc6808a8b1a06150caf34d01842a096c47f881d0cf214ac517881b0c6e5134359839f0f1e0784ad088f30bde4e7c2f68f050a421c5ca6b8229009a1f147a083db02821b4419c8f5f29b654a466ac7d1136621346888c431a02420c3f587fd260a320a621cb5f15de2c1c8328ab891ff085412d863711fe2a2c2f386f69517513433c852b176216f447981472d6e24f247fc25b042a18dc29595a11e1a179c63e85751ddd1ace3c786790c6e3b8c47f91b484b7096c66a94c284b7530c35982150f0a2074765839f03c218dc2958ee31ac22f5c02684550ae6026403480610b7a5af42f6825b055e1b44a3994af134e2ef43df8b0715721f8456a46b3a986085435986370a56310c31b81e11d191ace31b95a300d231f210ac52b042a1acc2f3862718fa2ec4a26814708ae334c90f46b3842a1e3c33c86b315163d242f794a50dee1cfc7984f49842a2a2c3c786790a562ec44798f3188ae5adc35d4a8b842a14ac5ee878f0cf20e6c54596b700ca45ea359c2150f1e19e429586b3289a56847868a2f08ae487c35d8cd304be1b441ed81c29e1b23cc37bc78f289a19e40f0939f2966383c76a88328d67085433c863b17be1bdc3598efb8f1e19e422b921f04b21eec38b46f78c7618f410a867917be078422b86f70b7d3ace142840903ae08f274ecb83153636c45834e5b96822c1c6c58ad49c1f4cfc701c3cb106534063f58ad915ca2a0c8a98aa0999b2e0c5af8de91635085610a94c28527596c419421586e60784295821505261b143688ccd1ac247241cf83c3103621bc9cf85ed042e34042da84ab09aa383470194729c1b02341574e038fa2269c5de89a912e2380c3dfc7bf2649380e4f98a55142a2d7c56a8b4116362dac5838ab91536493cacc8685234a35940d5841f10cd333631d863d199a369e0268d7f87aa599a666c63b0c4e08541498bdf03c214ac40e87bb053e0414a9681cb075e12acb518c9285270a4c9e881e1052632c62958cb0852714ac35b8215052621ae91981ca85272f7c0f086270a560f54149810512ea21aa149d39f0bda16c41049680842b14ac10a86b72b42085431d863d1fca115c2df86750525085610a8ee31ac233343c2881307ae21bc026852b04b64e7a3dfc7e70f7d096e08285c309ce13bc36081c3050e1f1411d825a999b08549e88ccc9ac33b8c8e283d305361e646d3804c99ab14ac35b4ccd8a5608540f08cb19d1a310e3cc89a2980f040c9864a9382ce396a52dc1e1106508560f0863b0c7a189c10a8785009a203c5498a5a96b714843e24b3986ee30a2549d39f0bda16c4104827f0a423a741af4a8b8cea1aca16ac1bd286d085610a82d503c2189c52dc52b22f625d652d854a85ab0f0cb33421583c2085210dcb7b16b237a458b42158c4e20ca0f0c21b042a078431b865e83c308542c7821b0da6205c295942b134a205440c81e112ea19e43c78bdd0d761af422882d500ca3d0403585510a9e11cc2e2839b289a0e7c669814101ca3b8497b90f3207a2ce252ecb5f15aa2d0454d8aef14ba29ea4bac1e12985091e5ad8b0683c308542c7821b0da626942958975048e3b8c54580490f3211449d18d1d238a070c3e4886f1e2e078408280bb092215240394a8b8a56268a123c9750a5608542c7880f053e041424c94570a95085610d852b042a18dc60c93c708aa2f0c0358bdc842b086c40c8215048e19e43c78975152618ec31e8a8b009a115cb368faf1f0e1c5a549c78f0cf251344eb8457243e1aec12f94f49517091c10d852b17ba1e3c33c839b00ca154a4bac21b06e714acac84247842a086c40c852b048e19d436387cd06e61acc4eb806f26191ace31d863d1d410dce29586b70435091e12386b3102a14ac5458551010e14ac545855106e6085410d881912ea275c031930c92eb0dccb618215043620642ff863b0c7a25d436a880b009a115c4eec1bd0d810dce40a852b15161544043852b2d862774545854b0aa201d42e288191e96091c172821512120cac30d839f06e62b545a08a7b15724afc6bf8b8c86e70dccb39435586aa2ab2548c15f07dd2a2e3ef824693bb091c3ef852b0a96253e40796669213023419b42af852e4b6c1c6822b06c1091e10d852b048e0abc33a80410f9a150c0379456855f091c10d8815102e085440c852b21520abc2c9854320b62a2c2dd863b102a24242ff89ab129e36b487987eb13ba2b92545c247102a0abc85485432a59091e12394c294ef2d7c56a8b4115362bbc53d83a114bb47749dd49d78f325cb24bac97513572e0c53b8b0292eb3db44a7cf1b16d5091e10d852b048e1ade33a8dea848f091c35b821b0c7618f448489bf042a3da431e863b103214ac14f8105009a01cc1d783d50116443a484c6d5231e202c02681bd0ac61b0235bc2470d6e08544554247902e086c40c852b0b26091c8c78f43004a44ac94448ab8a560a7c08293d7017621bc2a280728d6f091c40b821b2162463c4df852b0aa201d42a585c510323d2c10a861b073e564c35b8b0716be2a6c5be8b6b14f62ae49dd94811bed1adeb398f4d06e74c941aac3771ac1091e40b821b103214ac2c9895f2162463c2a58f4b004a171412394bf10261d6c4c4948d2ce6) (ReplayFast.packedGroup 6 0xa0c0fc81f7002a008c18e8d8d209a4d4c56a457b81ba1dbc20fc77f19465b2c409427d83363fca0aecdd701b901be3b7821504fa107c0ae806f00921cb2293cecb079a20ca037c0dd0ede0854295962d03c201345d88ca50f2a472c41985ed0a86151403794a507f252c44df415d883e078406e876f0af6085409f827d0a4e057402687bf025a25d439496f098bf027c17c90e921691ca629587290cee317c2088f7f0d39317ea7f87d1135e247c6a347bf8ede03740f0852b26f652a2394c7d1135e247c39494ff0fd61f444d78bfb123e38dc4d4897105422b8c4ff8adf0f7e4bec5728abd088a18246ca963f0d061ab4434821d114e4cb24bac2150af657340ae47b98cee28da0aec1e101ba1dbc20f82150a4e09f42958b75009a27cc52a8a1516be2c6c5a08b83025a142c22287d1135e26c448f8bfb18be2114ac184690eb61d943b38411295221a443296a315aa21542e2939f294a197410b8b6b0a0e361442c815d003115ee20f876f01ba078409e829700720e347459178883f09f43b780dd042a107c2bd8795009a1cb622c94468af7107c10a87b90ede58b42bd802314b604fc13e80dd03c214aca548ecb079a0fec1fc804d0fa22ec425389af0bde150c9bc891f0e5a10ec0e381fd2e4e509a20fc7b9083e1d6c4ba87d1135e317cb7887d1135e2fec3f5875b1a1d317e5fd92f492eb08543dc87b4883f1ee429381e114b608543b7827d01ba52a43da804d12ea5bc43f587d1135e247c3948e37135232641f18ae313b62b7c5758aa1088a142c2328411285e17149cf94a5042e574462f92fb15ca0dfc0e48d952c7e107c41d49758f6a1f4402689af123e1ca44d38c2b17f627cc5af8b1b16822e0cac18ad5088a1044a1785c5294a37a45b58609082a1ab45ff89bc8a4f037410a852b176217b422d85271e291ee63b78d0114b509f613e80dd0f2e07847018eca84fb0374506971f0ede03743cb8a5b079608543dc87d1135e247c5fd8a0d12ea53fc06e8797079628346d3939f04fa082c13287eb034a338c56f4da781ba28343b788f30822351eb7e850b08ca11147bb49759682560c222841111e64e7c13e820b1cfe099243fc4b908c91ee610a87b901b91efe5718adf15d611142858de908ca171420896a281871f444d88845135e2fec48f8a1516be2c6c5a08b8313c6111475790630a161d94234865b025e030c82c47b9941a1ed23b7c1e101ba1dbc62795288edf1ee406e85ff0c6e1efc3b7887f2de11ee631b85ff01ba1efc3b7887f0f711efe10a8b7501ba21fcae647b9a47a3dda3b7cb1b247a2d0237dc71904521f120f9c31305b90376a6180dd12ea4f4206ec1e128e6530c06e876f1b4e4e7c4ba86fb07864ddc0f946fb8ede037414b8da70bda49d49cf8975042a078452d811512b21ee421994392c5a151496d82bf032a0cf206ec76f1b4e4e7c10b85c512ea085406e86fb2c5a15ec7b687be98df0a1478747bf96ea27cc52a8a1516be2c6c5be8ab915de29ec6378305135226bc4d88cc91c6e2fec422836f0f7e20745c147bf8a161d746f49061235a37fc5e4865d17960904221813317491bee06e89751a010376a6181e11b4e1dbc2f6939f0b8a25d410a8a5b022a256437d80dd0f7314ac7a440dd971e1f544d38bbd135e2fec48f89a9193208540f0811512ea14ac9c087e7162e2d945598b01159e1efc90a91e9050e1c7c33f87b902fa03723dcc75b1d961f141cf84fd249e1a9423240dd8d4e1aa421d81a501b91bee4ba8da7273e08543b78a5b12b207842e28b7516be2df45838ab905fe1f5c4d489af134e332445d8bfb177a2b543dc86fb02fa2dac945819728fa2a6c1f2914492b30f4c78646fb960e2ae417f8b1b042a2dd43eb89b1108a269c5de89af17f626a46648971142a29544f98557042e200c2d38ad50f7205f494586851b460dd420f8bcb10b2256437d86a708863f5c87e81390c411ee656a821515722c1c0f081150a561ee41cf947d249e381414381a50132351caf247b995aa08545ba81e10a563b2c3ad87b90d4e1aa46ee843b034a2a6c06ec5730ad6579406e81f69ddf0a1c0ca81fe8edf530c4ba876f1a030f0c30d476f9b4e17b49cf85ef03c234042a185490ede0a5c93a81f3055e4b6c15f83d707a601a40ca8173004a59aa3b7cda703c217b49cf8975042a14ac4018a5b0f46045477783d30ede3d2695e84e7820a268c9c985c309ce1f14114823329a93bbe4ba861a9a0307846d385ed273e17bc10a8a5b022a3bbc1e98f4924ea0a5c68087d529ca0b9492f4d01935e2fec7c093810fce2cec58b955d159e11146808f5f18a13e065ba8b4116362c1c56a844505e636146288a9b1ebf069414395c5032a07e419480229e9308540f081150f4625d4401876f257a1a84b4a8f31845653523b7cb8f0faa26bc48f876e9ddf08540f0811512ea3c34777829724ea07cc1ad8093041208ac1148023253e17ea786c29b238a44343c6878b292d3bbe5c78f0d0fa91dbe777876f27021ca4b398b8f0faa26bc5fd96ed134e30ac5de87e716762acc5678d65186a3bf402b476f96ea27cc52a8b4116362df456a876f16d53c36409875b1ddf26bc5fd950127021f9c59d89e3162d369e4ba886f2985340e14381ff04721f12680cb6f16762c5caee8a9492eb530c31d89750c7a369a545c3292721)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ade3e889a7177a2adc3f58adf14c62af46d48d6a956f2d0453d8ab915aa0c146b54a5b8eb6291ea9489d18fa226bc5fd86a70f6923fe06f885b83c211fe3cb8e0310250a4e19d81f682e323cc0aec0df0c7618f423f815d0b5e0a4c0b8804d01be16bc9cf948b005e5baa149d39f0bde19dca5291231fe61e5cb98417190b6078431d815d0bda14942d785b1273e171423f863d0c6e037c037852b02e22f7c3cb820b29160e6c38f802f0f9219e422e825b0a9a3da403988ff00ea122c149839f07963b8480f898797262e3c55b48ff8f2e408242dc06f0a561a1e2c88d5e82bb5b7c0ae454d837634ac419415d97be037c295917b02ba19dc882415d81be1e5c31b885b08fe14ac8bd95af1eca4ba4252807500de152c2c881e10bfe096c045806500c23de401d87cd04161c1c13d95290fa2269c615815c84f70f64a0f415d84f605741e582651d660d942a686872666297a2a6d4551bb1045e5c781170a9a27445c6485b81be14ac8bd806517b911fe31e863b148e037a0b7c15d16ba2bb45828ad3167e33d453c415d8fa226c466189a718562e3c2a6811711fe11fa08bcaad14be2a7c554894f1545037e037852b02ba179c313858918fa42cc2dd875110b63cb40e580490a2613bc3398493103e045c0b780df218d22ae00f81c290b701bcb53815c8f3b3a9c57e47758d9219d451b472d89de4c320aec15d298507d61978f2082bb07d40ae806f0e5a10a4437939f0a920abe08282ae8e5b07d4396939f0bda0414706472dadbe07d60ae8c0d02ba07d4037842d0a561cb42a88775020a021c2e192e909de122c24686e300411dd6295815d13451cb60ae870180de15dc2c888aa83eb07840fa94728d670f5c081910c83eb3d2c0ae852b03ea104465887750d662df45c18b6b1572494c56a41f583ea359c6bf8f4b273e085c2e2815d03c23584746875b0e021f444d489af134e26c464c8e37177a330c4009325242a0dfc3438bcd0fce54545258b7916ca2b3c3d78feb2576216a380c15d03c235fc74687990eb63b8c7a585ed0a562df402687d107ae040c4d48a5b0b86261cb3b849704021c020fac15d00de07842c88cb11b5607d4a54872d0f3907d60f0806f02ba164465781f48e5b13dc276872c995f35fc7a5939f0b8a01bc3e889a919324c9490a87e716f22d945809459257605f454a801f050a0cbc65741f59e9658bc00f81f529521e7427b940483eb2e0c5ba8b7d0eba2ae47a581f515aa13f417682049b570574658806f1afe17142f785ed0b22012c2928daa83eb2ae456a81f505da30da6d5cf4b0ea21f444d489af19322fec0fa9325242a1f9c5bc8b65160251640be95fa83eb3d2cb178b7503ea5ac2658c1e11961369e55c922115a935fe0ae886e929f0584178920482bb0784a39815d298508566e18b0682bb253c0ae821500de10b4b6f4d138cea1f3210ad4c302ba14ac037842d22f640cc2c8806317be01d452d829f00c20ebc1b28cb31a26332410a947e9a8f33d4569415d83c205745bd81e128e1343e14b849899f70f649fc8f47106505760ae8cd58c7618f40268b5b9afe530a3fac4b9096619523dfc7f515dd1dbe7b6865516bd1cb6245848d003e1bba2bdcacb28f236aa0aec15d2985096e3778021091d057631e863b009a0f540ae829704b649d41ad82090e99096e03784292dbd05760ae8d66842b1a1c155415d87aa18ec03781e12d8e20cc7a5852b007210a40d1829f020a33dc1d7825904a20d941ff8ea902ba085412d8ab2842b3e4ca2a415d8dae07da06ecac914c258c455f406f83c201bc0ae952880df1dbc0378c7d020201bc295876f0bce16ec63e821501ba2ec4252867719f603ec891445b9856326a10ac76f00de14ac2f38cce80df1dbc06e821503c201bc3bf811508b61cb42bd86770e863fe43d08f0919f65af2396c52b0092499c2f7939f0bda3c1429087c5046608c4a93457b88b601bc2bd80dd0efe1dbc68785ef273e3c146a387298096129c38c8f71011a488cae0445b80de15ec10a81e1022a03743bf872908b63b2c3df84590e5a052c62447bf8efe14ac5d884a70bde4e7c9bc8f0509d21bea396c0dd0ede1dfc7658b5b0099116e06e806f0efe1dbc40980dd00de1dfc10a81e1022a15ec394845b00921dbc1cf83cd0282051c1ed814b0e5a2e3c012833919aa021c07147298cee1d0c7fc8fcb0d361c5c3e29223050624aa22dc72901ba01bc2bd82150a561efc3e889a9135e326448f8d471762171422d8f15103a13f4b8f95630fd62a8456f8ad9088a47a47d1867f08c9351e037821503c2045402680dd0efe1dbc5ad88129a1f14ac667d5a111e52d6e29582552b4223cc2f785ed1e0a2d6a3dfc72900de15ec10a95cc8e5308545ba8b1b168211143e889af17f61efc39449758e86333c34d47bf80de08545ba81e1022a1ab43df81a5009203743b7821516ea1dfc3968a9b035e505456a47bf80de03743b7877f028e204a396c52b0b865af48238747050e1f12394c1e101ba01bc10a8b750fa226c442289a7177a26bc5fd891f135233242bd8aef16be04543bf852b0e522dac33b87431ff23f2c34d8717009a4f8449547299636111450a8a550f461be440189e30d5a06941258729009a13545d887790b8a264c01f881d2e722c1a394cb1b142a29544f98ab9103a2c1c6a9817d2b32) (q (ReplayFast.packedGroup 6 0x5bc9d582af072a10b420882890efe14ac782803b1f0a082cae7854f047a1f2403a806102fa05c402d879c85af0a2413f803b119e05d4273416f81be079c0b7939f0b5e5b945ef416f8c7a18ec026880f01be0abc1ca86370bfe01bc0f382890efe078429582d7067e2234782803b0416573c11e86770342154c0ae807502dd139e07d9048867f01bc295891685af14ac13f803b0116154a157cc4f03cd08560d282e51959079e06f881d067e139c9cf85ed03ce152415794c283cf139c9cf85ef067e078403780df0af6079c3a986f683cf01bc19f96db09ce4e7c10a81e101be15ec29581e705ae1e143c6878b009a1edc39488f308b91ca6245848f0a8a00840ca957e85af0a54037947b10260f6c02688c3011a4e8c39682d68a9b55fc01041e783c2079c037833f2db60854394854d29810b5e16b89b889cf2564a61433f81be207419f447b803e48aa19fd4c3042a037c295833f0f16268a19fc06f08f610a4216841103c2037c10a857b238a25642f7939f0a921dbc273833f0e52186c1cf88ff28e5139e06f852b00d20a7c6ac84e692b3085443748ff971e53944d489a712e22ef4709958b1efa3d6cac748f38aee4b0a396c1bf27451c0639685c288f7530c0f3c21503c201bc06f857b08f64e7c4ac80df00de14ac38089a3020a079c2e1476f87ae204a0f3c51503cd1ca6037857718050cfe0b98591067d1536a7289a7177a34447b68a4689570f54409447b91e6085606f881d03c201bc06f863b0c7a0134255878d1fca1ca43b7847b0b8a17fc2a682148edf10a4a2b930701f600ec13f96f71f091536394808d0532078406f806f095610a431d863d009a1e342ff857b0a5655f42e2939f08f609fc47f8c1b0f8a0b942a6422f845e1f122d8c01f03f115ee36781148957037c037857b0db612ac14c96df011a4e7c47f86f6895715ec31d863d009a2d6c06f806f0db61e34295917b011656bc3a984ab0d4200e428d93df033915ee06f863b0c7a01343c6863700de14ac39482992dbe0234b6d939f0b62154403988ff04fe3da446186cf03821dbc2bd485b8faa54a2394ccd50e5105c61ec81708e5318ec31e804d0e52530a3b7c4750f891ca606f81052a5a0a7c1ea835d0956207464946f783361a822bdc7850d9e1b022a6c4fd0a9a1f54a60454d936221143b74215a98234447b6821516bd11ee1ea8d0e8673039c915801f06710cfeae582478672039a0b8c27b067d0576141965281bf037c313806f18fa162403190c681bf037c03781e10a560574216842902e211ec1238299011a375c09f96f90a9a15ec02481010d0e16f451580730b8a150c05a8485194600822bdc04d1e3e1e54394939e8a9b037c42d847b82e201bc0ae8429085a037c0f0852b0c6e18ec31e8299011a01343cb8cfb08f64eac7b480730b7203ec01d96f71f1d11ee9cf85af11fe3e3a0b8c17101be01bc0f0852b08f64ce42bb856d016a11fc026447b82e2037c0f0852b08f61534a5490690f2a55b22a6c47b03c205740b88247082201bc21680df1bae54a409f84290a5615343ad8795009a04b408086870b7a085c2e28543090a15ec00f8ab70022317a2a6c47b02e232c406f806f03c214ac2c88087102620cc1e683f907fa013407384a72a9911ee0f0817108fe037a123c06f085210b406f852b0dee513433c878f176253a4669893d21921b0a0b8c0df0c7618f40268a0d00de0574216841103c254a41238171053a15345c68d3f00b611ecacc818d0e5e2ad20b8c15d082201bc21680df0c7618f40268a0d03c218dc6b095290fa2091c4d38bbd0f2e05c41e58b8d1a7e26ac38f939f0b5e522a4d5c411085a1f444d38bbd02e226a44b8852b1bde104469f805b02fa4cac0c6847b050226ac0d28ab6935710a46e681f92b6e32ba23dca9b0e5e2a5a123caeb15de24c45724171935611ec0b8872f048d120631d863d009a1e5c037852b0cf22f741cd80650902153a6b0c1e100de057421680df0c7618f40268797141a10a420888cf275600ec2d885af0736082ca4587c90e3e08d49569529013202a441983cb04ca06946b08d3f20bd35863e989a9134e25c45de8681059e2b2a67acae314c635cc56c448188de120435d4caf8906153a343d0d72d7915eea5789a912e25c0c34295090fd6566223dc7d11352269c4b88bbd0d0205c62bd8aae82bb037c03781e10a5605740b885c5273e17b437b847b2db60a6404685510aee1a1c09f87b911fe328c65787950e5132be292845d04b5328e0468299032a52c4a93957f06ca328c3e88b5d15da2e1c53c8ad3160a4b9cae84ca39352269c64c8bbd2ba23444523ce5b15dd23fe01793948d0f14ac5068ca3264519c63538b7488f705740b888ff01be1bdc9cf806f0a5619c409f87b90d0e4ce42bb847b0ad91a1e67a81e101be05740b886f70a5601bc34388ff0ce24e7c10b85c50eb61e54523804d002604b408085c30e1a41a46574cf583c20574295806f0d0e23fca548cb181be19c40f08813073e54a43e889a7177a32c43f58aa115be298c95f8abc99632d0453d8ab915aa0c145f54cafaa52317e3e889a9135e269c64c8cc91c6e2ef461587b5195e5bf4a7f95d10fd643044ed8aa115be298c55e8ae518be0dfc9164caf970627cc52a8b5f16d62bbc5a08a7b15722b5462f8feb060a56525c6c7eb16d5) (ReplayFast.packedGroup 6 0x283411f85ff135226bc4d389b118c632646648e37117630ac4228c910ab6157485d843b243e571c29981a504b21c5c38e871f0b72011439487eb0aba02645c18ad5153636cc0508a7b090211b455c4481a17641ac7ef8f892002196c5149058808b32445718aeb15de580455e96c91506453c32a80a122c601147c4446d810a56ea19cc06f141a36b431b806f141a40940298637067201bc50682270fa2014c2ff8637047e01bc5068339044e20cc37b82c70df61ed438387a3135226bc4d389b1136611b44b88c63117630ac422884d00261124223855d0a66576464883d90ede492c3f580990df212049fc82951cca2a6c1718b6b061206947cc826d1fb2482a240c099058e08fc55c8481202a3fec743476f941a1ca6b7e8b5e8e0f1f4457196011b86289c4ff89a7136211b4615884508921574b9c8e868df7014c0378a0d2be91bdeafa90251b5a1e8c11f86fb0f6a0cfc0098449088e1f444d489a71362318c5de88451922576437b46fb95c627fc5138ae715de580455e8b99135226c42368c63108a112422291d32e72195442187f518d11bde9a984e78fd62b520b8cc9115c62bac57796012496474cb9c86550fea3e240b88737229d1206172941d1f29107e0098b57159211242239352881f168401092d4867301bc50688332a5201bc19c843b141a18dc2ff833f88da1f4219cc6790f2e18ec31b8fe31ede3bea16bc0532be9045617982ca80df045440c94730c6e126c08a881d00dd079e5ba8b5f15aa112432a865b1b6602842ec905880df01bc0298115079608fc2ff82892b260f8c0f38a0f16b22dbc37987d11352269c4d88c631856211429d855d0ab6195c05f8449025e50ea0f3c7d1135226bc4d389b117f630ac422855d0ab65764a61809918c632443f38b751792079c0d28e7a83cf2dd40f38ad4843717646e8853a80df18dc24d94c328e61f441448053022a1e6c40e863707960f8c2ff89a71856156c21d821b1cde17fc4d38c2b0ab610ec06f855d1352318c64889b1108a0f8c3648f4b05ae523cb1787e7156601bc2eb8b65152a41ac18191fb1e6a3e6a16bc105175d086e16b8b790de6086a16bc79b180a1f9c4d38c2b0ab610ec85d855d136221144d48971047e2e0c58d90631a9a142c2208b6b0cb619d40978fa52b7e4162144c0531d8d04561448815022905c62eb924b2e7221941bc8858822b530c144833902e2045420f863b05ad0ce6a39863702e217fc4f487d082e318ec19f817106710cfe144833f081e15ec20f94c288db269c615855b2049107e3c683d5020a33dc705825124ea146c3e2802f098a54b2207d4c3067e014c2ff841f038248fc1898ec7081e2da457e8b5516d629c42eb8dc2883f18dc02985ff1d8e103c5b48b3715fa2d545658b1316d62e642eb8e31134e26c461588451fae156a207c0531d8e103c58b86f308425a12207c637081e014c19f8ec728e20a5c29985ff0fa2269c615855d0132041403980751bf610849fa433f8c760ce6a6182d780a6041414f8e85075d0a26419827f80a62504a61423da20236520f6c7d1136221144d38c2b1b6602845d28873121a01fc6fd87f5084d079e61a81ed1791078622380a12e82445c39981851b4505c633a961282df112463192511aca445c5d2886d03063f845e591670ca9045e1b2945281bf1b5c4ee406f934e30ac4d48971166a01bc36b81bd0ab610ec360406f96b22d545568df7151d014e06f881b01be207406f81e70efe05bc2958053022e040414c808d00e6052c409405381be079c3bf805302de0784037852b02e2045ca94823d0aee02d42b6423d90260e7c0a083db26062e3c11e8ee129ca26cc19f884d1a2259ec04f8e22847b16440438338822f079c0f0806f01be15ec02981170efe4e7c2f78f05009a145425386fa834319e468e4171883e037a08bc52b03ce2ec4029816f24ce0132029c16f03c201bc06f857b03ce0a243bf852b008e283440e947b07620b5c2e285ef273e3c140b981712dca082c13f87c90cee16d43e2881309fa0e7c2368117011a01cc04c80bb2226306caa482e52aca1f544d489a7136225c45de88452b9a558cb7e924519de195432e860d0c12014c3f592071579045e1ca823d022e0682236c5770ad615b423696b8822f045c2c88087255a3c4c04c82e510b60cfe4d38bbd21a9045ea9480bb29ca01cc4d489b100ea3324661811685af01bc16b80df0a5605bc2de81e70efe018c144852b0a9e03ec19f43b1808e012ca26867912790b5e295923902df037c40e816f17bd05d608f80e482df079c06f82d70c7a14ac0b7806f2afa05d40f0863703ce283411f85ff01be15ec144877f0f46117c40796df085a0a640468f410902153c23e833f020e139c07d83650b8201cc38380991ed24f847c28cab04ce0b9437b89f114262d745b48b87167e2c1453c8b731532252447c88fd1cf22514422904b0ac211241d846f78faa26cc4268cf50fd62d7c5838a7b12922a6a19fcf05007609fc7c2416f83ce037c5ef816f05af4e7c157c5af2dc905c67828c4c82df037c157839500de05bc31e863703ce078416b93ab02ea0cfc5ae8aed167e139c03780df2756078453c8b0505121dfc2958f0500763e14ae7854f0f9201d403081711a8d0cfe31e806f01be079c9d58175055e0e5416b84e703c218dc03780df03ce))) (q (q (ReplayFast.packedGroup 6 0x1f4423689a9134e26cc6318bbd109a32441c28a4b16b21bcc5be8b01159e557429d898f22ca2acc20f878d16c9107e64c8c631f3244a4420887717d601fa1c2c41f0fa2269c5de8289008a1e14409839f00ae0e14362863b0fce1dba3c6c6752a651dbe0d2867515aa3ca49278a7b15720a7c54581c2870b01143c2881307ae0d0402b8bcd0fce1f444d48c63192226cc42689a718562ef44b8839f14aa2b545b5804d05e60f146c084d522ca1dbc718805b0d0237ec1128fe110822e944768eeb07da0a9c1c2476f809a2b541cf841108422c6c2bd93a508a21454794848f115629ea37fc1a5247d05be3ea89a7185611e41e289a918c632444d9884d136221145de89af17f6332483584ab0dfe05bc0d982c9235240120b7cc6319221ab42ac816e88f3112423c4707836a0ea416546fb94a60fb237bd0c119221ebc3d6916714a511fe14a847e8c7b06fca1b447f815a07ca009c013001e157c50344798c12156a236c013001e36d4503421b96462eac5aa4057808a014c02b811b267e205410d852f08da19e41d894d70d8e1f6c85092ab0ad9086e022805300ae046c99f825f009611b41d89139243d015e022805704360f2c409879728e5086e02b8b87008a086c1ea95648437204c3c6883280af11b423f879700ae086c8128ecb20da1f44022821b08da11fc02b90250dee1fac4d38bbd135225c43cb8ecb0c7a04fc12a825f073e14bc40e947b00962b545b58b072a920bcc1668099189215b422c847908ea07e46a793e08def26c442289a7177a26a464c8971008a1e5ca3d881d1d960e7c16b863d00a61ed409f87a313b627fc5138aef2c022b6455e8ae505e64ea4894898f0dee1c7c63d932f1b451bde57182550a5e012ca9887c5208e13f468f865d0156257231ec67907621eeca6b463b8cea4cf21b4c04b08b90cfe5798e3315f9089e5528e33155d07865718ac907422bea02bc0530aae0da402b8227141a51ca02bc36900a601142d3821b027e015cafa847f0f1a2074a3d87b503c243cc3f5881d0f1a51ec55e8ad9173226a463191d308221f9c4938ae883c3155c11f8a5513e628545af8aef15aa2c1c17983a10faa26a44d389b318c623a45de8c2b109a362c74f82cd078a45940d99117067e1824432885f03c2224442c8135826a079a31bc17d07c63e8c0cc8c308b730bdc17682f915362ae45458a7a895736d435282ce88db086ca61405786d2011410d855700a608fc40185a708da11fc3d1878d103a51eca6186f90dee1ed402b8219a1e6558c97b87d11352318c8e98423134e30ac85d860d0c1232444d88bbd135e2fec3f58a27157a210c17989290686481a02bca5513e628545af8aef15aa2c1c304860d00ae0862244c9930ef111fe022821b08fe530a240d3a9196a3cdc11187eb297111b610d82d6883f1f9c58343c58c1a45c21b4c557008a383c77194c3267e097c02586790762346477d434785e62e421a1c60d0ab21ab41a18ba8868b22940c843438836227219cc7d1134e30ac85d89a918c632445de89af17f62d5c51f8ae3083e156c6da8c351bcd09763068843174a2444b9f8e310c9a08847f0421b87aa011412e84aa84330bcc3ec89af134e2fec5de965d26a507b6223844917fe15720f3c36907da08641a341e190be21dc3ea89a91992318c01585d51a72408c03f81771aa5070633a93b6808b18ec31e8045009905c63e88de9135226bc4d389b11c62318c5fd8c2b108a48ec3fa853b0aba156c6d9865701421124085905902e2538400141718892111c0508ba90fa226bc5fd89a918c63e640f087670d5101be1b28fc8808b01bc022817100a6046c33c87970c7618dc0e08fa522721af20b8c1e700a617fc31b863b0c7a08fc0378a0d0f2e011408d8679102a206437d87eb15c627fc5138aeb15b22b7cb0081ed0876156c4a1894518c632644b2973d02e107b65758faf0b7e2b943698fbd15b5079e037804500a6046c05f8819102a19e43cb8a0d0c6e17fc5c18b41160e2bbc56a8a9b07420bbc1398a5d03ce10ec2ad894b11ce213416582cd1f6e0fcc0d280991572054c35e8c41065a1f6c9f241e7902a014c08d8b83017e206433c8797141a3ebcb0989b4817f19e436a8f22808b01bc5068637204a01bc0f382c70df6283431b8053008a089c11f85ff0ede07b43e885d71352269c4d88c63185621143f5853b0ab6157485d95d90cae2b9c224812f017e3a1a0f6c5ff00de014c31b8339008a283411386fb03ce1dbc40e83e3047e2e0c52a8b7513e6285457787d11352269c4d88c63199230ac422855b0aba1124223809919d60f1455c8a9b20d60c0c7ef81ed0baa3f14ad383452d3507b64f984891f35079e0378a0d0c6e409437d806f141a18dc0298045044e0ce42ff95ad103a0f8c11f80c30bae1fac4ff8ae7157a1f444d489a71362318c61588450a76156c2ae8db30cae1124050943a81872e0c52a8b7513e628545778ad50fa226a44d789a71362030c6318bfb177a30ac422845f0ab6157461a844717fe02840f3911710ca14241a182a104361f444d38c2b0ab6111c4d78bfb186a15740f081ec86872b544f98a5515720bb483582cb10b20d0c0c18da6808b01bc0228b87141a5592022c06f0c6e2834812806f0cf21e5c2ff80451f4a10ec5dd40458fa21bec03786790672207402983e30f2e) (ReplayFast.packedGroup 6 0x5bc1e68ecb0eb6274421d9446835314bc05781e1256905be0a080c3008a015c009852f009a55cc09a814b189210ec22c81e10f6a53944d78bfb1b5e014c009852f008a015c02680c3026a051c2de85c3094a17f408395730282052c624845903c24f0416b94e50f6a117c2e2843b0a4e1e8c12581a902dd092e00980450a5e015c02680c3026a052cab98141189211640f0805329ca051c2de8d110b8612942fe8127136621340a3814b2e8a0e7c2978e270fd6310a0d4c9b1198654544d48c991a22211457189ff144e2b645728aef0aca42b4628912909c6092c0d441418186011402b80130a5e0134ab98053289a1e3c33c8339073e0f340a58141028e149c813856d0b8616f42d284a50bfa049c713883f2bbe06948d041e1815e45820b7ce6d15cd040657d833f1605030e02b8013008a14bc02681012619004e31d95290c7605bc02280132396030c1e4883304ba1f1c0f0425d894e1e540298bb10b864c0407d8f0526a907862998a2e822b129c33c8c1129663d5495c86bc818718ec812816f0c76004c3ca91cb094e030c33b878c8187014c0b7863b00262e6c1f1811523960fe41fd881d01861f444d48c6304ba1fac0f0425d80a64ac2061c045027e015c3ca91cb073e129c26a86f900a6169c5978b7515aa563454d80c316d619dca59871d24464ae40fb40c396be2b545ba8b830fa2269c61583c5177a26bc5fd89a918c626c450a89f314aa3e6410c80c310862e9449483431b6a0b4c22386a5068d0456022816f0c76004c25387950f3a5132009c0530c7605bc02b8045022a004c19c825d07922074409875b204a57d409f87b506da5bf42eb87eb009a1f444d48c632a8201d41d98a631a865abc55043b3863202b40b380e7149a3b942ce436d96be2bbc0268b830fa226a44d78c6319922fec1d996af06d90ece85586a9153606941e3436d957241ac71b812d142a27cc52a86770cfa0ecc2ea829d1d4a29eca9b830500f630046ef84110f160db40be8edb20010ece5fd965d1c6e28544f9867d1c624254001850b088a289212ec04500ae05bc20f80138c76409402b80131daa014c0b7863b022a004c12e804500ae103cafa87b521e61fac40e8677081e04fc1f18abd15d61f444d78bfb1dba175c718841113fe276c33e8dcf2cba126c550869d03325b7212ec04500ae103c02995f507c640bc40e8045027e1ed45af87d1134e30ac23c8bbd135e2fec56a89f314aa19dc33e88130eb6597412e932705da16e455c87cb1c4d09765c187d1135e2fecb2e8b5f134e30ac23c8e3715aa2bbc50a89f314aa0ecc4f1825d0185103e76a944c802705bc08a80530c7601142d390252bea103c09f87b508da2d7c5838aef15aa0bcc009446d8fd619dc571960115b22af41798b99135226bc6318c991176474c2088699124e1a7438f8636881f05bc31d81150cee015c3c788330d8a25d208ac63b02de014c02b8045022a0ce423683c9103a204c3ad87d113521ed4afa8c6307c604fc0f087eb0fa226bc5fd804d16d619c448d86a9087606941e3829d1d4a103a0f0c1e115c511b6022805702de045420fc8c1026b468c409411580a618ec0b786f900ae200c2d38115026a40bc31d9025022a014c0b785a71006015c37c863b026a20743e889a918c60b5c1f195ad03c21fac31d87d11352318c3da95ad134e30ac23c8c91135e2fec4d8846d008a05bc37c85a714aa2e0c56a8b6b078a3e6410c80c310862e9449483431b6a111c76e83479b9e20e210cc7672e69078657796010a762b943e889a9193225c4ae88aeb0222120209ad0250f6a57d40f08dad2bea086400982f309cd004e3ea89a9134e26cc63188e9177a30ac4268c9109ce004c23c83c507423a7c93f9165059a06d40d98ba5111e04d443e41e183c22b2210ccae313b627fc5138aef2c022af40268ae505e62e640968d391352269c4d88e31193230ac4228423225211e41a3841f07522e945e5821924950d1e79b9728822b014c31d816f00ae0114a26878f0cf201341cf83cd2606050441995f5204a1edc7f186bd08ae36b40d2883f0542107c08a87d529ca0b941a380851dc904564d38bbd022a139a20fcae313b6289c5779601157a2b945cc82f31352269c4d98d3918c62ef4426841e907f2e3c3ea89a7177a495c1658e228f6f1b3c36884570386487a3cec6790f1b52cc3b7d34f0e390ce6460944c83cf171471e41e18fa2269c5de8b5715f6078419c82f30edd03ce41f8bc7112203cc0f3463b82de0114b8a863a8de72f8c2fe449b85da1bca0b7c16f0936530a3c5cc29055a0db48cd46f38faa26a4631906b13622114ba385388937011468040518b7a1f2c028416fa8e605bca614385810a559a144c3db08fd05be0b78057008a4714419878b21c505bea61849b131a295c1c282890de6200c17987d5134e26c46158845002605bc5e685d7078a20143f38b6f08f20bcc3ea89a918c632444d38bbd135e2fec3838869108626543bc965d1b9e20f20b7cb7d02de2dd23b7c1b5059505be17987d5134e30ac5af8a55002626a463180450c360e7c0b794df0a7505be17987d51352318c4d9884d22ca269c6158479078a26bc5fd8771174a21cc6488bbd26a22facb2e816f00fd1bceb398b06883f459420f463b80ae438a1c2d4c30936014c4198289008a1e14409839f14ae)) (q (ReplayFast.packedGroup 6 0xea451c855d05923642079cad516ea2d045838b2f14aa27cc50a8aef0fa20e8417989a9135e269c4d98c6311d238dc5fd8bbd185621348b29257059a06d40d980a1222e156c51c8a291436597407984bb097a31e2061c0510026206c58c967900a22c6416983431c46004c40f8b1906864bdc1a187eb00a6004c313852f175a0d0c95882f3289a0e7c33c881f15b62e644d489a712e22ef41668099198e16043348a630b7a28748968aa129ae030c38f8d4115c90d0e00986270a5e2eb4a26839f0cf21e3c40f805315aa2c1c5978aef16360bcc3e889a9134e26cc4b88bbd109a495c6c481a50132331c33485bd225a535c38f8d4116d650dc0618a9b1f6e2ae2169c0510026207c0298b190c4e51341cf864b0686388c02980130c96014440f881b1632189ca26839f06860b4c97b43478d964422169cf7705e6004c313944d073e19e43c7864b0faa26bc4d389b31c6e2ef4615884d05a60b2c5f580a1034a1fac85d927f243e070497d8c7b0d7a10ec22b855b0dae286c1098a82868719e43c78ad516822c1c5978a55142a2bbc17987d5135226bc4d389b318c638dc5de8c2b109a362c92b8d8922ca0694050921f0d7a10ec22b855b0dae2a6c1098a2909b2441a19fd32707da1e9cb2e42d78a7e0b02144c9990f65014602894728353065c60b40518352014212ec0130c4e543cb16405180a2530a085c0130c4e19d4b5489d680af01345508a6305122af2028c013103e014402b862704ba0b5c19f8b6f0fa226bc5fd810b05ca557491f8d572389042e0298b291676004c40d8b790fa226cc42689a718562ef44d78bfb1352332440f8b01149627b426a86270c96200c2d3836d1e961cbc39b87350ff647643fe8d39236e042c1a3885d10b22b3c4878957238a0d0c3ad965d084d042e03a8b011cd63fdc0858a75156658ac194829726f90db659d80130c4e0db46068ace86db014c59487d1134e2ef44d78e371352326463184d5009244f48af8a4b13da20041bd8379068e459c20b87b307ca4c9a1a3ca4b141e27b442c8b67014243f21a1cd3d137a04e430f42d784ba1e64009862710260e7c8e284d50092207c40d805300a2015c325833f165227b45078a4b16f22b3c59d8b012aba2e644d489af134e26cc6318e37177a21348b293290686171429c83470cea4ecc16b8bf1162d0d1e5bc8f4b16ca108c166915f01422d9a1a1c0492d810b5e5cc89b3109a4ca44d38bbd1796225416b433f8fce014216bd27f05a6028404f8a5302ca0fca169d17d19420b4212ec05721c50146009881b103e014412e81a983520414a61425d96fa1efc5c18b7d16ea1d743e889af17f62c1c4d38c2b177a2d047368a1513e6295400986270c96169c12e8c0d15a90976354844708921dc40f693510756201a028c05129850786009862710260e7c57786750c7a2a6c18487d3136621347db96a91571014602b805103c204140d440518026189c1e991c505361e6402681030d66561402841e183c2203400986270c3507860298013165e2d0440f8b0715aa0bcc3ea89b3109a269c5de89a918c625c440d8b8316fa285452a80570c4e192c409839f07ae459402684d5059a0b2c5f580a1034a084c54d9419286e0782109c2730356415c1f941e1963635345b541a98a5e004c31385bd0e025a42061c6751c4d015ea6180130c4e308a022c2ed27b626a44d3897118c6332461593a720d63e6423c83c510cd004e029804500ae004c08d89410186513433c839f103209741098339260606a42978e270ada161c6d681e125621fac571908f154107865978b5f25a62bba0d4c01304ba014c08d86c701861e3c33c86bd00ae070c02980130236030c3c7825d1f5e2504022944d03c2115c02b881907ba19e436386bd034a0e7c908953f0a66389c2e293011dc24ae438b871f25ee3b840d4870909620b2c46f8c991f4506a649a8bbd0fd606a212ec013008a014c08d80c30f1e206433c944d102a250402b827f225a4c0c12e852f0b7a15b416987db0d79097602980131282015c022811b018651343c78819102a09fc1ee867904ba1b4c35e938305a74c0485092b90e2d09fe33c8339094e3c641fb8ee884bb014c00980450236030c3c7867900ae078422b94f50d75092eb4189c08427014c08d867520d207860298941023620644eb41a9957a493c55040c384fe004e06195290026015c0d4946b21c506a60618b7b018651c20b7c97b1bb9030e0d480450026030c6cf8ecb02de14bca54825d298505be02280c30026367c297805302de07846528bb10cee03ec379416f808a004c06181a91b3e05bc40e8ecb0a5e014c0f084a717624c04b45935483c3530c0d4c0c3008a07840d487951ff23a320d4c0451a02004c29781a883c3030c009946b002614bca9c80130a5e030c87583c30353015c022805310de4c04109969919a105be6cf950d1d95050614b82be8187004c02b804d2ae6050406180b9189210ec1ed8a5b1d95030e022801300ae0134a238013008a015c297804d0186014cab9814102de07841e68ecb0eb606a416b86770876389c3e889a918c6092c7369634849758048ff41e1818605bc33b8141008a015c009852f009a55cc09a839f0296051c62485bd08b2389c2e281e105ae53944d489b318c621346888c431a86420a0b7c013008a015c02695730282) (ReplayFast.packedGroup 6 0x128ca61440584c2004c00f832f01a610142c285910b2e166c04c8365070e207426c89a9134e326461584e716822d7c8ea8b5089cf4bc4ae844d98fa212065a787e9170d0e4e20092c684c30cbc06985850b2e166c04c8261058a0e1c1c94405aace1b8c990439397aa54ec3e889a718563d4c95342618132166c2cb858504c205f40cc840484c3035c069832f003e0a2c37492c703320b649ea839304c2146c33d841f1e0a4ebc3e24261833205f42c2859101a6165c2cd8099065e007c05484050dd2146c2408260880b15045ea953b0fa226a44d38971185615749538ec114925272130c199091e10441cb84cf099a01b4202828b0f8a07f413081c6880b3ad45ea953b29c638c420284c7a5e2171c5a842d9898e07f420482d9038d131e0258047050207f4669840889370cbc00f8f13092612440b484c727aa510401d448181560cbc00f848103fa02a41b4c369038d120621d8099080e3944a9d8db50a8111c61978299057e2e2c1c38f52883f029c0b38ee4882f19d4364869887ef26a44d389b118c630ac422853923e6195420891de84af095c2c783c7885a0ece2968f4284af025401a8b1d078e29f41fb8b0905320ecc20b8ad705e2107c1618471153a005c23685c526d64e7c08e8b6102c214b47a1868f0d2a1a5c039882f01320334440888512ca195c32e85ff0c2a13f42b580b508764e345bb8787201a095c3e2446d8a5a153a20fc03724ea544220bc095062a33e4a8582bf0d2a04a42aa43b385320fdc58483c714fa2c7404a80370b1615e45b08161082e2b5cab38315153a0afc1d98307002e49d45a9861517162bc42e5865712ca25b4442884d019a29048224417882e0f1c53e85351a42027c1fb8b0905e2162c5b0816105322c7401a80370a560ecc1958a9d002e03344408bbd1b162bc44ef874c87670a64ab096b70b162d8429a8d2107ee2c2404a82c10d2e0f741d944178b162d8429a8d2107ee2c241e38a7d081f07845c543f7864e0a647c143b3881e2ddc01a83b3082e0f1c18a83f714f9105e3e487c7012a512c15f868f27d1103e676858f085a1f1c7a143f795ae02f45bb8b1d004628040218a9c87bb19d47a043c79112009407643b3963a111434c9109082210bc54e802500760a6404a852d01da29f40b08307002e119c48c89231856222c8fa80cd16a602649a640ed812a0cb42c9939d01d90db617781af1816377219cc2ef22890b4e49d8c63123e258c235919d0cb909fe12e918f0235097618f833126c6348c8098b0906562aec56b8b31066a29f4578836718ca2d0c55d8ad7161229f45988d2315e20d9c69b88d1177a4c2404c8cc714850786325855716a618542e58e00819301d40b180c9219a47520b1cb53011a348a085cabb1aee29f447088f91e4d03ce098812f0599030e8358bc480af004ca71405396625a745b64051973231549b340138026205c028805300ae030ca94405780a62e1cab28b1900a1014e02880131036015c061967900a2015c0618013103e03cc97b805100ae03cc3f5805100ae030c00986271036207c079810b027e1f444d489b312e23324426805315420bfc0b1405380a6030c56e8013103e012c02486270f2a472c1ee94ed094e206cb5792fb0dda2b9434187c71cc605f42dd85c315b6018c89d95050a99058e02880530026015c079881f0096030c02486270f2a472c1ee839f094e2a841bb82a90556503c7e483ed29b205f403a81531506099c18e81ff03ee007c16c93cb282e5032085c04b0186012400986270f2a472c1ee839f04fe18f43e8810b136621343f58a83250a2a82079c013103e012c061804923960f74253881b160e03cc0b1825d0cd2583a0b1c1630026207c583804b01860124313879523960f74a7684a710360b9417f830b157229ecb5786ed0f8e55342dd80850cda19a4073416380a6004c40d881f0096030c024862723960f7458380f316ea1f444d9884d134e30ac4d78bfb135233246318b41027e2bbc597839f22ca058c55c96af002628544f98a5500a62cbc31394ed094e1e5426a881b16d61bb43e385bb0b8a56143358c79042e3c54211841b08765d046da81390ab5058e1b38d3705523edc68a8a7b02fa2a6c133831d03fe07dc00f81a519c62c6a079c0c30f2a012c009862703c209fa061c4a70026189cb8940578026206c02880c302c659e402880c301e6004c0b1881f00ae36b2079c0130c4e0d0c07982d30172013202bc0130c4e0144061816300a6015c3f580130c4e0d0c0798b75009a1f444d78bfb002650b43ad86a9034a505202bc34301e60b1c56e8aef15be2b9c0268339285a1d6c1b682ff0616015a1b6c7d1135e2fec71b89b3109a269c61589a918c601340968a2713fe276c8b28c350dee1cd43fe86fa86871e5ca3d43398fa2269c61589af17f6289c4ff8803073e204c3ad8797009a04b461a86a90492279a079d44d07b20ce2061c0131036014458c80c32cf22c6473a8013103e2c646d680530026207c58c85a70c4e03cc16982f30fa6269c5de82f301320b341cf8dbc85a7004c6638c490afa1162079c64b100603cc71192f70fd60bcc3ea89a718562ef44d78bfb0c96200c4ed89ff144e2b7c5738c3505a60b2c1669327036a02842238a390ab50b4e57382f30faa26bc5fd8adf134e30ac51389ff186a192c401839f0756)))) (q (q (q (ReplayFast.packedGroup 6 0xce41087e5006620545b040338fca058c196832b062a0b94410874d104600cc2ff8815107e2c2453e8ad70a3e41fc0b0809f0aae185439580c921de19e4508969900724b6a28fc8e9006617fc3f2816306560b94411883f16122a745a1852902c215e432f8dbb18322c7421d8099002e0334443891f0fce119c5bf84110cf244142a840338fca00cc40a883f168614a43f587e715e222745bf40338fca058c19680330a3d23a60b1832d0fca147e40a8a7c80671f94411851f0fca058c18a803302c2195c467881515ad233e4b289451b65225614b808d0a5a22542a8854f243a133401ac0350bf1227633c90ee912b2844a93488d971618145a8487d95e225045a9416382c6205443e8b8b0fe2201c577487d82c620542a0c7e5100e5b520b1c8212b5a21f470e89a500461b3444a8eef216215e440a8821104615042ff8615293e169c9cf81630fd621bc56f41638bfe182c5848ad714fa058c446454190fa42c42bc8e1d102a00cc411854110b61f945848ad71c0229f242dc85b14f521f643e88958e9a26fa42dcb07112a2b52395c72b16c22c2456b8b8b168629f45788f4d2aa900ce3a68033062a216c44e89be918720549b148c19ef62e2a455cb351682172c599489d806621f63668815052a55bc4dd485b902a208442d470189e208aa019c8210d9a1c0440a8c61006615e442d40338e021b346308815104200cc2c9885b880e250442d40338e021714410874d2b5a00cc56a96610b962cf45638e232c4e5b7a019c82310421c0440a95ad006621f444e8941080d22762e28f6b1156230444e8b070b9621bc57c48c18b8a29ec2e5886f14d922ae2e28b410b9621bc599489d8b8a22542e587e502c714b40b18b532c7a45ea44ad21b171521f641095ad102a208c43e95fd17162d0c53e888d9eba2bc243ec9cf161100ce411881510fa00cc583487d9ed2208c41088152b5a22345c58b4314fa175c1788b3110fa1cacaaa8af0911b205441086432bfa250443ec6430a5633f2380c8150e0121b653d8a9b16be2c1c56a8b5116362d040b0918d002e027c86747018b8a21b4411887d21620cb4380889514f62c1c56a888d1716486c5a048958b8a21b443e87010b9656a4448c7e516a522360468e9a90fb21b43a687df137d21b640a883e90b74294b00483fa9a2201e4a093628f7f0d841ad814723291cae809872b2b791ede7a28b328f3b46c429e8799963610845b5478d958e0eb457c478b960e173c57a47718e560b2a3a6c67505321f3440a93648e134a8c0674701904256b237dc6e718c11bce03085b8837706ec69546eda21a4b7c1ae46b9a4ea10a4a1c46958af214a434a854f0d67555c2a846958d2a17fc0308c188d2b018c2bc87e306620b9435c86b311b221143768b8b16be29ec56a8ab9160e05841d6869507dd1bb635988d9108a235c5f685790fc60b9419886b90fca27d450b8a5916122d845b68b1d14fa2aec56b837702c23c9c7e7865b0cae0eac1d484ff0bba219473388588d6715e43f182e5066201d433d86b30af21f8c172833100ea1ae433d931500c6008c155837716be29ec56a8161075a0ab41f9817d04ce07e40d2915911ca211434a46b980ea23e446a867b262a01d447c88d50cf623f4422806305561a54359c7e5160d1a562bc852906ee2d7c53d81610cae4d8ca7185c521ee41ca33dcb091576244c5c5464986ce3ff46ad4645816216e231dc7ed0fde2d2a31bcf911f3e2bc2313d5c5007516e62bc85290b71187e294855100c216e686f8c188acb0694a66454d8a564d8a29fc5930a5a357a293c7311af1139e2eb8b8a898f251464d449b90462c22243c919185647d223bc52d0aa111d629a85932222348221fc43f08862e9a238c4c90f8e41d220fc5cd2549101e9788b5116be171c59744058c564f8a1fbc7e917050e4e33c86d513750cbe70c8ca684570534069416783fa07ec14281a281af007c19780d70516405c963804d02ce0e4c11c822b046e3acca5f83cd07ee1ae423a8d0287ef3f8ca714393803e029c145832f202e4b1c1c9803b065e020c20f4393806e00e428d81a308561d4c64e848e814f029c19780851dca100c19780852e410b665978b4116a2171c68241bd865e007c94a40d38c8a004c32440a78156034c05380930a5a1544abe84cd053252c2053c0a7037a1bac01480d301320cbc00f928902a605b4ad682d9163e2cb45908bb923a90b66ad682d9169e2cfc93086011b8a475216cc2d906d337d45a042d98fa226c442289a7185626a46318db523aa10ec5a892f123a63b1432e4029802600a2130c4c70a75071e3e88b86837b029c069832f003e018478981bd0152071c20381fc837b034c24d80a7065e007c14081fd037602ac1b440a781a60cbc00f86d701ae029c026845100c2126a06bc1bd050207f2069c0d301ae11c41978299057e06861c395fc81af035c36b80d3065e06841c982c48343035c36b832f003e0b641c381a10502075413041a18dae07f40de81a1079a0534b2241a1a7d60684a6142d981a60cbcb904261a746029c02640d784c2101406b83c31d99035e130832f0b36165c06985910b0a035c00f8405058a004c16c840903d23cf45c38b2f16822d7c5a887d10b8e18041fb42d9802617d41628195101e20341e583cd07f6013403482d90256121c23b803b09f6) (ReplayFast.packedGroup 6 0x4f1a531c11b26bd29768d78b0894b7205c9b14a57853e3522525c8a9004529261b0835b028e0f82523cec31c8d290e57b8afb16062bcc7158afe948337fc5a54a3f95562be45a2913f14d928be2f7811a93ef162cad889f69457046c9b14a27852a542c5c086751a4a1a6c2679272941b15ac31589598ade25642b549f7a6d64fda3e1c69b0d32066c217803a8ee301340e196328b7f19d43648e4b0b7d1a1e33c804b0f2227da08ac679098a4d1408a46398c5e19e4b09462f90324d8a313c013299e004c7a945a596421fa459741db8d76076c36145a38b9e2cca2bac5730ada114c2d24521829e3a5a28eca7d15ae2d0c17c809f21a1145e14c828b099e134404684bf8a5a154a145c3231f064f543134283903e4d8a08ac7030d7503de2aa85530a52168a06bcb8b01ee20b425f87430e8e1b441458283144a1df433c8b8924ba1aec06b87e916a614cc28b8a0d2cbe045228bcb6d163a1f444d487e916a6318c02684570c7249a434385c517d22cc206bc6d10efa19e435d843b144a2b5c5c48a1301ad12fe368828b050603dc5128ad70efa19e45c487c50d7610ec274852101af035c8138a7d16860be404f917c85071df433c87450f8a077e25f871481ef1b443be8b8903be03dc3a2851d0f8903de5c481df0da219e492e85170e8e4d9451786d103be19e492e85170e8e3c143be86bb01ee0a0c02640f7944e4d8c07b85c08a2f1df43e2866b0cca145c02693630a66499a141d5f126c5077e41387c30f7a0a0c143877d0cf228ac01d81df1e0201320efc77d0cf21b4435e82870efa19e45158f7516a600ec1418267144a2b5c58482f317161b440d281df0ee21c5457884c101fe0a7c35d80490faa26a46318a410a6218bc05a856d00e615d403a8a3e948310ec5a18457092a165c888917c947f46c45984a2b850e1b443be8679006e28fc38a8a2b1fc528fe141804d1e324d8a517d58526c51dc67c58cc10ee128ae9a28533144f4d0c9a241f582da165c0fa4a25837e1b445074a239662173c5a94a1388a23dba508c4b51cf9283e33c90e0941b012cb198e4b0da2070a1fbc3f71699281e3f193c91f1916c62c8911306524e7489542938b620a4a4ffc229051d27f685485bb20b6034c8e784cf1dd124de1898fc692371624819476fa73e55f2396c3d907b61cb4026463da5721c7216fc63d123606fc49b8c0f02960a7416f40118026004438b8715269e00e49a2401180261d243a593450edd003e0078011059e27f24fdc6e319d927c645d891f1b7e3c4423342b98dbe2544216926d092a19ac83a85550f8e0ae24f6cc5d0d0127a602583e093cf15b42c1845893bb0c5415f49db90121fbc3b18b4c847308e40cf463b8c762d4c3f98b7e93b314ec59049d78af2114c369865f13a33e345ed49cf8b8e3ef24dfc039033904263b38108934738e44de498f8b8e3f72481c6011c0112763668fe2834f238447c83f2821326c442286550cae26a448081a7174a14244478903021212742d5440d9ac62ed420683f4912b0cac0b14473875a0b3440480990bfe3bc462943a7907e11cc1d3882f0d9a268a239c4730df620ba239c47316be216c5838ad517160eb455c94cf105e1b643f1898f112a23843f0809929c61b642948b250b71225655c8a7b15aa0eb447c8f270fde1fb41b28b5116fa26fc44a447388e62dd48c78335131e20ba32cc44526923392239c473066a1f8c373882e88e72c1c5af8b8b14f6216c0b094cf0cb206949b194e30a522dac3518ad515722c1c17383ad137e22541b28c9327360fbc47c8e7911aa238415587e100ea02642a894670ade16e46f78473007608cc0fc49bf997e18e430d48958a522254b8884f5089e58b232ccb0715aa2ae45af885b299e29ec5c583ad1c9e238447c8f270fde1fb41b28b5116fa535432c820f197e0f8244ac56b0ade18e431a8069009a01ac1d743a796ea2d7c42d857914f62b545838b8b153606bc44a8ab9066e0e9c6a287e311c61b9436c88bb16362dac00b9460912b2dd456a8a9b035e2d7c42d85790a522c1c53d816105e222524ddc551099a3a6a44acb8b075a538cafe82cb052e23844ef88f907de0d9444a49a396be216c2bc87e3131f268c2948579131e20542a7897b299d268e41189a2931f1b344c78815299e26ae2948dea931f263c19588230cea01844d188211876205434a49a3902a216c4108b5e931f02344c6c823066d25ee9b194e3273e19e43be8d5090b7216c5a0497588a64b52273c4e7166125763cc85388c0b18140098b0f0fd22c6a4acc569029a16fa302cb1d154a2bcc29a864b14ce27ec6918b0f0b8e181489f49579e7a2d42494c6751f5e1afe9b786be923706fca3648d391a61f4248bc31f1e5524460098af911ff20745a6460b9476004c52c41ad8c16180456b8013158d037656086a314c22b242858a811e9a03744798ff10b8a171c2089265158503765308ac1002e07245648acd0a16288c4ec89fd1246247c48e888b117e21344b389af133636e456988ff10322afc1398f4d02c236fc85791af0f6623cc06e8e11035a40fc3b28e090226219a47fc7ef15ad121e2438f5891e709cc285801702c219744b289671172247471b8dbf08d21a948d648edad6e5b0a474c5290b2603b44af9439250213342fc451fa0a619d4363901d03ae10c2064c58b218d)) (q (ReplayFast.packedGroup 6 0x202234bc809102e2ba4193867707e210dc0108b8110120e5489187490e862e3c5c6950d15ba160c580869708ba123a56ec0211c8e12549418411080e1ed429c8b2f16424eb456e47b5926a2ef43da8f3d06b12e363a1874910122e045748327171e19dc1f8843700421f345c987df1f1a2e42580cb8d16012e4e33b83f1086e008440487cd27f62e463ef85311c8d2ba633b83f1086e00845c088090f9a1d243a192730fc6206434b8531102e3d042cf8b8f091e11747b28ae8971f14942758ae9aa1a4fea21bcb810cee0fc41ca874b22461d243a1843728a22ba45c6c3651e7a55125c0c6770f9a0fc418a806d24f12dee3ef867290130e549b1479fa8ca2c9a273c4e716c11e462eb8d428c4f3c8c3c8441d8ec610745af45b797162d7c5ba96d9083b2d04b288b1a872b107431340fb8e96561420e91230cee14cc07d85bd1c4e1f3403288250cce0e54095441d883a20244a0441d8f3e17fcb59912301fa004c3a58b7b0c4656143148625009a083c20e85b7053e29e4a378b8117122d0ca8390d300e52e063cf8b7b0c52189489180fd0e965614026841d053e083c3a489ad276a51bc53c85b70c465acc2ff87e515722e1c5c9807321a62d025bdc0130e8620a2404c52b2c6d1e7e89180fd053e21bcb8a802f024e14cc3cf4791809a1e4468e44058afa10121dbc3b71dfa20225bcc32124dd2dce009882e96e302442f7854e8a7f024c196802501da14fcb2c8299085e4484b5582c08cdb14a43364b6f812654125b4d0a924661c525b3c2e91be52d960d782e921851ae614b86b922412d7617d8e891a3609b25adc52b1cc105ce5ad8b8281d702a416e80eb01d252fc048817296b74d5c00983f691d302ac807466d865a161c94088e90cda381a2b8c6d319ae205c2b840278a620c8479f8587173e11547ea814f053a009a2fbc52b273e152c2a79457085217da5acc09322812d5e2bc86fa9593179c3119072958b15e455fc7e3153f0cc44174a619a5e0feca0041a38daa0c7c0d1485b90b62d7a258c4b114c22a7c17e8abe835b2b240d68ac496ab164c19a918e846314bc2c380af23dd068e8738d2f0462068a59fcb0916c23eb454e48cf80ae1fca390c8cf0cb508f61398721047a37da3f9cf630fe62df2551c99b1c6e2384779893b12ce14ec32e8075232129fe5518a7e96771fa456a4b3795f22cd63f48b06954714bc52d4a7f8a5e2f4252fcb6116622d4c4c78a7c8e4f29fc532872714bd29fe53f830105fa2a1253fcaa3060e29fa596c7e915f12cae53d8d43165d1fce3f98b50962f2e0c5838a7b16be394c58d4af5960e29ec56a8ab916be2cbcaeb8aee956b2bd45328aa321da2be2534cab514fe297c55688f3154928665958af5151229a45858a1911e52c563ca8d7c962731d445e4a7395fe29cc5a48b71164e2d5c58a8b130b8e2c5a58cc0752acd2c5e6788e52896312c460e8aa294971b845188a010656292a589ca7316922d5ca108ab0960b278c5a448e391c62fec45d88df12e206bc6c2818d28c2118c3424b0386560afa2b8c5830da6114c417880b0fc615c4a0893eb015e0cda200c4010f890a3e00987e5153908a614d8409051e08a41ad428f85360a3c128835a8d7f1afc35d484b9096394a4ced15d133a46ba11ac675065606641a381ff046a06648a54acd93a214c42b544ed8b061b7c6f2845320a613b45ed40dd959a2b1c06e8abe96030a6404482c295c718c45714afd89f2034a47eca6915ea2c8c0b08edf105e23f400988451642101c6824aed95d2022407c82bf1c1604ac193960295d30cb49ec4ae78cee1d0c7dc4ae582fa321a571c633009926b614f83ae8acb2894a71449b8dce126c3d180bd039214d452c8a17278a0c7c5c5882310422c7401187e316122d84690837702c226b45b68ae316ee11142b2900311f225944e08f2707ea40ecb9c912904862194464901895c72894a4949ad971614b43f58af10536277ca49456590422d845c585dd0bb63dec2e28823161205841bb85350dce0c7c3f18d210af24f1458e849b0f4626b45718ae511ae33245fd88f707ea099c0fe8d2f0ac92b960be852b184a0ac457880751cc21a3c2a94ae390462c2418f86e721ce07fc0fd8267034a0fd447c897f299926b60b08377063e29644fa89ad21ce07fc0fd8b7704ce069422283f52bd21ab24d6c16106ee0724150817d135a23e40d182172015126e18282fd09362e2256fc58f16492b6e30a8dda95b32db4567c52d2c6d2b2e3f186e5105d2af62988d12956f165441746118eca18443d649e9809227a2559c58326e92abe41c84191795279e14b83608a431e4478e4147852e14840a387418cf23522290c2970096083c1d7835b079e098c034852105860afc4f38741033e08e42bc80391f1e250425449e78f8e14bc262c7170e3a13142544741809615bc0cf82390e8200e42548f8e8a430a5c03183ae828f0a5c0a38aaf0579051e5598297062a051ca7882c30a620184031835d156e01340a789e70a412ade02483e10c7e1f7c2b6414786b60d84524814700d2013431f87950fbe15b42b887c709de1c72559c2971e5e0e1c1938aafa9e20afc0318360954332d466c9146946b0ddc51a4a978ab6157c3008f44952b0c5c66f4a8f8f8e2a2e93a82b70a9e13342a84a79879e467a53ac0910252153a538c4551c96) (ReplayFast.packedGroup 6 0x8fc52641ed872a2d441fb8b870e861d2c89181ed072a2d443f7881f171507b60b581070e3e07b4048852d27dd07b6583864b017a2d045c18b7514aa28544f9867d165e1f444d489af134e26cc6318e371856213430987ef171607b456a84350aba34f4ad5855b0132165c223848515363a7473e876722ce1434237892f026e04bc23e4485803e2e8223ec90d10e62f2c21382711bf60fcc17f807e88df3a1c2ae443595aa184c6318a150bfe185c10fc6f70eb6471497241ed96822dd43e889a71856184c4d9884d177a26bc5fd8e371352318c597864b017a295450a89f305e610d437b876710d2219442a889302ca07b42558c2b0c26156450580010d5a0b242d483ef07e6087c81141ed85e62dd43e889a7185626bc45d8b2f017a2d0452a89f30aba34f4ad5855b0132006c2cb843b03da36fc54d801f21ca03942089618886b185c8b843f7872a4d8c0c4c71f0e86448c083839507e2003c1ac8355102e101c31783f70b4a10d44f28aab16a22d245a28af916660fa40c495eb1382270c4e28b0f127238dc422846f1c5510d65e787e9157211f45838437086911be402860d0c0218245048b0f17e2294c6ca443796a22d7c3008b40886b57aca63435586b2003c37083f1072a448c08387430cee28c456e843506aa14c47308f3c886b101c4f98b83142a295455c8b51165e2d7c53d9421127e318c445884d12c64d8c40c8b0716222c5c17e91db227e19742c189ef0272180c2848ad514a610321aac39506b22b74203800f0dc228c41f8871f26c6206421b930b096210d41aa4437872a0d642d244358fd20fa657c8da514d90d66007867701ba0d642dc806b25050d660078889072a296c1ca862f001e0d6429686771cc203741f883950e861c7c1fb8729086a255c30083e906d25c7a1f4c965128a3cf4ad54359801e03741f883952246041c3a1871f06b212c41fb8bd1086a0fa44f28a3b15562d445a48a09158e2c3c3db8af914da142c1bb8161098e44d479988f912ca176c1d583f52076294a21acb41155222ac5868a6b15ee142c89b43e98c0221b44a2896506d2286458d43698c02142c8ae865b0b962c421acc3950c5d0376370852d15bd003e1ca800f26c5029672a8b8a801f003c242839507e21d0c237400f81ba12141ca881715060fc489181070e861c7c00784fb1032155c36f8407086e05cc1b48bd102e61b7c0528ab115fe3ed490a8ebd0869029605e8b2d031227044e189c5138e2354470891d1c6e21144268a0306b21fe461e80a522be2a945438e8904e63082052c8050a16365c6ca8e7d0caa19743b283e9151a181c0524369804a2ae45ba8b2f15aa2a6c5af8b1b160e0ba41b44437880e1c9c539843717062a6c5af8b1b160e23cc53d443794e61c9c203843706aa17d40b94355955a29bc57d807b06a917d639386050a162cb453492151b4a270c71b8f6689f7003c541881707e20e543a1871f10321b7c27d400f81ba1214541881707e20e5489181070e861c7c33b87e305ca20640b9829f0bea1a742088d49166e1ed40048407001e295455c8b75165e2d4456a8a9b16be2d040bf8539126a24ec5de8c2b1c6e35948f9915f222d003e5e8800f03134854985400f938224e400791d3154d003e4e18e371382238449c8009001e23f429c8a891586062473e8d6522be3e2247ec9c1127214e458f47b5880e16941258b350fd22dd456a8a9b035e09cc29c8693962607322fac74b0339092e5558b51158e2be4125921486d306bc139850b154636521acca811f562b0206ec485072a205c54183f10e8619dc1b486930b0e14c43e68819053e1c9c2fa8ab506b20372385c20f04c91a4e1b48a83102e0fc41ca87430e3e206427dc173080e1a4c23ecb7516a22d7c5a08e2d163511be40c8a4286d3206454185830b361b7c2428395102e101c1f891230e8619dc1b483f70f6a3f34208847d08de0a7c07c84fb06ba0d8c1b2870511fa204c29c85ff18c628fc5e689630fd22c4416c44fb8e3e0e7c406880f2d9613ec385836106ca23f429c893512722ef44e088012b151ed639384070f6a2ad41ac9156890b19dc242829d0f9a01b43ef9278890b0b1c1ca88171506101c1f887430e3e2064593848502e64a743498b7516a22d7c5a08e2d13a51a4e6fa8173080e1a4c5e884070fd22a345558b0f04e6485475e8d94890b205c5418b270e8620641ca840707e21c7c010836907ee12145398aeb140e2be45328afb150a121c5794a078e4e29a490a8377138227144e38939108a213476f8d4314de29b48ae8a66890b2c9c50386df102e1d2c3a18677090a012c3ca8f730422204c38e801125d2124a503c6df164e205c3a183d3090a281c9fd4b278a62550a588cb5f160e058453d4a8395062c0633b852d20cd2bb669e8b0e95d72e0c5ba8b5115362d7c58d848714f52ba62168fcc95071d0c1ca83f110322b3c521d1811e7a3bb250ccb11161e299c5608af30b96240a436d5e32a6a157469e809f14cd1a5e2f989f687e30a641f8469395f22bec3008a4286b31a4c79e8aef16ea2d7c53d8359074255a2349ca8315364eb454645f597062bac9d68b4c886f2c9c50c8b2287e31d2440483f1102e49d433b839522463d042fa8aec87e30fc43ee869287e310dc5c0867707e20e5457482e5064e1a5c56e87cd0a623cf44364add902e))) (q (q (ReplayFast.packedGroup 6 0x1acc74d468f852e325c2bc852925062a3c2bc808d0aa21a3c161411f969a1d7c5a540e58b26047c04380e481db0cb42c980ed16b11a2634485508397162c0e587e2950f5b645ba4a858a5639844378105045a1704897804d2a7e39a2541c6c71f5129fe53f83af0b7a1704540c4f1009929fe0818bf494f329cc0cd8ca92e4129ce14c82c0941b1eb43d9821d048a20ea292c42d0dbe163c24a849109d214924eece25128123b673288ce91d314ac62b84a50bda4a823e0ce1f263a1f1228fc29513b905d6399868281a323a40688587008219d42b6864110163904689851f00ca05d2068c82101a1188e04c8bbe8aff14a42bf86230cc217c42918c188c4715fc40b90bd00c2331c9b1452380c210cc2a840d581aa023485e40d5902e179c9b140d18c9629fc2bf881711da1f8c3e08675141a115429193630afe188c66380d501a22dec86395851a5228da3e0c57f102e4d8c31187c10bce046a476c81714e623b49b14a73902e1b1c5154a6f853e0d6a535c7672e6d29a656385cf158516ce5838ad516ea2a6c69d85b294cf098ca414a658f9a019c4dc45239a5a148a52bc1c31f612936536807b1641290e36a8cdc947f19e42968e608c5718acba14a3b8626448251ac5790c3d072e0e596c28d2b1b9c5ab824f0d29286627a84ef0b75281ea4a8a0380261fca360c6d1037e1b024fbc013292927c663182608c772ebc1e1863a861f0c3c1de8cdf13a701a45d744dd8caa195c25b8d70897b1d943d284dd212d00ae01584bd096a185c7f39114937f1b2c01447738ee6311a4dec07b18d5268e190899e85bf0c7c16f497b9ca6246c4b349758a5a4d2a3e1c69b0f86066c2374155875605541f94937860e36fa497c52d0a950e4e14e839292370c1c00b8675117627c47dd89d49203114c29786230ad523f658c853a81d314ec03a80e88b8f171c71640e9865a518c07481530132461c32e48f38dbe33b205bc0b70b711496216974b0a4a26fc3504471892a1244274974b0a4a11c467648ab811a559a2e5c5cb0c0237148fa488f8b261f8a43dcc8f119d21ce57786498c925342436cea31c2911ce3b18472900b30ac1e247f989c6091443247b588421ccc1389131133236523c5ce7d21fe4ef23b7c583197200846f286d308a62b344ba86650a524c62394cf3d15dd1c262138ee70a1d1a962f08e728d2f01d4039464980263cf230bc6830d02061c5574613a2461f0a28bc517221118162c08fd48beb118429c45b18e1214ea19fcb5f0a162e0a02ac055067d084e177821289f75bb4ba044af804e2de220ec41d1715098629a8260895714b44fb41e18fca0782242c2e70c9112062eb88d288fb0a64b50446f8a5a1a5a1edc0a70b610f6617e8a34878f25eca68427f802609fa1ccc0ff1cb90e162958b70862f14ac3b740978026025a13dc5312a3908b614d8a78843f0a5449b412f8f1e374a044c0890c8218fc6698f3e811302240978f3e83db0c1c8a34169860e23ca097c3db19a50226044844f2811022605b8088813b1e2c57c4089813a008c0258049034a0a5429882dd19d615b42b993ff07a610ec95b8c0f24f2066415e8089102a1f6c6e54089852a066415e95670112004c1cc93c3045a1c6424087d1135e2fec356887a813b0a542988937016239dc1ed83d928624ffc1c281c48123027404840f18a6243ba047c30906160bcc17f8a9b14f62b5455c808f2acd02761ca8b510cee295c972409182122d041fb8b87012229ec1ca8b510e862e0c5ba91230e3e071c4d489af134e318c71b8bbd0fde2e2c6158613013a2b5417c8db3013e268c30b855f163605a453d809f142a041c07882cf165e1a9437b409d8e862e0c5ba839516a20fdc5a09123038e1fbc5c589af1c6e26a46318109142a041c38f8613013a15744de85ff0c2e2c6c40f8b0701e2087c59740f18be614b448d409d872a2d4404e93a107a64b9204ec3f7170e1f445a0809114f6027404c839516a22dd430981090c961d0c5c18a55142a448c083871f135226bc4808e3717f61fbc5c5812f0f5a1ebc0f689e30d4e156407841ed84d605a640f8b0681e32e94421888f126603c2097cb750c26192c52a8a150ece3b745d288430bfe2b8c40f888f126634f458380f11cfa2a6c14e827a81e3143425784b50b561fdc078410987ee1d0c4198395086e2d7c1fb8b41012229ec5a881c7134e30ac9b191d51b66026456a83c9086a04248dd829b25c904261e4831728b502465a0874317060fdc5c38b75072a2d4489181ed16be10dc097810907c605a41e387d116822dd452a89f3134e30ac8f9861323aa56ac223809917fe02421e3cb5f14aa28544f98b2f080e05c2048c9b1108a26bc45d80910b2210b423d922b01ce155454d801505ca1714a9581d10f521952084c12f07ee2e1c0f68395086e2d7c3a18b5116822e0c5ba8a55142a27cc89181070e3e1be458382f30fb2269c5de8c2b0fde47cc30991d52b560f142239353021216441e3410996be2d444d38c2b23e6111c30989af1c6e26a46318a55142a2cbc20381090ded04be56a81ed07ee1d0c41983f7170e07b43a183952246041c0b48b01025d10d6025804701a60d0a097c31907c610dc5af80bd16822dd45a88a15165e1f4420389a9134e26c46668c631856211413093630c26475416c80750792026409790591dca) (ReplayFast.packedGroup 6 0xa841588b1d0e862b9c960817d125610bc61295f30e2e1efc3be852b16ee398415c40cf953a03ac53e8301163a005c1588b4304be29644fa8a1716da06345c583330f46033c4bb88bd11b247840e981cf23c637c412087390e76217443088cd04f20ddc8dc883c819f2c741588b43153a097c0758a7d16da0ccc24e8b8b0602005c5b08cc31242228423484fd0cda1c7c366907f0c2a19443f580cf019a57cc03a8099053e3212366c8070cf21b343be88230f821c5a403cb1d05622d0c69e8b768cdb228458e82b116862a7412f80eb14fa2db4199849d0cda18542ad466d963a2a740758a7d002e0ac45a1825f16c22db44908d8d209a21146618333093a0c0452c89f50a5619b45bb8df1057254444b78a85183e171435681571fa519b654e818d01d629f41808b1d002e0ac433c86cd0f9a283c0d281cf116a2ef414e893c893b10ec222849d16ed0cce5c58b61170a1fac9b08873066624847ac866d16ed0cce397818d12ee1a0a174cb1d16c22a745848af3167d03ae1588a9d01d62b5c44185930a7e2aec1748b8b066606344118b0906ee4a3446b8bfb26c65bec29584110a960f1c5bb81af29990cce40388ce85d3097c0758ad7110614fc55d8a9d05d2164c1588b61163a2d0c5c288cf0a160ccc5848273108e2ddc0d7844510122db433b800f11e61a7c06284110c2a41f2479ca9d161209cc0be892b039a1c5c45c875b13362972404c1af101241fc4c04847919e220c33c90a510e60a7c4e5466d8cf21d7a199c8cf01d6220c29f8b8b2a220d0419995510cf21d7c9b0433391062e14467825f056254441998b1d0b262d845a1804116ee19b4b1b40eb81d6220a378ca63171503ae190802504be164c3789511053603aa378c8cf0de219e49b0852b20cd1bc64118b85154a097c5b08b1d05622d0c5bb86f1108e19b6295907f118238aa322c09314f10ac615888f3166219b401386448cdb19b45c54809835e0ba40c68b67203519b6a88866d11e62cc429487e72b222dfa336c025056223cc598866d15762a7456b85290b0e2c745bb90a510122db48858173031a2d9c41188b712fa2c245b28f5706ee118cb7d480991e6202459848f38a6a220e2a08b8a85630ac441f464984e62d845c584e702d2212c5bb872f16da187e363897a85632a7458e8a7d002e097c5b08a5913ea285c2bc85290c3e23cc2b793c7013217fc3248b0902c20c1c4c68883110e2214664891f12ca24a45c589bb1f9e195c5bb85c5118217749328e9b082201d48eb8a350db233e455d837720620ac251ad0a9260d26ee3668fe3119d24a65b08c7117091926294831b1046325c4678b8b0c9219e473094d08c93233c37886771cc21922479c61f0a522a7458e8a7d002e097c5b0843b1252104447985b90132119c491888b131a2c2418d8823192e233c5c586f12c6e19224c6c161060e0332479c61f0a5223ca494c61f0a5228d4479c29d17ba233a30fc61f101314a446796372a21187e29485790c3e20242b780611375202630f8a9d14fa2b5c17a8b1d002e097c40488f324ca17b49b148f3887614a42bc8b61163a29f420884cd08ce3a6c491891f00ea222c4b380cb019e02640b0856d161217fc4118ddb1709202629485c524ca3a6c85495af1181187e291861f0b8a3422291c5290af2148c2b7461f953a29f456b82f50a5215e458e801704be2d8421d861f170a142c2348923123e222c4b384330aa201d4065809926fe15b230fc809131a187a43ecb6712f9187e2bc90b1192e432430f480997162a7453e8ad705ea097c411803316ee20dc93a81472925097e12f88211709097e467825f100f2db45c594d1159e25049af42b99686010c56b425f9716097c39782b88f270c5414a8a64857319f44678b1d1ea64d8c4a0852b0bce57c4b61857f082242a45a186812c3625bc0268c1f041e3ffc3ad879313c62dda12fc25f05722094410841715764d8cb14811a8e0b0a5c5478df8882f2a7458482fb170a2db45c5872f1d310ae612f88cf0cee003c4798a2a84bf097c467867917160ae47a983d9a6c60a6c4ee42b98572208456b882516190ae646786791576548c439829713ba4d8a12fc8251612233c33c85950da62e2c1ec8abb19f20ae420b87490fd621cc93a829704be1c1470f9182882f2cc456b972b14fa1b4c20b8411125210ec2298b43013e157c4a1894b18c6239c29c8d8b0b9e21f21ecc8251612233c33c86d31716201c94e880914fa105c479869b08222cc40be83d91d022362403cb8b0c9220844678ad7104a2c3433e8ad9100d2c365848b8517162a745b6818d0e5e34cc94647bf8e2e1c6c27984a884bf0d6c3df8a4904be1af2580d59f06b52bfe57b860f105d2bee1958f2a95ef25444178327066200842924af3954e2682575c41115052b7e1b28fc08e5b1cb418f829d1d612b765a98ac390322be2560c04b008e034c771451f96be268c53d8437165e101c16c913f12ca25b455c8939109a14ec03a851f06ca3f0454d872d28012ad62c7852d28552ac65a88b5f128e251471b89651cfa457454d8b55080d2ab604280729553027c17890fd10b12a9e183801702c2142c6618921108a033c7f88e5300ea361a552c321111d2a8e5a186150e412a26199888e927b2d0cb068ad68ebf0a7c4ee44558d7611542b68813029624f2359c5290af2)) (q (ReplayFast.packedGroup 6 0x145c2d3860b142e27d42e2800716122e24ac282171716179c5988163157615d454e85f7163a0a341bb81e70c2731e42088f0a8bef0ddc3eb89a916724884631807d02fe2fc47188413178d15d600985e71662035c28b8b892b0a001c2e286cb032e079c350841118f1145e33a80130066145c2a0d585032e15044674517802600cc33a86e116e620fc0d4d39f0bde06a206bc6750026035c0ce80330dc2145c441419d80262e240b18675000e2e2c41486c50f42066e9cf87d51352318c0f38699082252420b1c675002656140cd81630189035e2fb8827002617dc4118abb01ae29f400385c50aea17dc3628675273e17bc60b8197033917de00980d714fa2aec2fb8613273e20a457b80330dc20cc40118c6e8c27004c55d80d714fa17dc009813f105117de00385c50026179c2fb8825171117de0098dd5166115d65988dd51711035e00980d7006615d441480132b0a2e2cb8c96d48aeb035c413819d802600cc23b86752a220e24980819d02c63fba1c4d39f0bde0e247988c1681af19d400986cb01ae4e7c2f785e716aa065c60b88288a93065c2a0c3950189035e2a080130d962cc42a480d729c515260098b89171617144148e310fce561420887b916fd1506009888289ef1b840144007800e079e0098163872a538a003c013000e2aec0b182b3018a065c9cf8b8b08fa2e244df81e70d3111f600989412da90ace33b88ce82c700cc54e83031711001e1728013000e058c0cd81992b0a00cc54e882917120bdc186847708fa13dc56b8a7d005e0acc26686990cea5bba0b1d44b058a00bc062400785ca004c2a08b8900662bec3348545000e058c4678639105d1506009854103322a74186808514f9150617280130a820af43e480c5072a54822a0c7cf002600bc0628675005202143508a7d099a0c2c9ea8b0889ef0b94009847d24ea00bc9ea93892896031223ec2e5057e0b1414a819915ae0bdc54e41e785ca004c15083052bf2541c53e81e7166210b42a48543053a02a416e83fd281911de3628028889b040c5f744178da200a2207d06b22650c9e298857485a30dfc2ee88008573318c83542b18b8a1552146c6c9005109e62268fc30849097e299964a84af2e8cabc82dc845f179c08186291a61082e3c1871704163dd209fc94129a1033e33b80ce827b2d2c2e78b2882472adc67c40cf8d361a64495842b0f7d00ce12f80cf0066048c57f888282472e2c01980cf0a821b7c2168927119d00ce0678a9d16da00cc55d88471106163c0918b09027a1b945c5813f154a008446795110dca2aec5848b8b06ee163c17d818d045e104474a8684845f0a6c23b849500c6145437681cf845a0f44026413f86ee2db45bb8a9d031a2b5c94696fb11ae104445d8bfb16ca3d5c00a843b092104f60918033082e2aea091cb8b0066220c41188cf170a211c3f48b530fd621cc88580ebae0e17b45424033819e03ac0198123064e2e2c4d28540806731043b780331715048e0758123039e233a091c0eb119e097c0678c41027a0a6433c89dd0e5503ae14c80eb16122ddc067825f153a590456b82ef024604fc1178837171508be515825f019e03ac091813f0b062b2c46785291516051a09fc583065a2b2a091c0cf024604fc9b14209812644842a8842924e904fe196811b062e024c4f5912082472d0c0758b09153a590456b82ef16ee06bc5b680cf04be2d844fa8a17004229f40b0809f027a046c2c7852b17161cac09f8b85045e13f428d851524ea08241cf82d111ca330c422894f02461972104d17906b60d742fb8209292d08be372811b0a56163c88d8e47092610a402589e9143213dc93a828d149208bc9cf413f813e0bbc0d782730e5e45bc550974f132e23d40c587670f1504f653e8b4315ae2c242078b6081d703ac5c588cf26c6483c7a940eb81d62e2c7a996250a8103ae067825f153a2ddc53e964115ae0bd40d780eb0b1e2d0c19387e3119e2e2c9af82570bfe04fc09e83872e19095e0d7809f05ea3d42075cb43013e046c30a8f50819f097c54e8b1d056203ac53e80cf157609e4193825708ce2ddc15c86131232307ca6681a508fa309a309c0cf15762a7458e825f056203ac13c8a7d08ce2ddc5b08b431eb2428a233c8830667233c174c6791e81095e1938a7d163a2d8417486750d8e010446782570b3d0ba65a18b770572208c5c288cf090e2d4c08d852b1cc909e60678abb01d629f412f8b61163a0ac45a18a9d161205845c5827905d22ddc2e582b916a6046c29588ec85d31d3433a86c7170a233c324825784ae184a13cc25f17162c240678abb01d629f458e8b61153a2db4441827900662e1471f872f20fe0ba213cc2b1019e2aec54e80eb14fa2c745bb96410571073e33c8792819f220c4678b8b019e19dc54e80eb14fa0c0458e801705622d0c12f8b61039e1c7c13c8919124630ac45f833316ee47d415c951116b62d4a199c6c71f621a6c0d28a2084f303ac53e825f16c22c741588b43153a0ccc5c2850b1eb209e47f84333953a2c740758a7d002e0ac42338b42839f033c54e8b1d01d629f400b825f05622d0c0e789210666119e24e92c10822119a199cb61170a142c9b08f591fe20e5413ccaeb16ed073e067867705422c7412f8b61134223640e78b8526c2365c1ca875b2a8e03120e7c0cf0cee2a740758a7d0602) (ReplayFast.packedGroup 6 0x58c55d817b09362e2c56b8f5d03c22bc400388cf10de283c24e85ff034a3bd20bdc82f02cf042c41f816706662aea0b3c17b04ce042c01983310daa2e2c41f8823170a163c58e8593004629f429a8d2116c20a840c18b6d02ce1cbc6ca81a5037e266c56b88e1013e0bac167418382f6042c41f88cf0cf200cc36a858f0af2060c34d81d51f61060e1ca936082f7042c41f8823119e19e401983310daa2e2c5c2858f163a164c0118a7d0a6a34842bc8d2f03fe07f456b817d034a027c296816315760bac16788df11ca33243f58845055a2bc40d48075000e45ec35b89fc82c7119c085c1631046058c1f1883f0a6a34842c78b1d16ee11142c9802314fa2d8401981c913ea29645c288cf0a162e2c0bd8ad702162aec5008b6d0e5e4d8400381830bfe5c2c7148943128e176c2ee89711c6e283465a41838a5616ec14c84a5051505ee41f88cf17164d840038a852da9058e019883f0b2629f40b18abb0216126c46785790a6a34842c78b1d16ee2d84584816102f6001c5428af10a5621ec5b681830bfe333a0c1cb09170a0bf45b08161088a27d452c892912ca25b473c88d5123a25144bf90c5109a44941b78507087a1d947fd84fa82f72d845a9861523ea385c4944163905e20fc5b085351a42163c58e859314fa2c240b08b771716172c5a980070066058c14a817b29262a140468b0322f653ac219416380661b9c41f858f0b26008c1958eef16c214d46908b1d14fa2c240b08b770b962d4c29580070af22b5c4678f5d15e24f3c4748647196d042e5bb8a7d15ae14d42bc858f08ea348458e845b12c223d446888811232042c0c18b09251a2e2a085c44515ae29f41758b61054200cc0e489f5142e29640b18b0902c2253c6ba8d6d20760a9c08583f507520eac01f8ba5119a2f2c13b850510fe394a0b1c44514fa0bac5b08823170a058c285846517161044155836506e22bc40d480070a5645ec03181bd853e29fa0d4cb6116a623048ae418395ae06a429a858f1a42060c58e41a995ae29f4175811b14bd060e2ab8b7714fa0bac22f84450b3e116c4688919055a208c0b1c07516c22e14285846508d210440638aa3000e45ea062c677018904fe3e3868881af1f444d48c63081e38c2003c0030026035c09f81630b2614ac5c28b6d17161cbc0038e790d0210446af40078026000c5b680d7170a00cc09f816316aa257c55d859317161cbc2f38b61273e085c29588cf000e17142d3860b12ca266c4e092152daa2c24106828503062d0c5198b1d1b2e1d6c7ff8d5e83072c245bb8b61170a00cc0e485c5142e155c0c18b1d0a16073a0c1c6eb003e06f40258a4682c7004c06b8b8500062db409f8b8b0e5e179c5b0939f042e00cc0038ad70392171450b85a70c1629f40b18b77105e0f8c1988183168606a458e858f1da1073e32a87ad0f6618343b387f9287d06a62858d07088a1d9c3b28e290c1a219446482751b2a266c4a28d6e8307004c019800301ae04fc2f685e702c620bc1988579115258b4291863508b1058e00980d7027e179c41780130066233c09f86d517164e7c1988285134a008c0b181fe81af035c09fc013027d035e00985e716c22e2c0038ad70066035c4118b09033a0b9419a832b14fa2aec0b0818316865344009939f053e06a41cf8cbf07c23ccc04c88cf055e30620d4d39f093244340348c188307035c0098033000e4e7c2f3819d066a0cac4118b0917162aec1bb8b6114fa2b5c2ab8f5d0306042a0cec0130066163c37387e283371b9c4af80231ddd035e00980070bce00cc001869516862d849cf8b8b15ae208c58480d705ca0cd41958a7d15763d7404f81611e66060e578839f2cc9035e009803310462c241438b8b0dce223c53e80231eba07fc57882372e1a538a003c01300660c7c00386e70aca046c9cf8aa5278a29f4011849b1dde2aea003c8cf000e004c01983930235001e00988cf0bda179c417970729a1000e00980031716035c0038033122e233c33b83950d32150c23e417b8e9a22ac08d400780262e245c58003000e17140bd88291ea6525414d8ce91ff201341e881030c3616b4392950304562cc434b8d3882f7004ca6880130006538c14d85eb2b0a2d8c10685b5094e073c1b140d780262e2c001817b0d8e1b1441495850bd61f9c0f396d516fe0a6c5b1820d1e3248042da804d07a20d8a001c01301ae05ec0018b8a82f7004c01484f70065000e00980030cee524a001c00301ae05ec0c1811b119e15249cf418380261504414417b802600cc41495850fce079c5bf80c502c708dcb8696d48007004c06b800702c62e240018abb0f4256140cd40038026035c0b180031711058e00980330352046a001c1630026000c59883892a21000e0098163104e2d841f18ad701ae2ddc003867d0b8a27d450b85a70c1614d43f587d515e226a44d789a71362318c15c8c2b108a079c4fb8ce91ff2013409683c10c3617fc2d795030caa195c28e871b168652448b380bd040211e469e923b00063e745d4818302f5058e00982a10f46035c00385c50b4e182c584837702c62cc408d8b890aea2d84ac2874f0c25058e0098ad70bde06a460b803302fa48845c440d78026001c2d3860b01ae145c5c4816316c220c43d1819d0aea0f1c598457595762e2c5848a170faa26a466497290cf5058e0098ad701ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b2426241a188a6511a0a0c57d12020a0a02bc3250282015c2c28175810a4cd20a0c08505320c9420182be80af086c02b8175014e0c9440f881d0faa26c44228013080e06840a08729070e0a5c1e1835b044e10240a9865717a1089e12889fe8283004c21b8df50026101c1138d3900ea21cc1c38140844f2c843008b2283430d040ce417580260c942c880932c4a0a64160827727aa10a42a885550f8e00bc26197330fe5015e9b18057062e0e4413b4057a6c6015c13f821b014e0c9405e822703423aec0f0817b08be0f8c3ea89b1108a269c6158bbd139226a4631897105420974a2e8c910fca2f4cafe949f153617542ec8805076e0a1c03f853d24760a144329059121624b442c865b084e062c0ba850e850b0a5c22684d51d5a01340a98284850f07840bd887110ea219444b902c84bb57f469c8297251d089e0278b8a81cf34e45974057a6c653440b680570b2e0974053821b2d9e089c9ea8287009a144c33985c5064a05e407380751a723ad2073c297058a039ca78806906c10a1e9ea94d1052e113212ec057064a05b42cb822727aa0a14a6840578c4a18a4026825d00ae2e2c3f88aef070e0efc1078ed2850b0efc7698251081109fe1258ad484ef0a64a55421b84360bdc13b8ac705ee004c4fc427784360bdc59d425d8fca013a125c7e9158e004c93142278a3217a4339421b814e2a6c14780a70fd22a320f0c1e1142908062988bac83fb2a9c45e41e78a62277a0f0c1e10fca285a0f0c0130fd22822044ca4b065606640448756839f156c59941a98a664d320cec8731e7a1fdc5a841018fd21a9c5a440d781fe0d7205fc101039e0cd436a86790f1e1aec05f899f01ae1f2c0d44101839e1b543c78335102a05cc05f88190cf2290c0ce8b550026205c20386bb0876267c0808f0902f24d14097871f182a05f40f087e9049507860b98b41160e10dc58d833f1562156a080c013080e19e43c786bb087607846fa86790f1e1aec21d801302022c8c5908b0b0c0238a2080c6790f1e1af40d286bb0876004c0f385ff1f4251341cf83d7009a0f7c38e829f1bd60d2c03394fd03fa14e449a893b12722ef448f89c117c204041138377231107f610d84210c022c3a0f3c55b1b92251410d89651bb61fa458741e1880e2d0421b8b2f0f3237220e7c8170daa1e3c40c867914861aec21d86bd034a02fc0ce8013039e29b43f48a7a839f07843f481cf15f20bc456341e196822c1c21b8ad5013e0bc47a841d58c023bd20e7c7e921e62ccc3db8ac71e9e2a5a0decb5f16a22c1c56a8a7b12062d020d4c6790f1e1af435d80130f9a3dc408a93450e2e00e495c419d8cf21e3c35d88170a6250c4806944d08aa2f5c65f858710e6389c3f58af48337177c7cb419782f6001484e801c801b05ec002800d10cd05ee0bd898b0c1506561738f32830703e401d417b8fd229520b3c52d0126480c0ca93ee82c70a5c6cd81c500960964580410b862a289a07ec81701bb1f9400340d78f9a14c422b84ef129a1a1a062c17d28b1014e14a927c809f3d4ca4a9363009e014c0b1952d2e2e5612029d3630bd603f41c593650379013e0278b31214a4d8ca4a8f5307c6001c5c48a1714b22d8441484e70f46031406e810b16da1f4471889a900a6318c2bd853b00ea059c14d829715ae035c55d4167800e20a49b181632a5a4d942fe851b02ce4ebc1e081032c72186a0b3c7c508020fecb3e4163894a4ed4b86803a8217000c7fc8ce92a5a013414f84a507825c1206ec3e3292a4d8c852804f16622d84003882909ce03145c48e310822037433b84770d31037602784e71662001c5c48b610fa226a4631853b00ea52547a99363006e5c1c56b838b10521e8c50b8a5916da035c55d82972ab2315a06bc7d1135225c439e86830ffa4882062c007171227d450b8a590e3e0e547828b6d020e368c71884810846088c1c0818701ad013e9c29362806719dc1ca828d19d9001e003804f0b2a03140198b8b04fe4d7a062c033009e2e2c0628b85119e03745b6872f000e2094584810b278a2b5c17382a10b2a4d8c86396c300ea10444f6867a821700cc02780070b2a32e455d404f809e20fa07dc6990d3610bc0cb846f0075013e0278a5b000d03164108006809f001c0278b6d018a03ec46740c58066001c2f3810b018a233a085c1970955013e00396c30bce162c33e8a34800f00cc085804f000e2a7c8c7400782c6013c4678b8502162d840198b7702ce2d0c0038b6d0dc20d6433b80dd0d361a6458e8197082210bc296803b1c6a022c48f854f12ce000c0d44007a6c6013c5c28b8b0e5e2ddc0b38b4302c6042c5b080070a56152c2a784110d0225dc66189211c6a2c74043803302c64f1456b810b0dd6153c03a8b4316c229f44a78b0906621f8a0b3c163009e042c0198ac50a521b843759363000e21ac2a5416382c6042c019825d0fc5058e01986d50de1013e41f94e326c600cc085882316122d84003852b0a9e01d40278af1260e12940438a7d02c2059c55d809502c600ea0b3c0330936121456b4163865606740cd404f8216001c295854f009e021c53e404f800e2a14085852b0a9e2b5c019810b10462c241788075000e2e2c5b086fb1576018c43783770b8219ec6648deb11ee013c734410b96c200cc41f85350b26163c6908a7d163a042c36a81671612) (ReplayFast.packedGroup 6 0x205c5a2806d1556003c2c28a6d151a08443ee8043158e1a2c7a04043860e005c1398043035e2ccc0e8852903f908460368aab001e16145368a8d002e4d740038815169a05e45a48817168a2d441088ac7008606bc599938b0d1e21ca108c10b02fa14b40fe89d482f301b455583dd001f117c0368aab26ba001c40a8b4d102e2d141f18407035a2a340078a6d02d2187c5a4400fa6ba001c40a8b4d07c601b4555845f035a2a341398b51102e101c5a287e7169619dc0128b210a160cb40bc86c70fb62d2400783e92a3e1a7c13e817d232e0ce438b8211158e06bc177869307e1084640b8253247e10d410843f1835e0bbc0744339902a2d341398817168a1d6c40691af1b36266c56388b906710fa61f1935d000e20540368aab08be06b45a68a8d16a2205c5a287e7169605e4363800f169219dc86c87150eb620343ca804d08fe05bc5634179a6ba001c40a8b4d00da2aac22f8b51102e101c5a287e7169619dc5908a4f166605e434c84112a3e14e4097893b1692247c71a4179865a19dc1f8874b0e9204543c78e4102f218f20d6c19915f607ec01180e1053245d2036d35d000e20545a68817168a2d441f188cf033a19dc2578b21080e0fa42f281c90dc20cd4af580bf031228c45878b4907ee2ccc7158439035a398414d806d05b917969ae800716a20f8c40b8b45095e2c841f488cf0cee06741508815151a17942f48b0f253a033c00785710f1e2b040e18e408bd32a342f284af119e19dc150845f0861179617d935d000e20545a6827316a20f8c40b8b45095e2c841f4840706ee1b7c3ed87dd161e142c2f2815328c601d480845e5a13619722eccacf119d12be4678acf0339094e2c38917095d08d641f86df0b1e10b42da84950cd649920fdc1990dc20cac0fd81ff04a608d49138d9920e1127e8148d3c83132a341cf9363033a1fcc5a883c307ae0f541e9867715f201345638795101e104c5a788170dc202fc87981890e2e44241a98aab139610e42d2441395f21e8c0268ac70f9e0bcc41987d30c962b1c17993630fe61e5426a86f916a22a344d489a718c62ef416682cb01320694a1b8b490bb2322420285a5161e2fc4209843b280d104e4d38bbd05962d240d989b3109a4ca44d78bfb13ca04040868277124a127c1758413113504364d9884d18f61e9c08645d9958e0bcc16581b5059a4d744f28b330866028422384571c7517561798b99135226bc4d389b312e22fec5de884d059a0b2c1df80a1036a5974173828f114a26543bc872f1b424ca463d84852659172e79e8be506ca234a2ddc29722d516e6025804701a516d621691188b5f3a6c03a96f50b7116b614b89ca8b0b164c19685488af714b483a45758c7e5d0a2b2cae3102500e6294908a806b00e401a455587a656d466d45498a5a19122a1c04b008e3a822a0c815000d068e0d193c50045149e0498329033229ca0f5c42d09a213240f590348a3b208440a83a689a7134c01d451b9a161e1c98b804c8a3314b49484499841a59da1ccc103221a0d7412f839c845f040c1cc96bd00260a7c88683c1045e20b408183991a625af4009829f221a0f0411783d1029614ac00380730a8a021c3f283a687330e6414f852b029e053424c851720b50e66024852b180e053c1cc451782060d7488684a504be00ea28ad6370731144e3b388488a0f3e4c54c961115a514166e783890d4d13ee9608b7c89ef2d9c46f44f395fe20fa273caed169113761ba8a9083c30ab413b417b8eda0762015c1e102f600aa25ec17b141912ae0bd81e1097912860f0817b09b912760bd81e11551126e0f0817b14d512160bd81e10c2d11f60bd852688f305ec0f08aae88ef05ec0f09030887f07840bd843e88eb05ec0f08e48881b0784206446f82f6282a233c1e102f644ca0b8c17b03c205c222dc17b280511660f0817b178d115e0f0817b1471084e0bd81e1042501160f0817b0089030e0f0817b018511560f086f6889b05ec0f08ad0886705ec993440f82f613ea204c17b107500b60bd81e1005910060f0817b14a50fee0f0968e87c305ec0f095d287bf07840bd9096878f05ec2f2438182f60e021dfc1e102f64d421dbc17b03c218721c9c1e102f630ca005c17b03c2002a1c8c1e102f61cf21c5c1e102f648321c4c17b222d0dbe0bd895286bf078482c435983c205ec811433383c23e22193c1e110710c5e0f0883c85d7078441a42e783c205ec5d242af83c205ec43442ad82f60784432428f83c205ec421428d83c205ec42f403f83c205ec01f428b82f62102143c17b10c10a160bd885c84ff05ec5e5427782f6216212ec1e102f63b5a113c17b17fd076654d8ad516ea5afc5fe41a18dd2122a0a0c14108a6004c31f94310f360684b3684c50fe5068600986790fe505060a081a108a6513490f94450dae50d20d0ca03028305043e7845303420a6411385310ae6018441483230dae114c3c380df204e4fc4026944b0a2a3c0ca5881d90982123a128c6d70cf2189a113c14100ae1f3c32f83270532018429882270cf20944a8c87f317861284aa64251844e19d433c819f0fe6197c298806902824c042de4227834214c403484530d7e1b3c113838704a2097436189d30eb213cc2e180690c750976a1a81c32cda0d7a128c789175e50d436142278342114c14c94c30f121b0c0e1804b2cda)) (q (ReplayFast.packedGroup 6 0x5e432987ff02aa0fd417282ef05f626945639641155506560aa819d01aa2d340078b470e5e00345468e7921f61a0c555817d052e0cb45cb415581aa2d340068a8d15f209cc0078b4726c6205c5a28b21080e06540aa8b0e832b1cbc6ca8421226226620aad363102e101c0bc893902a905e60ce8af901aa2d340078b470e5e4d8c40b8b45001a2a344f289c1242a20045558365052e0cb462082bd169253c41fd90f5158d05569b18817080e067406a8b4d001e2d1c397800d151a39e487d8683155605f414b832d058201d44ec40fd852e0d94341817d1bf101b63f58b50801b003403681d1080d003607e800d02f1008e3f28b50801b003453680770dce2d340078b4716aa2d2419a82b300da17145a8872f004635a46cb8b33133625cc9324023801a29b403b86e7169a003c5a38b510e5e01b42ee85db10322be419a82b30a162d545a492110b8a07244f287670eca008c0b18b33088a055430682ad080221446ca80190691055628584450cb6291423481590032010e42a82ae8047003c5a3872f13ca25944b38e79128a38dc3408d95082210049328e711665003605e800d15560cac59e80230086055444a86d52802298469782550521055602180fd001a2aac19582b300da17140078b47169205545998445032a55fc296817d0aa61044342896f12ee307c61589210d5a11940d2864d1c42309a0cac00d011a2aaa0aacb3d016d010e0068aab167a01b42e2804302aa2ccc0b1c6f31d3505560078b47001a2aac19582b300862d2456380fd00da27945a885db0bba224440c881515f22d340b084c70a161cbc4b2899b2076365485c840080872d441089362801b003c05e82a1001a2d240d18155166603f40218ac72436058a006c0fd02aa2ccc036800f168e230c5a681fb000e20645a88af90bb61774397800d063e0acc3f58d6910e61d6c91f83d3102606942ff8980801b0ddc17e8161166602f44f28ac70f6e06541d483ab001a23e44cd83f504e2100419987652195003673c8885128a4494066902b001907ee07e8659161e0acc9e28331158e486c57c415580da17149328e9b16a2104403a8155001e2d1c39787e50d02001c4bc881911b62be417e891282c707f400340fd94b62d12036c06d01ab20540bc4077866a223a036cb5100da03f45a2406d82c62c8406a8aab00ee2d2436a806d138a21145a6864b03f62be419888190566325c56d41fb8c9609f403bcb4d001e2d1c39780d51556058c59087cf13ca1f94003881710322d1457c8377242a27044e189c5138e326473c88d512fe38dc422884d224a32d43408513030e10440fd8b0f1d260acc78b93c505ca29b456389131e4e01dc23c83ab0c220b9a0fdcb4d001e2d1c3f28007102e2d144f28e5303f629b481c8b330a52357a159c7cf161e3a4c76841fb8e5e11346c789e302b2057c0f7c27f09350376294857924ca3d0c2fc40d582c62c840078b4706562cf458780dd16ae14a406a8c9716a22d345a287e5000e206457c81fb1ca629b407694390126598c0f784cd0bf204a416241fb92ca258c73c8c99196a462479e817d06ca5bfa06ec8c303a22ccc5a881fb15f2206406e41fb969a07ec13ecb4907c620bc108c0bf1ec107ee0b18b21167a2c3c5a2850b0656003c5a389e5088a1964003881916a22be43978e290fce341c3068b4b0eb6126c0fd87e3042229b4076809303de45d4162944b0a5a0a5c53a94f684231cbc0b0884b089a09c44b88c991b1e46241bd827e83f7003c5a3816316422cf45878659000e2d44397881915f20cac4f285930fb629b40118161109611341338971259607fa0aac1551699058e0fd8b5103a22d140b18a6d001e2d1c397929924222c3a0e8c81702f1058e5a881631556003c5a381d1161e32e42ca8583168a2ccc06e8819102a2be45a68211169209f442b8de10fd62b1c4b2887307a62514197427d8e5e05844f2860d04fa25944cd89c10cba144c8c4912906f60cca13ec6090c1a1cbc05e89e51cf224e44a2897f0d021a0c9d4853b083605f403a80792afe103c5638a97030a08641c4421181ba07f605f88ce83a307440fdc8c3169907460078b47084244c44b18a5b168a4d8c7298ac282f303745a8416396a201ec29d8939138201b40aac7e50a8101b60078b47169a1cbc3f2921515b9003e00780438c5e2be2007c7cf26ba001c40b881500da2aac0078b0f0dbe5cac021802102aa3a4c216847082ab4d740038815008601b4555800f161e5cac01086df102e058c3ef815508220acc0bc415593ca4d740038b51102e2d1440a8b4d00da2aac0078b0f2e5629b40218a8d080e2c840b18315158e14e4183827302c224fc631884d12c63f0487f8155176a19741bc833282f328dc34c849502f234b43aa41798d321254248874920ed058e9ae8007102e2d140368aab001e2c3c59084070dbe0acc467816318c6098429c819d00ea104414b8699057e0e3c8914163919e003c58786df1bc62ccc9ae8007102e2d140368aab2e5629b42038043151a0c1c40a8b4d04e605845a889e511ee258c7e090ff277619746f0973906ca0dac1bc839f066617fc4398bb5289a058c563404380da2aac0078b0f0dbe4d74003881507c632e40cc81fb09060acc34e400f80da2aac22f800f0b0a008c0bc804311562802021d35d000e20545a681791692) (ReplayFast.packedGroup 6 0xe840d34169828e0a5c1b283f511f214c44dc897f00c231cc356415f94f62a6c583827315aa2dd45b58ddd0b660db44c28aef2b32213456f814681db2d0421b8a9b15aa2c1c17781af16be27cc074ca7b162206f48c687210b9a12d44a3894b0a0622ec473826d0939034646780270da6034400987dd0dd6067440b8435038a48fa068c7dd004e1b4c375926e817f2c1c54d8ab905f62dacacc827306820d9c4c889b511ae33241d288bb11ee0ab40e98fc1216d009e40a80268113004c1ea815e804f009c0b48b6b01121a8c5c18b1b102e2d7c53d833f002600343f9819d10322c1c58880bf01a21d6c07489cf0cb616944b2816311c200d4b4580ed2862203c0afc20f246a1c6426185f881db1d6c76e91c518320e7c56a809905e20b32074c0d10eb6004c40b8b1b067e009c53d808902d2206458880bf160e067400685ff0b523b748e28b17073e2b544b282f1127223844ae82cd1fb61692068c013102e2c6c19f8b5f004e02245c1816916d6206458880bf160e003406885ff0b522c5c0af89650b4a25fc61793c681a3004c0ce87f3001a273c32d85a512ca15e4294897f0d4e10ec9e3856f286201a40359192817f2d7c21b849f1681022600987f3103203442e28b750112009c0b48b6b1706205c0098679017e1e3c78d8b6924ca10da068cb75119e009c53d8b1b102e03444b38819162d034605f8a9b002e2e0c40b833f1176247c234843b243e069440c8937160d02265c18b1b004e05a45b5881714f60cfc0098407165e25743cc893b17da247c6a68ff116fa02fc54d402784fa2e0c58d881716be004c4f9802716ea03442038b2f01da02245b5895d1a6a1ed4631873112c612aa044c0ed0eb6233c0138b751636205c5af8b83002600340688b2f0b8e2d042c38407067e0224129867706aa2a6c0128ad50e2e1c5413982ef035e547c34f817d1256073458980e881db009c5ba8b1b102e2d7c5c18013001a034459785c71682101c19f80ed02bf2c6c5b5895d0f3234d43da893b0e6238dc8d782d281db2c6c40b80ed16bd034606888ce81db02241298a9b02de2b52068c0d101da021c35940ed81a2009c1f1808904a6161433b8ab925060a7c77640d18b262c6c5c1802716ea205c5af83e3067e004c006843716825afc24f91f502be05644a18947128a25c471b891f17f6259471a846922ba3f4420880150b8a03b42a58ab90f8e034404481090d3e2a6c4958e5f235d03465ba89f316d619c489281ee804f205c5af8b8307c62c6c19f8013004e2d540688593153600945b580ed1572566411e8b7d0cf21e3c5b481ad1cfa1c7c097892f102e004c26183b30bf106b65c18b5f047a2df433c82fb133622e446a8945228e26440d28aef0d8610ec4d5843725c5009e01381fd1535009e58d881716be2cbc009840717060cfc00681c9035a457432a8b410bfe009c0e88b6b12ba1e6449d8bed123e35342328b7d0876487ca1a944c83a32c6c40b833f16be2e0c0098407165e06b432a85ff0392074446741ad92ca259c49c8e370a72257473e84110e3e2a0a0b4cb8301122a6c58d881716be004c53d8819160e2c440b486c701a2101c4bd4169860e205c5af8b1b17060cfc009800d16ea05a424385c5080e2d042d79265110e1044aff40d181122a6c58d8b83102e0cfc0d68ab90d8e19d40688fb1034a3f34208821114f6005c1808ff1124622fc6df827d90322c1a108c6c70cea03440448fb10a862a940e140d1835a2ae436386750112009440b85790a5229c440c8959160e10ec6f5887306ce3b6405580d0835b0f743a68b830d8e2064583808915362c6c40b8b5f00260034203897b14f60cb452787e3168226743ad88cf1f5e158c0e84089903202241088ab90e9a06b2108c6e104fa28c453d8819160e022416f8ad505e219d4009800d04222cbc40b8b5f131e05f460a40898dc209f45188a7b04222cbc40b8013080e20645af800d01122ae4a108c6312c6205458b427d8026084458d881716be101c21b81fd2b5625144b28ddb140908460fe801304fa2d0440b843716361b8403b8819042109f640b8b5f16361b8403b8819162215e42948815067e09f432d8b170bfe171460c80610a9d09f640b86e1192e0cac55c831f15aa206403b8b11160e25b44268d5b0bb22bba108d5ab128a259440b8b5f0026003440a8369170507ee17e81c908be205c5af8013001a101c597913f00f6508421b86030c0e16c449f88a9003a213418f885115aa2ed415641d18cee1b1c3c7944d07623ebc7208f09268a253438e934f238a070a0d1c6a914a24cb203ec07d08b1065608d852b2ea505e613f83de82ab10b4a2f87c71abd03f61818c7681ab0a1c466400f801a1f445a7400d96a24d8c40c936301aa205c5a68b45001a2a340078af904e606740aa8a6d01fa287c4a490af15560d941cf829706ba0d6ca7895b881fb067406a8b4d001e2d1c3979363102e003454688f911ee39e449c90fb19321a0c555817d052e03f459084071002581429d40fd81aa2d340068a8d15f209cc9b18817168a003c5a3872f11f638dc6ca8b0f1cfa13f447c8e790d02104487d8aab11ee32644a28155004206743e78e9301fa1234400843b0b8a19342ad9265166505560ca88f9001a2a3457c80d5169a003c5a3872f26c6205c0ca899b1cfa2d141398d95161e))) (q (q (ReplayFast.packedGroup 6 0x2e0c40c8b07102e2d7c2988ab313be02d4b58804d130a4dcc4268ade8087005400d8027102e2d7c009929d103229ec58388150086378c18f93c9062a2ae42928407165e44fc2ff827a8087009c00a929d01a2006c021858f278a00842da4043902e2d7c0138015253a29ec5a080d1002610dc40c8b11160e101c59782d9227e259455c8939128a0c5414a82610aba01d404c956724f1005640a88cf01a22dd400d802708be205c5af8013170600543ad87650ece010c40c806b1bc6160c18f93c9062a02fc577829b238a50c47c6820f232643d407c8c930ed612a438c406b804e006c0688043024220645ba8b83002a1d9c3b2875b08be205c5af806b0b1e4f1467c8021017e2bbc8e28f8d08ba2742035c81716be009c00d80d10086048453d8b4116ea004c006843710322c445838b83002a1d945b589f3080e2cbc16c913f12ca25b455c8939128a213414a82611f3215748f3964100ea01e420080c1246e2c0a021c027102e004c56a80cd14f601ac2c1858f00862d02035c0cd14f62e0c00a875b119e006c0138013001a205c3f1881905ca2c1c58880df18c22ae40fd80e900d60672074cb11160e29ec56a8b5f13e610dc5a081bd231a1734390894b0f522134206406b902e004c2ba8bd7053e01341ea820f00d6464a06fc0d10036206458387e3019a29ec5ba8ad516d62e0c4678027102e2d7c009800d153600840768337035e2b340ba843b028e1ab41b286b513090336068801b004e205c066401581a2006c013881701be005453d80cd8b3648443f18819065a069a035c35b00c603e464985f91d3500565c180df02d202f440b88cf10322c44068802716be2dac0af8b070036378c1958ab903f607241728ad5002600344f98015087619c44be8983130a25fc4b88cc3108a21344cd9125176a01ac7f585ff0c06181c55982e7013235d413f406b95aa205c5af8013001a27cc20f865b0666026c82a80e8802b160c40b8dbb185a2b34a18809900d201ac00a9193019a21cc4408bbd1b1105a656a8b6b01a22dd440b8b5f0026003421b8b41231a027c4a18947129625144b88e3717f6222c4b28feb1bba107c0748043880e010a074ca9b017a2dac013845f102e2cf440c8ab909622c4489281970199037e5b580d116ea2e0c467801b004e205c009800d10322c1c06f87330e6203a421b8b41024229ec0b4858f278a393467c80210e4e10ec5ed89d127f60e7c1e989b482d32d0421b8b5f13e6101c5978e4d0892111c6f08965127225144bf826123ce01e420741218b362e72074c01b01a220645838b6b16ea2e0c01388170026378c1728321063e0c5453d8a9b1572566413980e9080e2cbc4de8b2a81d3378c9e482e50b06205c2ba955f17b609ec21d8569053a0b8c0d281cd18121aaa06fc819160e2e0c01380e90b06037a074c01b1032009c4f78cf91bd9037e0688b751682205c0098437004e2d7c006858f0b3639342038b2f14f611246f0896512ce24e44a28e3704c2479c03c845481a3009c068801b1346484446780db802619e43c786bd0d76114426282590385034640c8b07102a2e0c00d8027102e2d7c009800d14f62c4406880df086e2d040748b3d0b1e269454d8021053233e41728ad514ee4634390894b09fa222c4268495240a4eec7e08429085a01d41cf836501b64b6a074c817004e006c40a80d101be20645888b071706004c203851f0379037e3b78de324da13b2068c819102e2c4453d8b07102a2e0c00d80271572034406f81fb1d0615c206fc453102a205c9e3943313ae202c06f802081a329ec40b80131682034420388cf0cf21e3c55c801b102e2d7c009800d0d7a1aec0d2843b03aa2b5414e88cf0a5a2f72068c81716be29ec009843710322c4458388151706006c0138657037a2594396851f11722a6c010852516d6233cacc86790f1e32540f64043902e2d7c009800d120609f200dc0270dbe1b9400d8f4b0da62dd43758b8301a2206437e401b804e1bac54d86d316ea034456a81af0dca2e0c36f8b6b102e2d7c009800d13e6206458382ef024210dc5a080e9002604845a08817086e009c3758a9b01a22b5440c8b0705de1b945c182730da62dd40d786df16d62d7c4f981a702d21d943b380430d5a111c00d88f9117225148a3890703020c9c429401b804e1b4c5ba86e51706205c5af86df16d61bac54d80d115aa20645838013024210dc5a081a702d21d9c3b28175052e02f43ee82ef04e606bc22f8d63055a21444dc801b00ea024c6df8b2f13e222da021c2ef1306261445088bf109a241c6b1804282d30bbc1398ddd130626144bf88a1117e21344cd8907198a358c3d888510752140c15641218fba009c3758a9b0dca2e0c40c8b0704e6034456a86d316ea1b7c5b5881716be004c2c18169034e05d414b86b90242101c597875b1bba5d3c1b6897d0cfe05f463182d682eb2b5458382ef035e21ccae1925682432f5c14b812102e9069e54d8ad5160e0bbc5c1827316ea06bc5b58b5f13e62ae4acc8eed06da451c1a08b5d0eca22dc45a88bb11d625c46648c1f11f637c494586ad1ac61cc41ba840b081d05a601385830fba1bac54d80d115aa206458382ef0dca2e0c13986d316ea06bc36f8b6b102e2d7c009800d14f62c440b78169157256640f6898f116e2cbc2948b6682df2c1c56a887324ae) (ReplayFast.packedGroup 6 0x163c2958b6b17062dd45438a9b004a2ae4acc94cf00862b54467829b045e2dd400a801b14f614d400b8b6b171627cc542939f0bda0834b83810500622c1c1168365009a3f0465288f9005a2d02021c87d1bb9009654d8041002a2e2c00b80272e12163c5ba8a87003629ec012819515aa0e9c17a81af1bba261447383b515de0a5c046964e808300545c58017004e5c24543804100861d440e58825188a0c544c44043802a2a1c5c58017004e5c2402096c30822179c064808d299e1fc454288ea8083032400d801517162cf441293c500c62c1c0528ad5159231f4ac585ff11c227349b34027802e2dac5ba8015150e117c0138bd50afe5b0cb5f84111d22162c87c8f4a804f005422f8b750c96010c2bc8b830a16005c5c581630b8a17b4291843b19ca260c42286550bfe58b200dc0150b26006c908807716aa1b9c5ba8079004e010c2948061012e3b22013c01500360cd490893630a56072cb61868d0f99006e00b801500360c84013804100d60184032882f150e37b438f81ca80cb006c03280610a56398455285930dca025e7228d5e80d700544af93a08083006c00a8b8b2bfa28fc467402780360054a68801517161fbca7180eb16a1006e54d8593002e2dac00a8b8b15aa00845ba81af0036208c5c18ce112fa4d8c295895f16ce2ae200dc021003600545c580270a7e1b946224027960e2a6c56a8b75035e00545c5801716d62ae46a28dc70dca238c58d4021802a153400a8b8b290e5644a6e401b95aa223c1968ab9002e164c17280151512029454d8b6b17161fbc5a8852b00362dd427b8be68037223c1968593002a2e2c54482e500362e0c8528aef0fde2d441c288cf141e3c1490081c28037005c00a80a50f4626d4a438d4506e64d8a00bc01b002e008404b86c70cea009c0208599111202aa020c0970042009c2c5806b10422e0c33a86c7160e006c58d8015171629ec05f8a9b123623ec0208cf9157241e41ec8aee8083025c010802700d61b1c05f858b008219d400a8b8b066e4e843f680b70f8502fe04b8021004e19d43638015171603ec3f78b510fda02de1ca8b7c812f009400a8b8b012e046c9ad40978cee0054030852b0f9a0a7ca67402596fa00543f68b8a804301ac00b80151716025c42d802100c214ac032829b13be5212010c01500d6005c04b885b14f60094a4f8b5f160e006c597859f19f22ae489f8021080d025e012809715aa2a940134097802a009405b8097153601dc41f40b7802a161441f409783920b1c01280170036025c5ba86750157150c52b409780d62c1c17781c9002a2e2c1d682c7002e006c351804303b205ec3ad86770212551c573406b802a4d8c0358b75002a19d43af94ce80d7209400b801b002a208c021c41d1705009600b801b002a1b6436385b6802f010c4118043002e1d34012853114f62ae433a86d910422d7c03580210af214748f8851a80432c1c00a8b8b00422cba035c01500862084583802514f6005c3a68ab916be22340358b2f080e44fa035c043002e009429886750af2419c28e40258086005c00d806b002a4d8c41186d90cea1d3401288210a5e08c405580e50861005e0358a9b00861b64410801517162dd400b8587149e316c4118ab906422c1c56a8d4b0fde2df45a886770e863fe404b83850462082c02640178086208c53d80431042006c5838b11017e005c05b8096802f00545c580170a521fc457796372909005e02186d910422d7c00a888d00d62a6c183801b1636005c59784071bc244fc4b28ab9052a042c18a8ae480d7010c36c882116be0054127882314f62c1c03580bf063e325c597811b080e22346f0913f12ca2ae449c88fc817f005428e857902364e82035c01500862084411824f0e9a0b7c28e857915ea25049d04061802a4e82021c015107e005400d8579008614a45c58061192e0ffc1fc806b0f9a01e614f806480d71f2486e8e5729b901862bc801b00d64374030813e80d726ac032c015299d010e00a882f008601ac3308e9b00ca272a035cc190af2005403090c726c5010e00a8b8b0cee521200dc015107e006c2c186df0a522c944674027802a20fa00dc015107e2ad400d40219282566c439401b802a006c010831b12a220fa010c01b002a0084a4d93c904690086583801b253a29ec36f801517162d7ca4f8b110042163c08d8b2f05b201ac89f8965157224e409185390fda104427d4021802a527c5af8b0700364a7453d86df159633e49e48ab90b6a046c597806b227d006e00a8b8b0036166c908972b0c1e351441087ef16a2025c1c2875302a9006e00a801b104a208c279401b802a216c41f90b326c50056009881716be009c00a804315aa008421b8b4100d6006caf5881914f63804583401b8026205c01380d1002a00840358043003620640de972b119e0424067406b8b8a15ec20340218086005400d8027102e004c6f1858310320084294842d206603742a88d5f03d62422010c015004e206458388151706160c02180d1102e008478b8a4b14f62c440fd8ab88043005401380d10036004c010972b119e0d540674021802a009c40c8b07102a2e0c54d827300862b540688b75035e205c00984070036378c172858316be29ec5888021066e05bc56682970876113c03585ff0ace195c4ef896512fe5ac2035c015052e03445ba8027102a)) (q (ReplayFast.packedGroup 6 0x38dc5fd963f1986211430881111642101c731842300fe106c13f8a6d10a60b9c185838b17f101a60068b4f06ca01a455587d128b226a40be822318c6032c79d8111852e37e2065c9e51642101c21187eb0a7604441c04069801a2d3c6d187e516a62be41b88ae1078600345a78b451e6e2c8495d8a8d06fa0dfc4f282a3030e0a9c3e989a9135e26c471b8bfb2c7e330c0a387b31b2a12cc1998b0f032e09dc142812d0ffe22b448785cb084a102c03480f900c61ab4ae581b714da026c065414792e24aec13a8485119504fe3978075054e0a943e989a912e23264340880108220ac209ec6e30cee25d2098c27304d600345a78d17134e2ef44d78bfb13ca597435486a702ee0e241938d65115d048e0348362824300343ea8b4e8237209c57c40e9801a2d3c4b4800d169e177c0748aab05fe48543ea84bb1c5d03a60068b4f0fd62b8414b80e906120bcc1858a8d158e29b49cb83d326c503a63f58ae126c600345a787d51352318c4018297033603a429889df1ec502f62ef82ff18f21f5425d9643135101fe05e82a1001a2d3c4f287d11352318c0848b0f0242015c57c837b0336088c145887700fe046a090c00d169e1f444d48c6306ca05f418982c500ea046e3ff853a821f00345a7810f15560a9c3ff8d38821f2be4111800d169e1f4c4d48109161e318c16389e50542015c53686a503361fac1c041098e5e47f2075c00d169e1f444d48c6303361cbc4f282f701d617846d0800d169e1f444d4897113ca06040c5868108361162075c7d11352318c0cd8c990e5e14e429d8da31002106c08881810316116200dc00d169e1cbc3e889a91932318c087819b0a6a006c00285391b46106c1c5401b801a2d3c39787d11352318c546801b06ca0ddc55583110ffe14ec8c58da280372a340068b4f0fa226a464c87eb15c226bc5fd8535090220043f28683168a288c0768aab05fe006a072c00d169e003c4d48c631932043c39789710336269c5de89af1c6e14d4179810b01ca1f94894837916a6042402180ea81cb0bcc072800a821f17848b191888217269c61589af1c6e28a450d8eab0409042639780130fce35045a58b0f04a20f5c319944c81f700345a782f30a6a066416082bd00ea0d9469c853d008610446338b4881db0a5c40183d30622213c16d8eb115c606946c880eb96ee004c5a440e9968e004c5b640e581420b3409d90d0806714f4a7d807e80231b2433a842d1a4a14b49a5858f01a2039401980e926c61e3c35b801103b503a6364867519da03943a1852d2696163ca2788290d9219d467680e50a5a4d2c2c7803301a22f743c7811505aa4ecc28a8f7081cb14b435b94c281bf20749b140d181be1b2433a8ced01a21d0c3a9852d269616442c7842d1f9a0a6404a95610aa600bc08e82bf067a207477f863681bf1b2433a842d01ba0a547e640dd8cea272a068c52d01a20a645ee86c9085a14b43ba867519da4da472140d18d9219d457440cf8a5a152c2a784292b6d03362968cfe819300fca1e40c18666197205fca8d00262a7205bc0b70ba2173c4f0827e816f279459085df04fd010e3fd800d169e1f4c4d487eb15c226bc71b8513136621344d38c2b17f625c459085e10bbe279477b87e51ec601ac04e827f14a209c43b287b307ea0ab422b8893125a05942868db31cc6010c5a385312c6d0276351849b05ce1eb426b810080d726cc42689a7177a0eac07983ee80372c842ef85e10ff63d8c9b18407012e05cc0068b4f0faa26bc71b8bfb199201ac526881f013a02ac29b8c01151a25c43408b4700361e7c16a81890ac9006e0068b4f0faa26cc42689af17f638dc59085e10bbe3bdc4f28513016e1d94060821d1ada02fc00d40c193ca00345a78b210bbe17843ea89af1c6e2fec05b8765168e26cc42689a7177a247c0be8a8d04fe0a14429891505ce229c00c8193000246e435680bf04ce1ea42358b0f08961b8c00f8d6503fe0c7453440bf87da04c41fa40b794a21aa41428177233102ae4f2875b0f1e1e5c3ca879f009a1a9c09687ad0f5e135c200409790364d8a03dc00d169e2c8403d8c63060a332429d806b8ffe0aaa021c5a3163d001618487d304e626cc426806b061209cc3e989b3109a00244d78e37000a1fec6d8400986f6043a002c3090fa626bc71b800904e622ec00289b3109a010c09887ff07e9002639a8a10800b001400481d2808709341cf83090fa626cc42689af117638dc1398ef70fd201e401f828d051e0ab4478889912661fac13b873706f239f43f387e507ea143423a83bb02ca06bc0214079880e138c3b2876909c21d843cf8a231c7604f4a26862d166501de18487d313662134139806b8ffe0fb2032c27f0de901860b283f480870c347fa404182da0c4c1c383bd104e08a2018c2f31352332415589b3109a46a4793906f050900b63cb9430804b00fc4664017a84650c200ac015002e20fa010cb2f080e2fa200dc02502c9005e016801b0af200540108017104620841d3402d8042005c00d8015104614742c5885a804300545c580170042233cafe935d150a08bc517939f275e3c1410681050e3208b4aba4027851e24ca012c28d1131005e00a93630a5600545c580170fda1fc45be959115dd005e00a9363002a2e2c01397090b1e010400b86eb157d005e0208b5f002a2e2c00b80272e12) (ReplayFast.packedGroup 6 0x19dc877824681cb165c1418af901ca007c5a386e30925016e02d8aaa82df18b40b741238536048a0bac80f02df4d745a94169801e2d420b3c80b26c5055618c829b04ad051eb7987be8243098c08dc14f09f20132089c20f041a03fc02684a30305024e26581de80ff003c090405396662b1c6d98a6c80830a2c44c400f801a2d3c172807f001e0104590805b15f2044c546830d05ee29b456380930b1a15245b789b700a5044e0898b4d00fe003c0208b2100b6051c57c411380fe003c0208b210236016e0068b4f06120bcc1858a8d158e29b414a816680830674007807f05ca00345a782970082016c5a381991d9e0b0457c830b010a29b202dc07f001e01040068b4f02262b1c179815500b62be2084c1091351044e03f800f008200345a787d1135e2fec07688908037006c5f6811280b72c3c413842112622d32020c00d169e2a34186830905ee29b457c8041158d003e0068b4f00b62a341848af900fe003c065c3871e79003e03f800d169e016c54682f7158e0a541868a6d168a0b9415f8a3b00ea2c841308c9f001d016e006807f169e032c5a3805b158e0bcc0b48af880b701fc0658b47001a2d3c02d8b21080e559c0b6c0750ba505a67678f3c82ab00345a782f305f22be40538a6c819700345a78b4500b62c84203807f05ca1f444d38c2b01960bcc18587eb158e29b4570829502aa1cbc5a6936307a6582c10f82dd0bfe386459941558fa226a463184811b460d940be895481972d14006805b16422d3c3e889a918c6101c03f82a115f205542408da32262088c06541558e5e031606f8b4c80b7003403f8b4f00b62b1c17982f915f229b4b12819c80b701fc0068b4f052a016c5a687d1135225c40aa8a6d018a3cea0b1c50b0e5e432c6ca824504e9055603f852724064b2c5a3405b80fe0a540068b4f02aa2c3c17288ab168e1f444d787e717f62d2c5128b4901be2be41858a6d01264484901852d046e05f402d84112872154c5999387088a1ab437f9362818b01fc172800d169e0c2c0628af882ab01fc79e936302aa2d34488829705ca00345a782f306162b1c53683d307b6582a0aac00d0f4620cc0a3cf3d00fe0b940068b4f018b3b3c63680c5168d01fe555800d169e0c1453682ed158e0bfc57c82e500fe471c79d407f8fe600345a78b33060a29b41768ac706062a3417f8af905ca3cf49b183bd053606ec66f8ea50fa2026402689a70c324fea004c00d169e0bcc4f2872f022601e400487d317da38dc5fd8001036626a44d386810d06373c3568c99177a061416583ab0936243404d918900863a8c03f853508c2109204dc37b07ca09fc25987b280ff1cbc0068b4f022638dc3d6875b1cfa2a343d9807f17da1a0c0c28e5901362aac000817d17f618443f28b5307c61e8c4f2800f134e2ef43f58ae1052e051c56382f3059e0b2c04c813707ca103c02185dd24062d1464487b6828f0c448e2884f02bd044e0068d0d169d01fe0068b4f01362aac03f85c51d46177c2ed8bed16422d144d7852d1b3a03ceb048a6c81371cbc17f81871b4101fe0068b4f00fe25a48c4407f8e5e00345a7807f0d0636844b883eb051101fe397807f0f66266c65e800e80ff0604546817d06ca1cbc0068b4f07d60f943e989a9134e25c45de81472bee2b1a004c00d169e1cbc5cc89a912e201e434189af1c6e2fec30886812c7e269c5de8c9905e60b1c4f280091cfa1ecc13880f31d46462490a806907ca2aac0c8807f059a228c536809b055903ce3978b99135225c434189af2c7e2fec71b8c9905e6044c3ff806b013a03cc1a241138e5e462490a837b08b500260068b4f0e5e2e644d4897100f21a0c4d78e3717f61844340963f134e2ef464c82f313ca12cc0049189225248541bd845b04fe2f9c1d582e680131cbc0068b4f173226a44b880790d0212cc34189af2c7e26cc4268bfb1c6e0bcc3ff806b013a229448280f30346010c3d4853507ea002432985e281e72e644d78e370e5e2fec30889a7177a26a44b882f3224a2ce4089800a80f300345a78b99135e38dc4d48c9912e22794179872f00f229443d790cb04d61a0c34080f309662aac1bb8b39242a01ac1f0811306660dba079c7a3001a2d3c39787eb15c22d245cc89af1c6e01e43d780f304d629440aa89a7177a26a44b882f307c61a0c7b193630f1e05a2079c00d169e2e644d38bbd135225c417983e31cb2051c3419159073e061c5a987e715562d2c14b86790f1e058ca264079969200345a78b99134e2ef44d78e37135232644b882f30e5e03cc3b084db16961ecc33c816d028e1a0c1cf83e5030e46245558f4100f105b60068b4f173226bc71b872f01e6136c3d9827113ca1fac3b48b530ec22d2c01e875b02aa2d244d38bbd135232644b88ae105e60f8c3d186830d0205a45558b39242a0f840898ea306de192c41941698cf20a8414b8191114622b40dc82cb073e204c0b1ceb9041e057e571883282ab00345a78b99135e38dc3978db11cfa136c079c00d169e1f9c3f280f2828f396416540f3973226cc42689a7177a26bc71b89a912e20bcc397915f0ef611d44ca80f3075622cc1f982cb04e639640dc407f82fa00343f58ae1052e0f8c1b2807f1642059c2fd4069801a2d3c6d1817d00d20ddc555836b15c20de41bd8b45001a2d3c1b289e50fa226a44d789b112e2)))) (q (q (q (ReplayFast.packedGroup 6 0x2fec63187ad00ca0a0c57c8011001a2d3c0118b51001e1f4c4d48c9900c21fac57089af17f638dc29a800526c61fcc3ff80ab238a010c56340658bea0402030c5e106f62002020cb510fd62b84078801a807b006c0088535000a08045878b51007a2d1c33a8c6718260d1a01ec023001a2d3c00881090fa1006e5a8803d001a2d3c008828315f2008c29a864b13ca003c3ea89a9134e26cc6318bbd109a45949948061158e006c55587e1017a01eca078041296d006e0068b4f0022008c007828315f22ccc3ea8061158e1fac5709363100626cc42689a7185626bc45d89a918c6006c5a3803d0c960a5c0328a8d04e601dc7e487e70a760d945a58075058605f40e681a5035e06ac5a4921f0f1e10ec0e0855f1c76135409c845680cb00345a780110046003c1418af916661f540308ac70fd62b8414b89a7177a26a4631801b168e00f407d832917d629b2030d3631ec2008c01e800f05062be40068b4f00221f544d9884d265226a463191650a6a001432589e50fd62b848e28b15025a018455580bd00f60194a0740619ec2001401187eb15c20f4ca26829b068600345a7828315f2003c3ea89b3109a26bc5fd803d01da2a340e2806f0aa900f6011801105062be45a8803d168e006e00d8009158d00f633e800d169e0044599828315f2008c0b487d5134e30ac04d87a310562d444d78bfb1c6e26a463180050c961fac0308ae1007a0ea4135824d04922b1c3d896070f5e47148b38b4b0ff61e3c63c8b492cba1abc2fa84271dce143204dc13702761572030c09b16a2008c3d1800d050620ac3f5880300222d3c57c8b3302d21f544d9884d134e30ac29a864b13ca1fec2ef810b05ce0ab422b80c9112636cc2f08401016e0de4030409b80461e8c006828310562d440088b4f15f205a43ea89af17f638dc4d48c99073e00144f28c790fce2d2ca268b4901ca1c7c400809d06f2026a072cb5100461e8c006828310561fac5708b4f15f2004459981690faa26a464c8c7908221f9c5a5867701ca2aac14b8005073e51345a48803134e30ac4d788bb0d3e05f40cc8a8d232e09cc0e681af158e03248f5921281cb4854b6991e8812b14c4302405b8a7647dc29e84b91fee09da008d35d16a6004440d8b4c80230a0c57c8b5100da2b843f38b4b01d62b1c0048b4700221f2cb1b401196a20a0c57c8b210fce2d2c0758ac700122d1c33b92831666004406e8b48802300345a78011161e0a0c57c809515562d441bb8b2100b61f4c0758ac700d648844d38bbd135e2fec71b935d0c962794072870708ae14043b281310f6103ae5a88b2100b600345a78011161e1f4c3f38b4b135e2fec0368ae126ba2d4c0029399238a2ccc3ad878f1609025e21d8a40812b2c8402d800d169e02545a387d3135e2fec0118011161e2c849ae8b53000a0a0c57c8b51033a00245639399238a03ac599875b16090256590805b001a2d3c0ce87f3012e0a5c5a687d3135e22ec08691230be60e3c04a80f30585043633b8b21021a17c42f98146821b19dc14b8b21019e03cc34f82c3085e02540a340f380222c3c590828315f205f40cc8a8d0a5a275407940cfa4ea10bc34f82bb097d016e1418af9001a2d3c17f805a80232c840088b49019e008c1418ac70b1201445a98175001a2d3c1418af905e61f4c4d38bbd0eb61d745a5817b16661d9c3b289b3109a00143258813073e05fc050809f055a224c5a88009021a2d1c0b28eb7281e2aaa0bfc9a7177a00345a782831d1e2be20bdc00d169e0a0c57c82f3000a322431588130132052c6c4804d07aa2b820bac00d169e0a0c57c82f30fa626bc5fd8ddd151a0a0c57c858916a21fcc004813d168d01460068b4f15f22b1c17987d3134e2ef44e4878d0ec6014462982cd08e6156459940cf80222c843f98589169205d49b580ce82eb2d440068b4f000a003c3f28b530fd62b8414d91c507a608343ad8123237a32b20b7cb4b02cf1f9c5a84011812e00440758803001a0a0c41540eb800a2d4c03ccb510fd62b848e2878f0fe500461418af9158e2c840088b4716a20024011c0971699001604b800500462d4c571828315f22d340ba81670cc619845a887eb15c20a6c3f9822d041e00cc75c8b470f8e006c031854f164100ce10786771d7100160068b4f05062be45a6816f166617fc4f28ac705e6001458787d9135e269c5fd80e500662d1c03c8b5081cb30ac21e8445176615843b2846e80670a0c57c85ff02ce05bc5a6802316a62b8c5638005006600345a782f3161e2ccc3ec89a718562ef42ad800d169e0a0c57c82f302de2ccc0b3843b088a2d2433a852d0d86069474f86b715c100ce5878b33001a2d3c17987d9134e30ac21e89af117626a4631823f13ca2c846d98e3b21a2139c21d8441014219d416a82af0d862a3443a8317034a09cc6df81cd08c605fc0194005801a2d3c1418af9158e0bcc0118b530c662b8c5a6816f166605d40b385ff16a201fc4d789a70fd62fec6158ae100122d1c00287c70f9636cc53686650a5a2c8471d843b01ca16fc5468b4929e635745a5400585062be45a68ac716a200245a380050b1219848194005958e2d440068b4f169a0a0c57c82f300fe1fac57089a7185626a4631816f166617fc5908db31c764344536843b0132165c332866701ca2a3400280eb0fce14ec5a38b4b00ea) (ReplayFast.packedGroup 6 0x528a032c509210d01864f2840904821aa2029c005168a1ebc8d6871f0e5e2c3c5a3867713f500f67b18061034a0d04546803d158e0a6c1de86a3268200143f2805316a501861a08a8d007a00345a7800f0fa626bc5fd8bc916961aa4021cac7077a1a8c002875b0ec62d4c8e2804300a650c4107812280a70a6c21a81c51d521552021c3bd238a0a6c66f82e307fe071400b85b8807b00345a7800f0fa6269c5de83e3035e0b2c167813704ba45b2008c0df169a00440ce402b80d21a02008cb51001a2d3c007803d0faa26a44b88ac700562d2c1f18387002201445a38cb5008605f40888b2080a30a5c4ef4043801e00345a78005168a1cbc65a810f090100465a8800d169e003c01e87d5134e30ac5638005168a14b400883c50a622cca008c387052e00445a48b51001a2d3c007803d0faa26c442289af11762b1c0028b4513ca2c842038d3900ea0b0c15f817d064a0c8c5368a8d0d4a06bc0e68c3904d209bc06380c08083279c38c80f91e0900460629363000a00442038b51001a2d3c007803d0faa26c442289a718562ef4563802b16962d140208043034a37f4a2685ff00a6376c02b8b0e808700f45a8800d169e003c3ea89a918c600445908005168a01041308075166600ac5a5878f019619e44d38c2b243e1af421d8e3b1b6a2a5c2ff809900ae0c94a26859d27ce0ff49124041800a0044203802b169619e45a8800d169e003c01e87d5136221144d38bbd158e2d140a08b0f1bb617fca2683cd1bfa0f2c0d28521009900f6187819c80571be43f94023a88629b200dc80f2862083c044923518b1005e87a91c5041e50c2004c00516a2005c203806d15c2006c40e8b4d00122aac14d83d3145a2a340068b4f005603745a34017801a2d3c0368ae105360f4c00d8a2d151a20745a680091556001403c801716a2003c3ea89b1108a26a464c8c630b7217fc5a286570fce376c0a98b4b161e19e43c7802314da350c59080d1168e00ae0c6945880470a6c51683191d4a08a40aa93b306ca13c49688800803701e42ff8017166600345a78b51001e1f544d38c2b1c320b1c03c85ff002e2ccc0068b4f15f2006c555802316a20ddc0368ae107a60a6c00782e30a5a06fc5468d131fd22d1a011c00d000a2d445a7800f0faa26c442289a7185626a464c8c63168a2794590840720d6369405e855d242a47a4b9c80a3044a21e413b401b95f201b457083d3053600345a7800500f2005c5a8800f0faa269c6158b330bfe2d1400884070aba370c04c81f314d900460b382e9169500260068b51001e01e400b8b330bfe2d3c1e490d319150016015801b000a0044536858116a21f9c5a5800910262c540579374801300f45558041158e0a0c57c800d169e0bfc01187d3000a01b4570802b16a200245a38377136621341cf83d507ae3f242094011807a2aac0068b4f05062be40088a1d16a101060068b4f05062be4008803d15560bfc3e989a9003614d40028b51012a01ec536402b801a2d3c1418af9002200f455582ff0fa626c4661801b0a6a00140208ac7005601845a48043012a01440a98a6d149a5bd2030c02b0036001410040438086006c015857d16a61f940208ac7001a2d3c1418af90046004401e8aab05fe1f4c4d78e37000a192c4f28763012a29b479a95db0b8a12e433983c709fa0882028c57d26e9010e0068b4f05062be401e8aab00860042015cb530fca00f4555801105062be40068b4f0056010e17f87d3135233247fb402b802200345a78b0f05062be4011803d155601b45708041158e0a6c32589e500562d1c028806505c601840214065873e010a015c2ff0fa626bc48f89a912e244940154061801a2d3c1418af9002200f455582ff0fa626c4661801b0a6a02640588a6d149a0f9c6004051801a2d3c1418af9004600f4555806d15c20104563829b16a60bfc3e989af17f6006c3d181a503ce047c3548abd1691010e587800d169e0a0c57c803d155601b45708041158e0a6c00d8b5300220bfc3e989b3109a26bc48f89a9199225c432589e50fda46a45a5802b00c101065a9800d169e0a0c57c8023002200f455582ff0fa626cc42689a7177a27244d78bfb1352332400d85570f46192c16387e5075a46a47fb82cd00822d24028870713b615f409c8b0f0ee60eda020c00d169e0a0c57c8011007a2aac17f87d3135e247c4d4897100da2b8400d80050c9627941008b0f005601045a3402b8842576c718802b078d010614f8abc807b255c020803d008600345a7828315f22a3418480230fa626bc5fd8ac7169253cc5a5829700362d44004806183ce2d1a020c16f0082006a021c03d00360a545a887e71696010c14a8740808700345a7828315f22a3418487d30fce2d2c3f58ae1135e2fec00d800516921f945a991c50eb62c546aa91e4808314c444e403d807a2d240068b4f05062be4011800516a2003c0208b4700121fac3f28ac715c22d4c18891c5247e1d6cb874041801a2d3c0088b51001e1f4c4d78bfb007a2d2400d819900822c3c2be86e30fd62b840218b95082210acb0c92da8087006c01180050f8e19dc04b856a808306640068b4f004600445a880410e3e1c8c5a586770d3e10448ec4041804600f45a480430eba2d2c33b804080870a0c57c8011001a2d3c0118b51001e1f4c4d4803d169226bc71b801b01d2)) (q (ReplayFast.packedGroup 6 0x2b1c2ae91c5166650c400b8025045a08ec07c839c805727940028b450022176c2ee801d00860a1443a85d700022be41bb800f001a2d3c3ea89a9199200ac1554043800a0044203852d0b8a000457c8377001e00345a78b450faa26a466482ab00ea26cc42689a71856320c79e91fb1ada2d1c0b0851914da00e459986b709cd00f60028b450022176c2ee85d700022be41bb800f001a2d3c3ea89a919920aac4d9884d1906279443882771ada00ae0b08080803b00145a280110bb617740068b4f001e000457c87d5136621344d38bbd06ee320c9b18f3d13ca17fc32791c507ea503c6b68ac71dd60eac0f04011801a2d3c0078005168a000457c87d5136221144d38bbd135e2fec4d48c9906ee320c15093630fce3d8c79e87e513ca485438f8225007a00940158b0f0086014c51e80110bfe4714563806b003a2d24a26812f073e13bc92781a5243d0076383828d007e256c4c9862113c61de439a84aa802300f4150800115f200345a78005168a003c3ea89a91932485438f802500562c3c02183771906089466482ab136221144d38c2b177a4d8c3f38f3d0fca27947e79091094237a41c88011003a1c1c8e28ac680a700f4150800115f200345a78005168a003c3ea89a91932485438f802500562c3c021837719920aac4d88845134e30ac63193630fce3cf43f28bd71666014c2ff8fcf212219542ad8d3d0bea0042029d3631e7a2f5c59983d7025a269c5de89af17f61f9c7b187e5001e000457c8005001a4714a268ac7169220cc38387a3007e12244f14043801a2d3c0078005168a1f544d8884526c63cf426a84ff009a19545eb8609166500f60008af906ee003c0068b4f000a2d1464187d51352326490a8225136621344d88845135e2fec66493631ec61fac3f289e50eb61e3c3bf8b1516922d34096872f0e6a46dc08086a92372137c156828d114609dc477819309ba06bc1dd402b80022be41bb800f001a2d3c0028b4519061f544d48c99242a089438f8cc9055626cc42689a7177a318c15093631e7a2794012802b073e0f4c1eb940f09ba0fb47938ac7147a0564775924f09aa46e41ac82ad1f6500ae150800115f200345a78005001e1f544d48c99242a1c7c01293631ec600ac5999431026900ae7b1800115f200345a78005168a003c3ea89a91932485422f83771906089466482ab136221144d38c2b26c604d42ff88330caa156c3d184b7074500969b18f631e7a0004025820f07aa30fc38c8c9309510076351845f0bfe50c42738b32802300345a78005168a000457c82ff0faa26a4664871f197a2d2c1bb806d15c22d4c4f28b49001204bc9008ac7092e4a34018806b044a0e7c1d4828704fe04d417389930bfe50c441984ff16661e8c220877709c900065a88f6316a200045a480110fd62b849b1801987865132008cb511ec600045a4801126ba2d440068b4f001e00645a986410faa269c6158b330012011c2ff878f176e5122008c01115562d44006800500fe26a44d88845134e30ac64c8971168e00642ff800f169e2d144f2935d16a6190440e8b33169a47ec39782d11b421a040c387f52476116200ccb510fd600045a4801916a22b842989591140d0066006800516a2003c0008b49169e004455583e3168a279432185b915fa034c3ea800909ea13c44d489af12e2326471b881d169a00745a3801923f61cbc0e482d102de19e41288f39161e12b406a8162803b13d40009449169100660008b49151a00245a8801115562d1c02c81c3243e2d2a000cb511e764d8c47f800d000a003c5a7801115560f8c5a287d3135226bc4d88c631c6e211400e8b21080e0ae4000850900ca195432e87650ece04cc3c8835e800300345a78005168a0044555801d1642006400787d31352318c20387e716960ae44d78bfb1176269c1a086a313ca00041438a8d118a009429d8539054e401c103969b00fa102c0808d85008500964f2800d169e00145a28019001e1f4c4d482b904fe26c442289af17f6332435192a909020aa401284770816040200cc37d0e6e1202000c00d169e0044555800f000a1f4c4d48b45003a2c843f38b4b1e6e2d1c33b93630786101c63185390a761e440e482b9136221144d78bfb123e38dc66486a307c627941428855114e0064000807d0326102c154829f02020d941ae835b0eb6044c07c91230e290006142890f04fe0004a70842708124dc48d683df1b2900963b283de803b0044555800d169e003c00287d3135232644d88845007a07247b1805300c21d9c3b28cc3135e2fec71b83e3168a01a41be87fd0ffe00ac5a3801d0a121ecc32e865504ea04cc012401d839200140078b4513ca0a1413f840910aa02746ca801d161e055c09e859114d900ae007800d169e00143e989a912e200aa034c011155600345a7800f000a1f4c4d48c991362211401e81c900a6018429a89a7185626bc71b8cc912e20f8c5a289e518520aa403a8069100217142ed84bd0a1619345878519168e4494340813f050a15dc4878383166501a63b2800d169e003c00287d3136221145a289e50e6a1cdc3fd817880c30034002800f169e2d1416885dd06fe1e940374053807a07247b1800d169e0044555800f000a1f4c4d88845135e2fec71b89a9199232641f18b4500a60194034806105a217741bf87ab00df3be4614406986fa) (ReplayFast.packedGroup 6 0x264299801329a22e1c2e2802b24120ef41e084a7194a009456a80bb0b862d045c185ff0c4a43445af82ed1bd22ae402b8b1a8057001c00994d1053e02642998b87175e0d741b1970515720d9410784c31802170c53d85ff2a0602a45a08ad505da4342013c01329a200ac0078039004d003e9cf800f0bda126201cc5c50061009e2998013004e5342018c007165e05b45c3402b800e14cc00994d1170e1704252829f00e629fc03a8365276a49d45838ab905fe30a2013c29f00e5009600393630a6653445c594ad0f462e1c4f984d50f023fe4253946b0a22009c5b585c31682171454d85ff0c4a2d7c3e889a9134e26c44b88c63185621142ae8655013200ac39f91d10736041c38f8b2f1b463504436818b004900ae0038b870f9201cc03a853b01fa2cbc0468ab8804f001c5c38b8b295a53449b1946b0a66129c2e1862509d617fc5a08ff90a2200ac56a80390f9219e45ba80310fa2269c615855d1b66026453d8073010e349c0134039800e2e2ca56802b15aa4d8c5c394d1009651ac29984a70b8618945af80490bfe2d047fc8b6b0a221cfc8e88be3073604a438f8b2f053e45e401c8cb7013202ec76090d112860bb44b88ab91a82029c58d4039a6c62e2ca5685110e7e049c299807280574d8ca68802b275e008c02684a70a66041401c86250b8500e600394d126c600ac9d78023009a51ac5a08b87293e1f444d38c2b0aba026401ac00729a22a544164031800e2e1c5a0949f177500ae0038a2516ea0a6c5c3804707a208bc081861b06ba44342ff8629029a540c299851704be2d0482d8f050076133426480271c76156c172894705c23e9c5fd81a50e2a1d6c3584027800e14cc20b843b2d7e0684247807301c21682011c20f079e057200ec007170e1e8c53d8b0706162d044f980130002206c5af8b11086e1f546e189a7136226cc2e685c91856211442691e71d5a47cc32d843b003a2dd469e8447004a143c6b6892d055a0bac0d8820310c500763c286c0803719e41079201022a25aa00bc47905cd005614f870f1bd5004626884c30e31002625492290986154a003c00700120002007c52b2412144425385ed273e170c9da820d02420d843e494b2800f004c00387e500290036094839c80131fa400a4005800e2e22000cb5126c63d8c00680050002468c00d800916923cf40088aab052e4d8c7b1800f001a2d3c0028b4500022be400b812d17ae0f5c59981350faa17fc7838833134e26c46e192750f462ef4615884514da12b469e855b0caa11fc2248ac70a1e1c1c013401b9e7a00445558f63000a171420387fb00fe14b44d4805112e2023470d8b46802f0034002800110663cf40088aab26c63d8c0008af9000a2d140068b4f002e2c8400e8a3d07aa204c2ff80d31b86006c011401d9e7a00445558f63011a14b4877805126c6012c00e85ff28622ccc0008af9000a2d140068b4f1b8629b4004807f136221144d38c2b0a5a00445558f3d052e195c0a984e70b2255f48898209006a067c382402584fe35ea00ec4d5001a2d3c0008af900122d240088aab1ec63cf40288b4700fe269c5de829726c61f9c3f2800f13ca47149fd8ac7073e0b342ea8099166615cc03984ef069a0d5c0204017803a005c026401d80022be40028b45001e00345a787d5136221144d48c9918c634e479e801115560a5c9b18f6313ca0f540198813168e17fc8948f992122370c02e8284802f00345a78005168a000457c800f0faa26a46318539136221144d38c2b193234e43d1800916924d8c79e84d5002e2ccc00e8ac7238a17fc32a8d3d0fea48ec6c991290e1100760008af9000a2d14007800d169e1f544d888452e72269c5de89af17f61e8c0048b490fce1f94383803f13261de40048b4913ca141200bc00f001a2d3c3ea89a7177a26a4631801115564d8c7b18f3d0c7e47149fd8ac7073e0b34298809900a215cc5a3844f17d22c3a004c01d0a6200940068b4f26c60024563800115f2001400b8b21173226a463184071ec61e3c79e8ac1009a20cc29c84110cf2284c5878be9168e1b144934025801a2d3c9b18009158e000457c8005168a005c5908b99136221144d38c2b1352318c2038f630f1e19e479e8bd707ae04d42ff88330caa073c21d85f51ede2c3a00ecf631e7a004444e8aaa802f3d8c33c8011155616b479e4011a6c63d8c79e800f001a2d3c0028b4500022be44f283770faa320c4d489a702fa332461582ab00ea00442e284070bae17742ed852d002e135400e802500122b1c018839f026a17fc4198043050a21d40158bd7166636cc040402b8cf20134069820f240245542a98fed1f0d009600b80050022101c2e2800115f20ddc007800d169e2d143ea89a919920aac03a89b1108a269c61589af17f62d2461a80251666136c271865b02c200e453640259692005c0028011080e17140008af906ee003c0068b4f0faa26a466482ab00ea269c61589af17f630d40808b3308862c3c2bb846c803b005c00887fb001a2d3c0078005168a1f544d78e3726c63d8c3ad877f26622d3200bc0110ff600145a285db0bba00345a7800f00022be43ea89af1c6e4d8c7b189e5002e1d6c3bf8b15169a04b420087ae802f3d8c0068b4f001e000457c87d5136621344d38c2b06ee0a849b18f3d003a00f401583f5281e090c156806b026e))) (q (q (ReplayFast.packedGroup 6 0x43f48ad500464d8c025801d2862204a00ec0070e3e000c00087e9170e2dac69f80070e3e000c00087e915aa2e1c5b5819d00521a0c5f689af0fa60bcc17682f9160e2ae453d962500ae0072014c71f001e000c9b18029103e001c1f1800300021fa45a0804b00922b545c3817316d627cc0ce9363179a10dc3e889af134e26c471b8bfb185621148c691f3078a1fd453d843b005e2dd433c80190d761dc40e486d716360cfc83184bc805f001c5a08ad5170e27cc10c96bf0712015c0c38ab88053000c00087e90096009e38f800f15aa008c9b18025800e057c4094023800e000c00087e9170e05cc5b5819d26c64d7437c839f07aa0f5c1e1804d160e13541798b991b4200344d489af134e05dc4b88e37177a1a048af82cd0132008c5a080a1001600fc23a88b1189606e2011c00700021fa49b188331912101400ec7990b49002e0038b872b1a2a6c1798b99134e2ef416680991b4226cc42691a7135e38dc8af89a912e21a0400689f317d60efc050801314f6106c20c82ad16362cbc00588a3010e4cb423d83752771004e3eb89a9134e25c45de8681082a10ca007c0070e8a000c00087e90e3e2e1c0ce9363001e0a6c1e991c5103a206c5e687bb002600940119431003a1f4418e89a705ba30ac04c8016804b001c14d8b872c5e49d487a820f038a1552009c00700064d8c0ce91c5053600043f48b870cf24c5c8fc8e4b2c5e013493a8f06801f001c3a38745000600043f48b87033a4d8c56a800f1036207433c8bcd160e0bcc0098a9b2342495492e8fe3087631fc0d2800300021fa49b18bbd18560b2c8f9839f168250c4a264013800e000c00087e9033a4d8c40e8b070e8a2dac38f8b870392360cb17823913520a5c93a85fb12e2169434087990d9e036a007c00300021fa456a8b6b16ea003c003800300021fa45c387a326c64d7437c881d160e0bcc5cc83a90756269c615801318a232b42708779051e2652009c003033a4d8c1cf881b179a00043f481a50592004c00bd1d51681003e003800300021fa45c38b7515aa3c14083871f13e606749b1800f103a2c1c1798b99001a26a44d789a7136606d40d9897117f62ef4615884d0d061a0416691a7013200941ea83d7009a13540138b410142005a013c10713e614c414f80f900e6119c0458b2e804b000c0ce936310360044009c8130f7a1c2ca18401180021fa45a08437247627cc5a08c35044d003e003800300021fa456a8b8726c6069440e8b07001b0bcc5e08b988007004ca6881050005001600381c68007004ca68829f004a00341ae8361041a14cc53f800500221f940278002800b14cc0a7814b0b865ab40394003800e004ca68829f001a0d84106853314fe56145e6939f0b8a0d744d687e5000a000c4148b3116122db43d187d11c6226a44d884210846318c64c88450a7644a403a80730296013426a84a71022364a006c0070026534400787e5007200341c69275094a54b4ac2882c801b004ca688025001e1f9401c8c93006a0a7c006886f0a22009c116804d029e05341cc40278a2221bc29980130fca2aec5848005053e092c013803b024a01cc04c814d009a083c1b1839f0061009e003824b0a2214cc00987e515762c24002829f0b4e08348868233046e08ec38b839f2a7e334c33c802916ee563405f8b3903ee07e403a833b01b201ca006c5330026003c3f28abb29a2009401c8035000a0d9414f800d005e009c106910d00ea1c641cf8073094e1f4c04c9469134e01345de822d1c0a092a01cc013009d00d6009800f0fca001401a804f2bf100d6009800f0fca0014a6885a7070e0e3493a8b09094a0c2418582f32a5a02fc53e8ad72b0a02a401a400f800e004ca68829f170e003c583803906160bfc1798a7b15722b5401e8533155900e60038013001e2e1c01294d1053e00e493a84a5266e54b459785330b8a170c0088d39029a1a5a01cc0250026534414f8039045a14cc01e8073024a1bb43b5834b07a251da01ec01329a2009411680b3009a00442884039960e2ae400980a515aa00ac0038b870026534414f853300e600de04c803199021f82015c0071572045c5c34025800e004ca68829f004a1294253870d0e221c0c1b1836129ae4824533812106ca49d4026822f07a2261c29985bd0b8a01cc03a80270fca2ae48088b2e804f004ca9e8004804b5604003801329a20a7c01284f90a6654b42e29585273e04841b1835d041e540ca9d822b00e601d401887e5009e2cc47928b091a7202141858a7c804b0834886836104c608ec38d87c70236170a008c01329a20414003801329a20a7c2e28b87002200dc09485eb024e17bc1d7917916be06a4015804d13d22c1c65280a9293e370c53d4011800e004ca68829f0b8a2e1c299800f160e00442538ca50b862d042ff862516be370c53d802500e60264054855d15aa22841798cca804b021c0184011800e003c5838013004a534414f8b8713e6013411f820f045a26b4008836315aa0d940178bd924ea334c12a82f3240219dc55c96951a8a1f546418b75150e00a45b58187052601ac629843f16350096003801329a20a7c0138f05020a003c012804d041e4804ad9802904aa1f14335882c804f5344094811d075e0094026400f802653440138039001e00aa01cc5330a22170490484a5053e5c12015c007165e) (ReplayFast.packedGroup 6 0xa7c04c80010fd22d0400581490bfe00445b5800f170e4d8c02584d509e213ac318812f0e322dd41ab83510fa2269c61595ab00262b5400682e505da0afc55c4013800e0b7417181c5152a017c0ee87c510650036003819d179a00043f48b87134e30ac8f9844723ea2ef404c89f31b6610cc1c9822714f62a6c65694fd2b96093455c80450b49002e003800300021fa40088b6b001e2e1c4f9819d26c6471456a80190f9219e44098b75073e0f541eb83c32b1a01345838a9b09aa0bcc0068b99036606d44d489af134e26cc5fd8bbd18562134166801d01f20d341ab80630e32125c27784a3002600ec5a08217077e2fac00580a10712227c53d82e729fa11e41ba8ab8803b001c00180010fd24d8c0ce91c515aa0064409839f170e0f0c58382f300222dac33c8b751732269c5de82cd013226a46648c63001a06d41ea83d7009a13543e487c7001e27cc0398075003a2ae40158361041a1c4c0118b412b16028404382ad00b61692011c0750fd215cc2b6844f09d21e74597808b0a8a151c269401d800e01d400180010fd24d8c0ce91c515aa204c1cf8b8707862c1c17980111732269c5de82cd013226a463183d507ae0134042808d14f6169404f93d30f3a2d042028bce80370bcc1768b07191a2ae200cc0030032204c9b1400b80021fa44f9936305960b340d981b501420e2428291f3179e206c40f8173160e1d9402a800a8033001c001800f0e2a067438b820f26c60f5c02684a3028e00043f491c515aa2e1c1e18b0705e613bc26a8353073e044c24b801116d627cc0098b41002e26a44d38bbd05960b345f581a50132028453d921f01062dd40398707077e06cc1c4852d113e106c2d24017800e00043f487d5170d004e29886230ae50046003800f000600043f48b87033a4d8c33b87170e2a083c0088b070026471456a82f3002e14c45eb881300a201341cf8ab909de00dc2b9401780064d8c0098813000e000c00786770e2a067438b820f0022004c00087e9002e0d2c1cf84c1028e0a7c91484ef08222c1c5c39363238a2b54179811313be5124296806716ea1694a8f958d0faa31e454d89a90b8a101c3718c63025644240b59536802f001c001800f0cee1c540ce8717041e4d8c00b83d7009a13bc26a8353073e00043f48b410026471456a8011160e125c5c389f30d32277ca24852d16ea16943e8958d1352269c54d8bbd0dc60efc58d96bf2ca9005e00193631026004e0088003033a003c33b8717041e1c549b18ae309e250c4069922907ae004c14b869f0d32009436e892a8027001c0019363033a003c33b8717041e50c4571871509e2034c1eb922904562f342ff80010fd200445838113170e0d741b2801315720e3c93a8ce70d3e130c0cc82bb056a033c2038dc3004a29ec36d866e8027001c00087e9170e2c1c17f80128023000c0ce800f0cee1c5c1079363002e50c4008401780064d8c0ce83c310250046003800300021fa45a08b87033a4d8c00786770e2e1c540898c8d1572083c0088ad505da0f0c57184f1179a034c91487d5134e30ac8c68a7b002e0d3c34f8699125607a454940178cee3c1c1b2801397ee320a008d1c5103e32cca188700801f000c0ce800f22461d24008801301f24542009c00700064d8c00087e9001e02440ce8011003217fc3a1881f179a0f0c0b9874922462e1c009820f05aa2b0400d92350b7659dc29890530d22141c08c8b1b0aa6101c46e4013800e2b545c3943128922d0421d84f523e6034c45080f5136232343ea82ed15710046003800326c600043f4800f01221d0c0ce801100262f5c419862d1dc64034a244013800e000c00087e916824d8c0ce800f0e8602440089123170e2c1c04781070cee004c025820f0989004e00380010fd22e1c3e989b3109a269c6158bbd15aa2c1c9b18173033a0094a24839f07ae10ec00682cd17d601348f981a501421354a1b82131535004614d83d300660092007c0070e3e000c00087e9170e06749b18b6b001e2fcc008829b07a6471400980251066012c023820f045a18b433286610cc643d475c81232b9208ec1ce867908ba3e9c066803b062616942678d3f04b61e62009c00700064d8c0ce829b00021fa45c3881f061e2f34b1781bb152a50c404c8bb9002d0046003800300021fa45c3800f02e62dac38f819d15aa00740148023009a009c00882e505da0be455c8a7b052e589410d83870b4a33cc58d4011800e000c00087e9170e1f4c00389a912e21a0400180010fd22e1c34189b1108a269c6158bbd18c626bc0968b4113e606749b1801116ea207c00c8bcd086e05248f9923b0fea042c6468ab90186061c0c7827920c61162008c00717f638dc1f180010fd22d045c389f30fee4d74b1f8611051a23bc1dc82cb059a2facac680130132004453d8a9b03ea2c6a013c023000600043f480268047001c00180010fd21c7c0078ad5003a00a45a08023170e2fcc5b589f3033a4d8c10788130bfe16e440f86610cc62c1c1798b991b4226a44d3817d12e230ac3408db314f629bc5ec823b073a1f2433c80cd010a2dd42d294d322ea106c71d8393153500a6003802302e6000c00087e9170e1fdc0ce93630a622f5c409804d0c5a083c41985bb07c6564455c962f16ea0bb414087d304ca269c0d28bbd195a0b3c165813704b9007638f800f0006)) (q (ReplayFast.packedGroup 5 0x100c376400d853e0b8c16e81c503c6075c34d4007800e000c00087e9168206749b18009162a0f5c007829f06ba1e3c5ba8b87025a1d6c4f9800d186e1aa43538dcf036a0e22008c003033a4d8c0048b1507ae002c949400f800606749b1800901fe2c52005c7c701fe0052002c005001500360038011170d00160019363001200043f4878f0eb610ec3388bfb135e0012005c00326c606740048b1507ae0a7c06b8007001a000c0ce829f00021fa49b180090f1e2dd458a83d7170e003c0058ad500230bcc1768b07070e2ae2007c003033a0a7c007800d00064d8c0048011005a501a008c007000600043f4936300121e3c5ba8b870efe05cc58a812d0eb627cc008400d800e000c0ce829f00021fa49b180090f1e2dd45c3877f02e62c541eb812d0eb627cc0a2835d001a02d4007801196821f5c4d78bfb04321412007c00300021fa49b180090f1e2dd40ce8b1507ae2b54005800700064d8c00087e915aa0d94004878f16ea2e1c3bf8173162a04b43ad89f30fee4d7405680b914f62d0400b8cad135226bc4d389b3034a25c45fd8c2b109a3aa461a8b07236e0ab401f80c9116232ec7e481b702b611f472c400d800e000c00087e926c600243c78b75170e06743ad82e5001a2b5475f923e801b001c00d8b868017001c3ad8b8705ba08541714009800e002400585ff000600043f4800f170e06749b1829f23262b8ca188b41001a1c543e387d1134e30ac2ae801101322b5403983d319b632cc16e82b70dd9004600380010fd22d045c3819d053e15746d9809914f601cc03a8087010a101c55c82ed01cd0036003800326c60674007800b00120a7c00680010fd2464ca188b41170e2b8c5e685ff00222dac4f9871309e248a425480d30456130c04983d702863c1c00c89a9134e318c61591f3087600745ba80132b5647d42238ad51b6629ec0108a9b003e123424785910dd216942038173004a0f8c0b8402185ee0e4a00ec007170e00048f9843b053e464c35d921f003a2b5465982dd00be2c1c4198c9306262a6c36782b714f603dc2038dc0803b0b1c6d981c314f6078c36b81e51636038c04380208033001c00184d8801b464c1b1871907ae2a02004c007001617fc00180010fd2003c5c3819d26c603bc00c87c700c6003431f94310c5a083c38c84970012101c3e888c70b550036003800300021fa45c3800b168200342ff8db680331c5c0898714801b001c00581490bfe0044007800300021fa45c3819d26c601c4031800d01a6013440d866307aa083c90086650cc2153c38c8f650fa20e5c4d38c2b2b56123424586ef03e20794132400d800e018c001819d01f2) (ReplayFast.packedGroup 1 0x467800300021fa49b180090f1e067458a83d7001600145b580910f2e0a7c007835d0022003456a8007005a14c40a8805100e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  intro h44 h52 h58 h59 h61 h73 h81 h97 h122 h123 h126 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u9 := (R u73 Z368 73)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3184 u58 58) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1004,Z3953,Z1004,Z1004⟩,(R u128 Z1628 128),Z2383⟩,⟨⟨(R Z443 u9 9),Z3432,(R Z443 u9 9),(R Z443 u9 9)⟩,⟨Z1194,Z4033,Z1194,Z1194⟩,Z1839,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨(R u73 Z619 73),Z3620,(R u73 Z619 73),(R u73 Z619 73)⟩,⟨Z1389,Z4097,Z1389,Z1389⟩,Z2017,(R Z2723 u49 49)⟩,⟨⟨Z849,Z3789,Z849,Z849⟩,⟨Z1502,Z4162,Z1502,Z1502⟩,Z2256,Z2835⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u128 Z3307 128),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u6 Z1073 6),Z3984,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1707,Z2408⟩,⟨⟨Z493,Z3486,Z493,Z493⟩,⟨Z1269,Z4049,Z1269,Z1269⟩,Z1880,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z673 70),Z3658,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1411,Z4114,Z1411,Z1411⟩,Z2059,Z2754⟩,⟨⟨(R (R Z895 u66 66) u81 81),Z3831,(R (R Z895 u66 66) u81 81),(R (R Z895 u66 66) u81 81)⟩,Z1535,Z2272,Z2857⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3327,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1116 7),Z4000,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1751,Z2427⟩,⟨⟨Z530,Z3517,Z530,Z530⟩,⟨(R Z1319 u122 122),Z4065,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1938 70),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z720 71),Z3716,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1428,(R Z4130 u126 126),Z1428,Z1428⟩,(R (R Z2143 u44 44) u58 58),Z2778⟩,⟨⟨Z942,Z3876,Z942,Z942⟩,Z1563,(R Z2327 u125 125),(R u128 Z2903 128)⟩⟩,⟨⟨⟨(R u73 (R u65 Z396 65) 73),Z3378,(R u73 (R u65 Z396 65) 73),(R u73 (R u65 Z396 65) 73)⟩,⟨(R u71 Z1155 71),Z4017,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1800,(R u128 Z2464 128)⟩,⟨⟨Z568,Z3575,Z568,Z568⟩,⟨(R Z1373 u123 123),Z4081,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1977 7),Z2688⟩,⟨⟨Z758,Z3758,Z758,Z758⟩,⟨(R Z1479 u125 125),Z4146,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R (R Z2195 u44 44) u59 59),Z2809⟩,⟨⟨Z985,Z3917,Z985,Z985⟩,Z1585,Z2348,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3236 u59 59) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1032,Z3961,Z1032,Z1032⟩,Z1634,Z2387⟩,⟨⟨(R u73 Z453 73),Z3437,(R u73 Z453 73),(R u73 Z453 73)⟩,⟨Z1204,Z4037,Z1204,Z1204⟩,Z1845,Z2570⟩,⟨⟨(R u6 Z635 6),Z3629,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1393,Z4101,Z1393,Z1393⟩,Z2025,Z2733⟩,⟨⟨Z856,Z3805,Z856,Z856⟩,⟨Z1509,Z4166,Z1509,Z1509⟩,Z2260,Z2839⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u128 (R Z3311 u126 126) 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1086 70),Z3988,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1730,Z2412⟩,⟨⟨(R u73 Z503 73),Z3495,(R u73 Z503 73),(R u73 Z503 73)⟩,⟨(R (R Z1291 u25 25) u58 58),Z4053,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R (R Z1900 u69 69) u97 97),(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R u70 Z679 70),Z3670,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1415,Z4118,Z1415,Z1415⟩,(R u121 Z2093 121),Z2758⟩,⟨⟨Z902,Z3859,Z902,Z902⟩,Z1539,(R u61 Z2279 61),Z2869⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3335,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1127 7),Z4004,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1763,Z2433⟩,⟨⟨(R Z550 u44 44),Z3545,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1339,Z4069,Z1339,Z1339⟩,(R u70 Z1946 70),Z2676⟩,⟨⟨(R u71 Z727 71),Z3722,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1455,Z4134,Z1455,Z1455⟩,Z2161,Z2785⟩,⟨⟨Z951,Z3880,Z951,Z951⟩,Z1567,Z2331,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u73 (R u65 Z405 65) 73),Z3385,(R u73 (R u65 Z405 65) 73),(R u73 (R u65 Z405 65) 73)⟩,⟨Z1170,Z4021,Z1170,Z1170⟩,(R (R Z1824 u44 44) u52 52),(R u128 Z2473 128)⟩,⟨⟨Z577,Z3591,Z577,Z577⟩,⟨Z1377,Z4085,Z1377,Z1377⟩,(R u71 Z1991 71),Z2692⟩,⟨⟨Z777,Z3762,Z777,Z777⟩,⟨Z1483,Z4150,Z1483,Z1483⟩,Z2214,Z2814⟩,⟨⟨Z990,Z3925,Z990,Z990⟩,Z1595,Z2357,(R u61 (R u57 Z3111 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3257,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1051 u69 69) u81 81),Z3971,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,Z1693,Z2392⟩,⟨⟨Z460,Z3446,Z460,Z460⟩,⟨Z1213,Z4041,Z1213,Z1213⟩,Z1849,Z2579⟩,⟨⟨(R u6 Z650 6),Z3641,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1403,Z4105,Z1403,Z1403⟩,Z2040,Z2742⟩,⟨⟨Z866,Z3823,Z866,Z866⟩,Z1518,Z2264,Z2844⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u128 Z3315 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1095 70),Z3992,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1741 u66 66) u97 97),Z2416⟩,⟨⟨Z510,Z3505,Z510,Z510⟩,⟨(R Z1295 u58 58),Z4057,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1912 6),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u7 Z694 7),Z3691,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1419,Z4122,Z1419,Z1419⟩,(R u121 (R u73 Z2106 73) 121),Z2765⟩,⟨⟨Z911,Z3863,Z911,Z911⟩,Z1544,Z2306,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3351,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1139 71),Z4008,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1778,Z2444⟩,⟨⟨Z556,Z3563,Z556,Z556⟩,⟨(R Z1347 u59 59),Z4073,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1951 70),Z2680⟩,⟨⟨Z735,Z3743,Z735,Z735⟩,⟨Z1462,(R Z4138 u126 126),Z1462,Z1462⟩,(R Z2167 u122 122),(R Z2800 u126 126)⟩,⟨⟨(R Z976 u52 52),Z3900,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1572,Z2337,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u73 (R u65 Z412 65) 73),Z3412,(R u73 (R u65 Z412 65) 73),(R u73 (R u65 Z412 65) 73)⟩,⟨Z1178,Z4025,Z1178,Z1178⟩,Z1828,(R u128 Z2481 128)⟩,⟨⟨(R (R Z601 u5 5) u9 9),Z3611,(R (R Z601 u5 5) u9 9),(R (R Z601 u5 5) u9 9)⟩,⟨Z1381,Z4089,Z1381,Z1381⟩,(R u71 Z1999 71),Z2696⟩,⟨⟨Z787,Z3776,Z787,Z787⟩,⟨Z1488,Z4154,Z1488,Z1488⟩,(R Z2221 u123 123),Z2819⟩,⟨⟨Z996,Z3933,Z996,Z996⟩,(R Z1611 u64 64),Z2366,(R u61 (R u57 Z3118 57) 61)⟩⟩⟩,⟨⟨⟨⟨Z162,(R u128 Z3297 128),Z162,Z162⟩,⟨(R u6 Z1060 6),Z3979,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1699,Z2399⟩,⟨⟨Z474,Z3472,Z474,Z474⟩,⟨(R u121 (R u73 Z1252 73) 121),Z4045,(R u121 (R u73 Z1252 73) 121),(R u121 (R u73 Z1252 73) 121)⟩,Z1858,(R Z2588 u122 122)⟩,⟨⟨(R u70 Z664 70),Z3652,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1407,Z4109,Z1407,Z1407⟩,Z2048,(R Z2750 u125 125)⟩,⟨⟨Z886,Z3827,Z886,Z886⟩,(R Z1531 u126 126),Z2268,Z2849⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3319,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1102 70),Z3996,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1745 u66 66),Z2421⟩,⟨⟨Z519,Z3510,Z519,Z519⟩,⟨Z1309,(R Z4061 u126 126),Z1309,Z1309⟩,(R u6 Z1923 6),Z2639⟩,⟨⟨(R u7 Z704 7),Z3710,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1423,Z4126,Z1423,Z1423⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2770⟩,⟨⟨Z921,Z3868,Z921,Z921⟩,Z1558,Z2317,(R u128 Z2894 128)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3372,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1148 71),Z4013,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1795 u67 67) u97 97),(R Z2459 u64 64)⟩,⟨⟨Z561,Z3569,Z561,Z561⟩,⟨Z1365,Z4077,Z1365,Z1365⟩,(R u7 Z1967 7),Z2684⟩,⟨⟨Z749,Z3752,Z749,Z749⟩,⟨Z1471,Z4142,Z1471,Z1471⟩,Z2188,(R Z2805 u126 126)⟩,⟨⟨Z980,Z3909,Z980,Z980⟩,Z1578,Z2342,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨Z434,Z3422,Z434,Z434⟩,⟨Z1187,Z4029,Z1187,Z1187⟩,Z1834,(R u121 Z2525 121)⟩,⟨⟨(R u73 Z612 73),Z3616,(R u73 Z612 73),(R u73 Z612 73)⟩,⟨Z1385,Z4093,Z1385,Z1385⟩,(R u71 Z2004 71),Z2700⟩,⟨⟨(R u1 Z804 1),Z3783,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1496,Z4158,Z1496,Z1496⟩,Z2252,Z2830⟩,⟨⟨Z1000,Z3943,Z1000,Z1000⟩,(R u128 Z1620 128),(R Z2379 u126 126),(R u61 Z3129 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z3211,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,⟨Z1005,Z3955,Z1005,Z1005⟩,(R u128 Z1629 128),Z2384⟩,⟨⟨(R u73 Z448 73),Z3433,(R u73 Z448 73),(R u73 Z448 73)⟩,⟨Z1196,Z4034,Z1196,Z1196⟩,Z1840,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z622,Z3621,Z622,Z622⟩,⟨Z1390,Z4098,Z1390,Z1390⟩,Z2019,Z2729⟩,⟨⟨Z850,Z3791,Z850,Z850⟩,⟨Z1505,(R Z4163 u126 126),Z1505,Z1505⟩,Z2257,Z2836⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u128 Z3308 128),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u6 Z1074 6),Z3985,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1710,Z2409⟩,⟨⟨(R Z495 u9 9),Z3488,(R Z495 u9 9),(R Z495 u9 9)⟩,⟨Z1280,Z4050,Z1280,Z1280⟩,Z1881,Z2594⟩,⟨⟨(R u70 Z674 70),Z3660,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1412,Z4115,Z1412,Z1412⟩,Z2060,Z2755⟩,⟨⟨(R (R Z896 u66 66) u81 81),Z3832,(R (R Z896 u66 66) u81 81),(R (R Z896 u66 66) u81 81)⟩,Z1536,Z2274,Z2859⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3328,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1118 7),Z4001,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1752,Z2429⟩,⟨⟨Z532,Z3519,Z532,Z532⟩,⟨(R Z1320 u122 122),Z4066,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1940 70),(R Z2646 u123 123)⟩,⟨⟨(R u71 Z721 71),Z3718,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u61 Z1432 61),Z4131,(R u61 Z1432 61),(R u61 Z1432 61)⟩,Z2154,Z2780⟩,⟨⟨(R (R Z945 u67 67) u81 81),Z3877,(R (R Z945 u67 67) u81 81),(R (R Z945 u67 67) u81 81)⟩,Z1564,(R Z2328 u125 125),(R u128 Z2905 128)⟩⟩,⟨⟨⟨(R u73 (R u65 Z399 65) 73),Z3380,(R u73 (R u65 Z399 65) 73),(R u73 (R u65 Z399 65) 73)⟩,⟨(R u71 Z1156 71),Z4018,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1803,(R u128 Z2467 128)⟩,⟨⟨Z574,Z3577,Z574,Z574⟩,⟨(R Z1374 u123 123),Z4082,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u7 Z1978 7),Z2689⟩,⟨⟨Z760,Z3759,Z760,Z760⟩,⟨(R Z1480 u125 125),Z4147,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2201,Z2811⟩,⟨⟨Z986,Z3919,Z986,Z986⟩,Z1587,Z2351,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u128 Z3245 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1034,Z3965,Z1034,Z1034⟩,(R u1 Z1644 1),Z2388⟩,⟨⟨(R u73 Z454 73),Z3439,(R u73 Z454 73),(R u73 Z454 73)⟩,⟨Z1207,Z4038,Z1207,Z1207⟩,Z1846,Z2571⟩,⟨⟨(R u6 Z644 6),Z3632,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1394,Z4102,Z1394,Z1394⟩,Z2028,Z2736⟩,⟨⟨Z858,Z3810,Z858,Z858⟩,⟨Z1510,(R Z4167 u126 126),Z1510,Z1510⟩,Z2261,Z2840⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u128 (R Z3312 u126 126) 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1089 70),Z3989,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1731,Z2413⟩,⟨⟨(R u73 Z504 73),Z3496,(R u73 Z504 73),(R u73 Z504 73)⟩,⟨(R (R Z1292 u25 25) u58 58),Z4054,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R (R Z1901 u69 69) u97 97),(R (R Z2617 u49 49) u52 52)⟩,⟨⟨Z682,Z3683,Z682,Z682⟩,⟨Z1416,Z4119,Z1416,Z1416⟩,(R u121 Z2096 121),Z2759⟩,⟨⟨Z903,Z3860,Z903,Z903⟩,Z1540,(R Z2298 u41 41),Z2875⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3337,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1129 7),Z4005,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1768,Z2435⟩,⟨⟨(R Z551 u44 44),Z3546,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R (R Z1344 u25 25) u59 59),Z4070,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u70 Z1947 70),Z2677⟩,⟨⟨(R u71 Z729 71),Z3724,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1456,Z4135,Z1456,Z1456⟩,(R Z2164 u122 122),Z2786⟩,⟨⟨Z954,Z3881,Z954,Z954⟩,Z1569,Z2332,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u73 (R u65 Z408 65) 73),Z3386,(R u73 (R u65 Z408 65) 73),(R u73 (R u65 Z408 65) 73)⟩,⟨Z1172,Z4022,Z1172,Z1172⟩,(R (R Z1825 u44 44) u52 52),(R u128 Z2475 128)⟩,⟨⟨Z578,Z3598,Z578,Z578⟩,⟨Z1378,Z4086,Z1378,Z1378⟩,(R u71 Z1993 71),Z2693⟩,⟨⟨Z778,Z3763,Z778,Z778⟩,⟨Z1485,(R Z4151 u126 126),Z1485,Z1485⟩,(R Z2217 u123 123),Z2815⟩,⟨⟨Z991,Z3927,Z991,Z991⟩,Z1598,Z2359,(R u61 (R u57 Z3112 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3263 u123 123) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1053 u69 69) u81 81),Z3973,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1695,Z2393⟩,⟨⟨Z463,Z3469,Z463,Z463⟩,⟨Z1214,Z4042,Z1214,Z1214⟩,Z1850,Z2580⟩,⟨⟨(R u6 Z651 6),Z3642,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1404,Z4106,Z1404,Z1404⟩,Z2042,Z2745⟩,⟨⟨Z868,Z3824,Z868,Z868⟩,Z1519,Z2265,Z2845⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u128 (R Z3316 u126 126) 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1097 70),Z3993,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1742 u66 66) u97 97),Z2418⟩,⟨⟨(R u73 Z512 73),Z3506,(R u73 Z512 73),(R u73 Z512 73)⟩,⟨Z1300,Z4058,Z1300,Z1300⟩,(R u6 Z1918 6),Z2621⟩,⟨⟨(R u7 Z695 7),Z3696,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1420,Z4123,Z1420,Z1420⟩,(R u121 (R u73 Z2109 73) 121),Z2766⟩,⟨⟨Z913,Z3864,Z913,Z913⟩,Z1545,Z2307,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3352,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1142 71),Z4010,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1780,Z2450⟩,⟨⟨Z557,Z3564,Z557,Z557⟩,⟨(R (R Z1348 u25 25) u59 59),Z4074,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,Z1952,Z2681⟩,⟨⟨Z739,Z3746,Z739,Z739⟩,⟨Z1465,Z4139,Z1465,Z1465⟩,(R Z2168 u122 122),(R Z2801 u126 126)⟩,⟨⟨(R Z977 u52 52),Z3903,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1573,Z2339,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u73 Z417 73),Z3413,(R u73 Z417 73),(R u73 Z417 73)⟩,⟨Z1181,Z4026,Z1181,Z1181⟩,Z1829,Z2483⟩,⟨⟨(R (R Z602 u5 5) u9 9),Z3613,(R (R Z602 u5 5) u9 9),(R (R Z602 u5 5) u9 9)⟩,⟨Z1382,Z4090,Z1382,Z1382⟩,(R u71 Z2000 71),Z2697⟩,⟨⟨Z789,Z3778,Z789,Z789⟩,⟨Z1492,Z4155,Z1492,Z1492⟩,(R Z2222 u123 123),Z2823⟩,⟨⟨Z997,(R Z3935 u126 126),Z997,Z997⟩,(R Z1612 u64 64),Z2368,(R u61 (R u57 Z3122 57) 61)⟩⟩⟩,⟨⟨⟨⟨Z163,(R u128 Z3298 128),Z163,Z163⟩,⟨(R u6 Z1067 6),Z3980,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1701,Z2401⟩,⟨⟨Z480,Z3477,Z480,Z480⟩,⟨(R u121 Z1255 121),(R Z4046 u126 126),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1874 u5 5),(R Z2589 u122 122)⟩,⟨⟨(R u70 Z667 70),Z3653,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1408,(R Z4111 u126 126),Z1408,Z1408⟩,Z2049,(R Z2751 u125 125)⟩,⟨⟨Z889,Z3828,Z889,Z889⟩,(R Z1532 u126 126),Z2269,Z2850⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3320,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,⟨(R u70 Z1103 70),Z3997,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1746,Z2422⟩,⟨⟨(R Z525 u67 67),Z3512,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨Z1312,Z4062,Z1312,Z1312⟩,(R u6 Z1924 6),(R Z2641 u123 123)⟩,⟨⟨(R u7 Z706 7),Z3712,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1424,Z4127,Z1424,Z1424⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2771⟩,⟨⟨Z929,Z3873,Z929,Z929⟩,Z1560,(R Z2323 u125 125),(R u128 Z2896 128)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3373,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1150 71),Z4014,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1796 u67 67) u97 97),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z562,Z3570,Z562,Z562⟩,⟨(R Z1370 u123 123),Z4078,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u7 Z1968 7),Z2685⟩,⟨⟨Z751,Z3754,Z751,Z751⟩,⟨(R Z1476 u125 125),Z4143,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2806⟩,⟨⟨Z981,Z3911,Z981,Z981⟩,Z1579,Z2343,(R u128 Z3095 128)⟩⟩,⟨⟨⟨Z437,Z3424,Z437,Z437⟩,⟨Z1190,(R Z4030 u126 126),Z1190,Z1190⟩,Z1835,(R (R Z2537 u81 81) u97 97)⟩,⟨⟨(R u73 Z613 73),Z3617,(R u73 Z613 73),(R u73 Z613 73)⟩,⟨Z1386,Z4094,Z1386,Z1386⟩,Z2005,(R u61 Z2702 61)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3784,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1497,Z4159,Z1497,Z1497⟩,Z2253,Z2832⟩,⟨⟨Z1001,Z3947,Z1001,Z1001⟩,(R u128 Z1622 128),(R Z2380 u126 126),(R u61 Z3166 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u61 Z3225 61),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1025 u5 5),Z3957,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u128 Z1632 128),Z2385⟩,⟨⟨(R u73 Z450 73),Z3434,(R u73 Z450 73),(R u73 Z450 73)⟩,⟨Z1200,Z4035,Z1200,Z1200⟩,Z1841,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨(R u73 Z625 73),Z3623,(R u73 Z625 73),(R u73 Z625 73)⟩,⟨Z1391,Z4099,Z1391,Z1391⟩,Z2022,Z2730⟩,⟨⟨Z852,Z3792,Z852,Z852⟩,⟨Z1506,Z4164,Z1506,Z1506⟩,Z2258,Z2837⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u128 Z3309 128),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u6 Z1076 6),Z3986,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1715,Z2410⟩,⟨⟨(R Z496 u9 9),Z3489,(R Z496 u9 9),(R Z496 u9 9)⟩,⟨Z1283,Z4051,Z1283,Z1283⟩,Z1886,Z2613⟩,⟨⟨(R u70 Z676 70),Z3661,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1413,Z4116,Z1413,Z1413⟩,Z2061,Z2756⟩,⟨⟨Z898,Z3854,Z898,Z898⟩,Z1537,Z2275,Z2862⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3331,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1120 7),Z4002,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1754,Z2430⟩,⟨⟨Z533,Z3524,Z533,Z533⟩,⟨(R Z1321 u122 122),Z4067,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1941 70),Z2674⟩,⟨⟨(R u71 Z723 71),Z3719,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u61 Z1437 61),Z4132,(R u61 Z1437 61),(R u61 Z1437 61)⟩,Z2156,Z2782⟩,⟨⟨(R (R Z947 u67 67) u81 81),Z3878,(R (R Z947 u67 67) u81 81),(R (R Z947 u67 67) u81 81)⟩,Z1565,Z2329,Z2908⟩⟩,⟨⟨⟨(R u73 (R u65 Z402 65) 73),Z3382,(R u73 (R u65 Z402 65) 73),(R u73 (R u65 Z402 65) 73)⟩,⟨Z1158,Z4019,Z1158,Z1158⟩,(R (R Z1820 u44 44) u52 52),(R u128 Z2469 128)⟩,⟨⟨Z575,Z3578,Z575,Z575⟩,⟨Z1375,Z4083,Z1375,Z1375⟩,Z1979,Z2690⟩,⟨⟨Z761,Z3760,Z761,Z761⟩,⟨Z1481,Z4148,Z1481,Z1481⟩,Z2203,Z2812⟩,⟨⟨Z987,Z3921,Z987,Z987⟩,Z1589,Z2353,(R u61 (R u57 Z3106 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u128 Z3246 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1039,Z3967,Z1039,Z1039⟩,(R u1 Z1647 1),Z2389⟩,⟨⟨(R u73 Z457 73),Z3441,(R u73 Z457 73),(R u73 Z457 73)⟩,⟨Z1210,Z4039,Z1210,Z1210⟩,Z1847,Z2573⟩,⟨⟨(R u6 Z647 6),Z3633,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1395,Z4103,Z1395,Z1395⟩,Z2033,Z2738⟩,⟨⟨Z860,Z3816,Z860,Z860⟩,Z1512,Z2262,Z2841⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u128 (R Z3313 u126 126) 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1091 70),Z3990,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1733,Z2414⟩,⟨⟨Z506,Z3498,Z506,Z506⟩,⟨(R (R Z1293 u25 25) u58 58),Z4055,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1905,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨Z686,Z3689,Z686,Z686⟩,⟨Z1417,Z4120,Z1417,Z1417⟩,(R u121 (R u73 Z2100 73) 121),Z2760⟩,⟨⟨Z905,Z3861,Z905,Z905⟩,Z1541,Z2303,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3339,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨(R u7 Z1130 7),Z4006,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1769,Z2437⟩,⟨⟨(R Z552 u44 44),Z3550,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R (R Z1345 u25 25) u59 59),Z4071,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u70 Z1949 70),Z2678⟩,⟨⟨(R u71 Z730 71),Z3733,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1457,Z4136,Z1457,Z1457⟩,Z2165,Z2791⟩,⟨⟨(R Z973 u52 52),Z3883,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1570,Z2333,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u73 (R u65 Z409 65) 73),Z3388,(R u73 (R u65 Z409 65) 73),(R u73 (R u65 Z409 65) 73)⟩,⟨Z1174,Z4023,Z1174,Z1174⟩,Z1826,(R u128 Z2477 128)⟩,⟨⟨Z579,Z3602,Z579,Z579⟩,⟨Z1379,Z4087,Z1379,Z1379⟩,(R u71 Z1994 71),Z2694⟩,⟨⟨Z784,Z3764,Z784,Z784⟩,⟨Z1486,Z4152,Z1486,Z1486⟩,(R Z2219 u123 123),Z2817⟩,⟨⟨Z992,Z3929,Z992,Z992⟩,(R Z1609 u64 64),Z2360,(R u61 (R u57 Z3116 57) 61)⟩⟩⟩,⟨⟨⟨⟨Z141,(R u128 Z3295 128),Z141,Z141⟩,⟨(R (R Z1056 u69 69) u81 81),(R Z3975 u126 126),(R (R Z1056 u69 69) u81 81),(R (R Z1056 u69 69) u81 81)⟩,Z1696,Z2394⟩,⟨⟨Z466,Z3470,Z466,Z466⟩,⟨(R u121 Z1246 121),Z4043,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1851,Z2583⟩,⟨⟨(R u6 Z653 6),Z3644,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1405,Z4107,Z1405,Z1405⟩,Z2043,(R Z2747 u125 125)⟩,⟨⟨Z882,Z3825,Z882,Z882⟩,(R Z1529 u126 126),Z2266,Z2846⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3317,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1099 70),Z3994,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1743 u66 66) u97 97),Z2419⟩,⟨⟨(R u73 Z513 73),Z3508,(R u73 Z513 73),(R u73 Z513 73)⟩,⟨Z1306,Z4059,Z1306,Z1306⟩,(R u6 Z1920 6),Z2623⟩,⟨⟨(R u7 Z697 7),Z3707,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1421,Z4124,Z1421,Z1421⟩,Z2117,Z2767⟩,⟨⟨Z916,Z3866,Z916,Z916⟩,Z1547,Z2311,(R u128 Z2890 128)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3353,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1144 71),(R Z4011 u126 126),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1789,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z559,Z3566,Z559,Z559⟩,⟨Z1350,(R Z4075 u126 126),Z1350,Z1350⟩,Z1958,Z2682⟩,⟨⟨Z745,Z3749,Z745,Z745⟩,⟨Z1466,Z4140,Z1466,Z1466⟩,(R Z2169 u122 122),(R Z2803 u126 126)⟩,⟨⟨Z978,Z3905,Z978,Z978⟩,Z1575,Z2340,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z421,Z3415,Z421,Z421⟩,⟨Z1184,Z4027,Z1184,Z1184⟩,Z1830,(R u121 Z2516 121)⟩,⟨⟨Z609,Z3614,Z609,Z609⟩,⟨Z1383,Z4091,Z1383,Z1383⟩,(R u71 Z2002 71),Z2698⟩,⟨⟨Z790,Z3780,Z790,Z790⟩,⟨Z1493,(R Z4156 u126 126),Z1493,Z1493⟩,Z2250,Z2824⟩,⟨⟨Z998,Z3937,Z998,Z998⟩,(R Z1613 u64 64),(R Z2376 u126 126),(R u61 (R u57 Z3123 57) 61)⟩⟩⟩,⟨⟨⟨⟨Z164,(R u128 Z3299 128),Z164,Z164⟩,⟨(R u6 Z1069 6),Z3982,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1704,Z2404⟩,⟨⟨Z481,Z3479,Z481,Z481⟩,⟨(R u121 (R u73 Z1258 73) 121),Z4047,(R u121 (R u73 Z1258 73) 121),(R u121 (R u73 Z1258 73) 121)⟩,(R Z1875 u5 5),(R Z2591 u122 122)⟩,⟨⟨(R u70 Z668 70),Z3654,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1409,Z4112,Z1409,Z1409⟩,Z2051,(R Z2752 u125 125)⟩,⟨⟨(R (R Z892 u66 66) u81 81),Z3829,(R (R Z892 u66 66) u81 81),(R (R Z892 u66 66) u81 81)⟩,(R Z1533 u126 126),Z2270,Z2855⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3321,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1105,Z3998,Z1105,Z1105⟩,Z1748,Z2424⟩,⟨⟨Z527,Z3514,Z527,Z527⟩,⟨(R Z1317 u122 122),Z4063,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1925 6),(R Z2642 u123 123)⟩,⟨⟨(R u71 Z714 71),Z3713,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1426,Z4128,Z1426,Z1426⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2776⟩,⟨⟨Z931,Z3874,Z931,Z931⟩,Z1561,(R Z2325 u125 125),(R u128 Z2900 128)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3375,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1152 71),Z4015,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1798 u67 67) u97 97),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z563,Z3572,Z563,Z563⟩,⟨(R Z1371 u123 123),Z4079,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u7 Z1973 7),Z2686⟩,⟨⟨Z752,Z3756,Z752,Z752⟩,⟨(R Z1477 u125 125),Z4144,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2807⟩,⟨⟨Z982,Z3913,Z982,Z982⟩,Z1581,Z2345,(R u128 Z3096 128)⟩⟩,⟨⟨⟨Z440,Z3425,Z440,Z440⟩,⟨Z1191,Z4031,Z1191,Z1191⟩,Z1836,Z2541⟩,⟨⟨Z616,Z3618,Z616,Z616⟩,⟨Z1387,Z4095,Z1387,Z1387⟩,Z2011,(R u61 Z2709 61)⟩,⟨⟨Z845,Z3786,Z845,Z845⟩,⟨Z1499,(R Z4160 u126 126),Z1499,Z1499⟩,Z2254,Z2833⟩,⟨⟨Z1002,Z3949,Z1002,Z1002⟩,(R u128 Z1623 128),(R Z2381 u126 126),(R u61 Z3167 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u61 Z3227 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1028 u5 5),Z3959,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u128 Z1633 128),Z2386⟩,⟨⟨(R u73 Z451 73),Z3436,(R u73 Z451 73),(R u73 Z451 73)⟩,⟨Z1202,Z4036,Z1202,Z1202⟩,Z1842,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z633,Z3627,Z633,Z633⟩,⟨Z1392,(R Z4100 u126 126),Z1392,Z1392⟩,Z2023,Z2732⟩,⟨⟨Z854,Z3803,Z854,Z854⟩,⟨Z1508,(R Z4165 u126 126),Z1508,Z1508⟩,Z2259,Z2838⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u128 Z3310 128),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u6 Z1077 6),Z3987,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1716,Z2411⟩,⟨⟨(R u73 Z501 73),Z3491,(R u73 Z501 73),(R u73 Z501 73)⟩,⟨Z1286,Z4052,Z1286,Z1286⟩,Z1892,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R u70 Z677 70),Z3663,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1414,Z4117,Z1414,Z1414⟩,Z2063,Z2757⟩,⟨⟨Z899,Z3858,Z899,Z899⟩,Z1538,Z2276,Z2863⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3333,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1122 7),Z4003,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1760,Z2431⟩,⟨⟨Z538,Z3539,Z538,Z538⟩,⟨Z1322,Z4068,Z1322,Z1322⟩,(R u70 Z1944 70),Z2675⟩,⟨⟨(R u71 Z726 71),Z3721,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1449 u25 25),Z4133,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2158,Z2783⟩,⟨⟨(R (R Z950 u67 67) u81 81),Z3879,(R (R Z950 u67 67) u81 81),(R (R Z950 u67 67) u81 81)⟩,Z1566,Z2330,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u73 (R u65 Z403 65) 73),Z3384,(R u73 (R u65 Z403 65) 73),(R u73 (R u65 Z403 65) 73)⟩,⟨Z1163,Z4020,Z1163,Z1163⟩,(R (R Z1823 u44 44) u52 52),(R u128 Z2471 128)⟩,⟨⟨Z576,Z3579,Z576,Z576⟩,⟨Z1376,Z4084,Z1376,Z1376⟩,(R u71 Z1988 71),Z2691⟩,⟨⟨Z771,Z3761,Z771,Z771⟩,⟨Z1482,Z4149,Z1482,Z1482⟩,Z2207,Z2813⟩,⟨⟨Z989,Z3923,Z989,Z989⟩,Z1590,Z2356,(R u61 (R u57 Z3110 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u128 Z3247 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1045,Z3969,Z1045,Z1045⟩,(R (R Z1661 u41 41) u49 49),Z2390⟩,⟨⟨Z459,Z3443,Z459,Z459⟩,⟨Z1212,Z4040,Z1212,Z1212⟩,Z1848,Z2577⟩,⟨⟨(R u6 Z648 6),Z3635,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1402,Z4104,Z1402,Z1402⟩,Z2034,Z2739⟩,⟨⟨Z863,Z3817,Z863,Z863⟩,Z1513,Z2263,Z2843⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u128 (R Z3314 u126 126) 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1093 70),Z3991,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1736,Z2415⟩,⟨⟨Z507,Z3500,Z507,Z507⟩,⟨(R (R Z1294 u25 25) u58 58),Z4056,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u6 Z1909 6),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u7 Z691 7),Z3690,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1418,(R Z4121 u126 126),Z1418,Z1418⟩,(R u121 Z2102 121),Z2764⟩,⟨⟨Z907,Z3862,Z907,Z907⟩,Z1543,Z2304,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨Z315,Z3341,Z315,Z315⟩,⟨Z1132,Z4007,Z1132,Z1132⟩,Z1777,Z2439⟩,⟨⟨(R Z553 u44 44),Z3551,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R (R Z1346 u25 25) u59 59),Z4072,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u70 Z1950 70),Z2679⟩,⟨⟨(R u71 Z732 71),Z3735,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1459,Z4137,Z1459,Z1459⟩,(R Z2166 u122 122),Z2792⟩,⟨⟨(R Z975 u52 52),Z3884,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1571,Z2335,Z3052⟩⟩,⟨⟨⟨(R u73 (R u65 Z411 65) 73),Z3390,(R u73 (R u65 Z411 65) 73),(R u73 (R u65 Z411 65) 73)⟩,⟨Z1176,Z4024,Z1176,Z1176⟩,Z1827,(R u128 Z2480 128)⟩,⟨⟨Z580,Z3610,Z580,Z580⟩,⟨Z1380,(R Z4088 u126 126),Z1380,Z1380⟩,(R u71 Z1997 71),Z2695⟩,⟨⟨Z786,Z3775,Z786,Z786⟩,⟨Z1487,Z4153,Z1487,Z1487⟩,(R Z2220 u123 123),Z2818⟩,⟨⟨Z993,Z3931,Z993,Z993⟩,(R Z1610 u64 64),Z2362,(R u61 (R u57 Z3117 57) 61)⟩⟩⟩,⟨⟨⟨⟨Z161,(R u128 Z3296 128),Z161,Z161⟩,⟨Z1057,Z3977,Z1057,Z1057⟩,Z1698,Z2395⟩,⟨⟨(R Z473 u66 66),Z3471,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u121 Z1249 121),Z4044,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1852,Z2586⟩,⟨⟨(R u70 Z661 70),Z3645,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1406,Z4108,Z1406,Z1406⟩,Z2045,(R Z2748 u125 125)⟩,⟨⟨Z884,Z3826,Z884,Z884⟩,(R Z1530 u126 126),Z2267,Z2847⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3318,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1100 70),Z3995,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1744 u66 66) u97 97),Z2420⟩,⟨⟨(R u73 Z516 73),Z3509,(R u73 Z516 73),(R u73 Z516 73)⟩,⟨Z1307,Z4060,Z1307,Z1307⟩,(R u6 Z1921 6),Z2624⟩,⟨⟨(R u7 Z703 7),Z3708,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1422,Z4125,Z1422,Z1422⟩,Z2135,Z2768⟩,⟨⟨Z919,Z3867,Z919,Z919⟩,Z1552,Z2313,(R u128 Z2893 128)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3359,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1146 71),(R Z4012 u126 126),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1794 u67 67) u97 97),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z560,Z3568,Z560,Z560⟩,⟨Z1353,Z4076,Z1353,Z1353⟩,(R u7 Z1965 7),Z2683⟩,⟨⟨Z746,Z3750,Z746,Z746⟩,⟨Z1468,Z4141,Z1468,Z1468⟩,Z2170,(R Z2804 u126 126)⟩,⟨⟨Z979,Z3907,Z979,Z979⟩,Z1576,Z2341,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨Z433,Z3417,Z433,Z433⟩,⟨Z1186,Z4028,Z1186,Z1186⟩,Z1833,(R u121 Z2519 121)⟩,⟨⟨Z610,Z3615,Z610,Z610⟩,⟨Z1384,Z4092,Z1384,Z1384⟩,(R u71 Z2003 71),Z2699⟩,⟨⟨(R u1 Z795 1),Z3782,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1494,Z4157,Z1494,Z1494⟩,Z2251,Z2828⟩,⟨⟨Z999,Z3940,Z999,Z999⟩,(R u128 Z1617 128),(R Z2378 u126 126),(R u61 (R u57 Z3124 57) 61)⟩⟩⟩,⟨⟨⟨⟨Z187,(R u128 Z3300 128),Z187,Z187⟩,⟨(R u6 Z1071 6),Z3983,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1705,Z2406⟩,⟨⟨Z484,Z3483,Z484,Z484⟩,⟨(R u121 (R u73 Z1261 73) 121),Z4048,(R u121 (R u73 Z1261 73) 121),(R u121 (R u73 Z1261 73) 121)⟩,(R Z1876 u5 5),(R Z2592 u122 122)⟩,⟨⟨(R u70 Z670 70),Z3656,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1410,Z4113,Z1410,Z1410⟩,Z2054,Z2753⟩,⟨⟨(R (R Z894 u66 66) u81 81),Z3830,(R (R Z894 u66 66) u81 81),(R (R Z894 u66 66) u81 81)⟩,Z1534,Z2271,Z2856⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3323,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1110,Z3999,Z1110,Z1110⟩,Z1749,Z2425⟩,⟨⟨Z528,Z3515,Z528,Z528⟩,⟨(R Z1318 u122 122),Z4064,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1935 70),(R Z2644 u123 123)⟩,⟨⟨(R u71 Z717 71),Z3715,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1427,Z4129,Z1427,Z1427⟩,(R (R Z2142 u41 41) u58 58),Z2777⟩,⟨⟨Z933,Z3875,Z933,Z933⟩,Z1562,(R Z2326 u125 125),(R u128 Z2902 128)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3376,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1153 71),Z4016,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1799,Z2462⟩,⟨⟨Z564,Z3574,Z564,Z564⟩,⟨(R Z1372 u123 123),Z4080,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u7 Z1976 7),Z2687⟩,⟨⟨Z755,Z3757,Z755,Z755⟩,⟨(R Z1478 u125 125),(R Z4145 u126 126),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2808⟩,⟨⟨Z983,Z3915,Z983,Z983⟩,Z1584,Z2346,(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R Z442 u9 9),Z3427,(R Z442 u9 9),(R Z442 u9 9)⟩,⟨Z1193,Z4032,Z1193,Z1193⟩,Z1837,Z2560⟩,⟨⟨(R u73 Z618 73),Z3619,(R u73 Z618 73),(R u73 Z618 73)⟩,⟨Z1388,Z4096,Z1388,Z1388⟩,Z2016,(R u61 Z2715 61)⟩,⟨⟨Z847,Z3787,Z847,Z847⟩,⟨Z1500,Z4161,Z1500,Z1500⟩,Z2255,Z2834⟩,⟨⟨Z1003,Z3951,Z1003,Z1003⟩,(R u128 Z1626 128),Z2382,(R u61 Z3168 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
